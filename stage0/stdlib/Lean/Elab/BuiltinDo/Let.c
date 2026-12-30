// Lean compiler output
// Module: Lean.Elab.BuiltinDo.Let
// Imports: meta import Init.Data.Erased public import Lean.Elab.Do.Basic meta import Lean.Parser.Do import Lean.Elab.BuiltinDo.Basic import Lean.Elab.Do.PatternVar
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_Elab_macroAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Macro_throwUnsupported___redArg(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_mkArray0___redArg();
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Elab_Do_withErasedProj(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Elab_Do_elabDoElem(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_registerMutVarAlias(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_findMutVar_x3f___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Elab_Do_declareMutVars_x3f___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Expr_abstractM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_withFreshMacroScope___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
extern lean_object* l_Lean_Elab_Do_doElemElabAttribute;
struct lean_results_1 l_Lean_Elab_Do_checkMutVarsForShadowingOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getLetDeclVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_throwUnlessMutVarsDeclared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_checkMutVarsForShadowing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_DoElemCont_ensureUnitAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_exprToSyntax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_doElabToSyntax___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Elab_Term_elabType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_registerCustomErrorIfMVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_registerLevelMVarErrorExprInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_LocalDecl_setType(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabBindersEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
uint8_t l_Lean_LocalDeclKind_ofBinderName(lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_mkMonadApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
struct lean_results_1 l_Lean_Elab_Term_checkLetIdDeclParenBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_mkLetIdDeclView(lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Elab_Term_expandLetEqnsDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorryImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLocalDeclFromUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkLetConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getLetRecDeclsVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Elab_Do_declareMutVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getPatternVarsEx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_elabDoElem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_throwUnlessMutVarDeclared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_let_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_let_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_have_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_have_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_reassign_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_reassign_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_getLetMutTk_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_getLetMutTk_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Do_LetOrReassign_isErasedDecl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_isErasedDecl___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_isErased___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_isErased___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_isErased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_isErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "an erased variable takes a plain reassignment, as in `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " := e`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_LetOrReassign_checkMutVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_checkMutVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabWithReassignments___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabWithReassignments___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabWithReassignments(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabWithReassignments___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__3 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__3_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "Impossible case in elabDoLetOrReassign. This is an elaborator bug.\n"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__7 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__7_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "letPatDecl"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__9 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__9_value),LEAN_SCALAR_PTR_LITERAL(9, 25, 156, 50, 29, 105, 147, 239)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__11 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__11_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__15 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__15_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__17 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__17_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__20 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__20_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__20_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__22 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__22_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__26_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__27 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__27_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__28 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__28_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__29_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__28_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__29 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__29_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__29_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__30 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__30_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__31_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__32 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__32_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__32_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__33 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__33_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__30_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__33_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__34 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__34_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__27_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__34_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__35 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__35_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__38 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__38_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__38_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__40 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__40_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__40_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__42 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__42_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__42_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "`+generalize` is not supported in `do` blocks"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__1;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "`+postponeValue` is not supported in `do` blocks"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Erased.mk"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Erased"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__4_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(186, 40, 6, 0, 4, 37, 246, 41)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__5_value),LEAN_SCALAR_PTR_LITERAL(74, 35, 74, 233, 12, 85, 169, 163)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__7 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__9;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(186, 40, 6, 0, 4, 37, 246, 41)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__10 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__11 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__10_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__12 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__13 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__11_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__13_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__14 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__32_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__15 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__30_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__15_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__16 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__27_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__16_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__17 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__17_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "failed to infer `"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__1;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` declaration type"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__3;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "failed to infer universe levels in `"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__5;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "have"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__2;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__1_value),LEAN_SCALAR_PTR_LITERAL(165, 239, 73, 172, 230, 126, 139, 134)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__3_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "syntheticHole"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letMVar"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__5 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__5_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "let_mvar%"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__6_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "waitIfTypeMVar"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__8 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__8_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "wait_if_type_mvar%"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__9 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__9_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "match"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "matchDiscr"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__11 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__11_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "with"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__13 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__13_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchAlt"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__14 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__14_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "|"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "motive"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__17 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__17_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "forall"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__18 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__18_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "∀"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__19 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__19_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__20 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__20_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__21 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__21_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__22 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__22_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___boxed(lean_object**);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___boxed(lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__3;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__4;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__6;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__7;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__8;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__12_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__12_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__13_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__16_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__17;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__18;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__19_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__19_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__20_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__21;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__22 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__22_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__23;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__24 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__24_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__25;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__26 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__26_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__27 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__27_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__28 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__28_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__29 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__29_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__19(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__1_value;
static const lean_closure_object l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__1_value)} };
static const lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "let body of "};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__1;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "decl"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(221, 9, 221, 202, 9, 173, 58, 127)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__2_value),LEAN_SCALAR_PTR_LITERAL(132, 25, 49, 206, 109, 94, 77, 137)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__4;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__5 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__6;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__7 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetOrReassign___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__8;
static const lean_string_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "letEqnsDecl"};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__9 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__9_value),LEAN_SCALAR_PTR_LITERAL(82, 210, 72, 51, 179, 245, 26, 94)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___closed__10 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "configuration options are not allowed with `let mut`"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doLet"};
static const lean_object* l_Lean_Elab_Do_elabDoLet___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 171, 222, 145, 87, 124, 9, 205)}};
static const lean_object* l_Lean_Elab_Do_elabDoLet___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l_Lean_Elab_Do_elabDoLet___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__2_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l_Lean_Elab_Do_elabDoLet___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLet___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_Do_elabDoLet___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoLet___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabDoLet"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 0, 15, 120, 200, 84, 91, 220)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoErased___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doErased"};
static const lean_object* l_Lean_Elab_Do_elabDoErased___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 69, 120, 16, 133, 86, 56, 26)}};
static const lean_object* l_Lean_Elab_Do_elabDoErased___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__1_value;
static const lean_array_object l_Lean_Elab_Do_elabDoErased___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Do_elabDoErased___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_elabDoErased___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "letIdDeclNoBinders"};
static const lean_object* l_Lean_Elab_Do_elabDoErased___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoErased___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__3_value),LEAN_SCALAR_PTR_LITERAL(205, 0, 127, 82, 201, 96, 42, 5)}};
static const lean_object* l_Lean_Elab_Do_elabDoErased___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoErased___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoErased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elabDoErased"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 19, 50, 139, 19, 74, 58, 104)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doNested"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__0 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 154, 41, 109, 103, 76, 110, 63)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__1 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__2 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doSeqIndent"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__3 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__3_value),LEAN_SCALAR_PTR_LITERAL(93, 115, 138, 230, 225, 195, 43, 46)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__4 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doSeqItem"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__5 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__5_value),LEAN_SCALAR_PTR_LITERAL(10, 94, 50, 120, 46, 251, 13, 13)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__6 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__6_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doErasedArrow"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__7 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__7_value),LEAN_SCALAR_PTR_LITERAL(176, 216, 203, 158, 108, 103, 134, 112)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__8 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__8_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "←"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__9 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__9_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "erased"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__10 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__10_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mut"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__11 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__11_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "__x"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__12 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__12_value),LEAN_SCALAR_PTR_LITERAL(238, 215, 60, 46, 39, 217, 189, 106)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__13 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__13_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doLetArrow"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__14 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__14_value),LEAN_SCALAR_PTR_LITERAL(155, 105, 77, 168, 26, 188, 17, 34)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__15 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__15_value;
static const lean_string_object l_Lean_Elab_Do_expandDoErasedArrow___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doIdDecl"};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__16 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__16_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__16_value),LEAN_SCALAR_PTR_LITERAL(41, 95, 84, 160, 28, 70, 78, 179)}};
static const lean_object* l_Lean_Elab_Do_expandDoErasedArrow___closed__17 = (const lean_object*)&l_Lean_Elab_Do_expandDoErasedArrow___closed__17_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expandDoErasedArrow"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 145, 84, 137, 209, 6, 18, 127)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doHave"};
static const lean_object* l_Lean_Elab_Do_elabDoHave___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoHave___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoHave___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoHave___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoHave___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoHave___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoHave___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoHave___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 74, 100, 51, 242, 214, 142, 115)}};
static const lean_object* l_Lean_Elab_Do_elabDoHave___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoHave___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elabDoHave"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 115, 123, 116, 44, 216, 133, 101)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "letrec"};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rec"};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Do_elabDoLetRec_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLetRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doLetRec"};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 47, 84, 182, 64, 225, 123, 219)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetRec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__3_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetRec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "letRecDecls"};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetRec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 117, 148, 85, 88, 242, 214, 126)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__5 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__5_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetRec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "let rec body of group "};
static const lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetRec___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetRec___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetRec___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elabDoLetRec"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 245, 136, 148, 64, 2, 202, 185)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoReassign___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doReassign"};
static const lean_object* l_Lean_Elab_Do_elabDoReassign___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoReassign___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassign___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassign___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoReassign___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassign___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoReassign___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassign___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoReassign___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoReassign___closed__0_value),LEAN_SCALAR_PTR_LITERAL(31, 163, 103, 78, 29, 183, 93, 39)}};
static const lean_object* l_Lean_Elab_Do_elabDoReassign___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoReassign___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoReassign(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoReassign___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabDoReassign"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(57, 53, 237, 208, 54, 227, 67, 171)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetElse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetElse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doLetElse"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 153, 29, 134, 242, 228, 141, 99)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doMatch"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__2_value),LEAN_SCALAR_PTR_LITERAL(29, 50, 175, 23, 122, 111, 148, 60)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__11_value),LEAN_SCALAR_PTR_LITERAL(99, 51, 127, 238, 206, 239, 57, 130)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__13_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__5 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__14_value),LEAN_SCALAR_PTR_LITERAL(178, 0, 203, 112, 215, 49, 100, 229)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__20_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__7 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__7_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__8 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__9_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__8_value),LEAN_SCALAR_PTR_LITERAL(130, 168, 60, 255, 153, 218, 88, 77)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__9 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__9_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pure"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__10 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetElse___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__11;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__10_value),LEAN_SCALAR_PTR_LITERAL(182, 237, 62, 79, 212, 57, 236, 253)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__12 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__12_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Pure"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__13 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__13_value),LEAN_SCALAR_PTR_LITERAL(121, 135, 27, 238, 232, 181, 75, 85)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__14_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__10_value),LEAN_SCALAR_PTR_LITERAL(204, 106, 105, 165, 210, 13, 14, 1)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__14 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__15 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__15_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__16 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__16_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "PUnit.unit"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__17 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__17_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetElse___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__18;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__19 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__19_value;
static const lean_string_object l_Lean_Elab_Do_elabDoLetElse___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__20 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__19_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__21_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__20_value),LEAN_SCALAR_PTR_LITERAL(146, 91, 82, 196, 249, 72, 203, 194)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__21 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__21_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__21_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__22 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__22_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__21_value)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__23 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__23_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__23_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__24 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__24_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetElse___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__22_value),((lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__24_value)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetElse___closed__25 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetElse___closed__25_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetElse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "elabDoLetElse"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 42, 180, 235, 57, 50, 131, 26)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetArrow___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetArrow___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetArrow___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetArrow___lam__1___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Do_elabDoLetArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 48, .m_data = "configuration options are not supported with `←`"};
static const lean_object* l_Lean_Elab_Do_elabDoLetArrow___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoLetArrow___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoLetArrow___closed__1;
static const lean_string_object l_Lean_Elab_Do_elabDoLetArrow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doPatDecl"};
static const lean_object* l_Lean_Elab_Do_elabDoLetArrow___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetArrow___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetArrow___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetArrow___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoLetArrow___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 158, 71, 138, 110, 159, 158, 208)}};
static const lean_object* l_Lean_Elab_Do_elabDoLetArrow___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoLetArrow___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetArrow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetArrow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabDoLetArrow"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 6, 18, 178, 201, 235, 246, 214)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoReassignArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "doReassignArrow"};
static const lean_object* l_Lean_Elab_Do_elabDoReassignArrow___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 63, 28, 32, 90, 193, 231, 114)}};
static const lean_object* l_Lean_Elab_Do_elabDoReassignArrow___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_elabDoReassignArrow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "reassignment with `|` (i.e., \"else clause\") is not supported"};
static const lean_object* l_Lean_Elab_Do_elabDoReassignArrow___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoReassignArrow___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoReassignArrow___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoReassignArrow___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoReassignArrow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoReassignArrow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "elabDoReassignArrow"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 247, 22, 101, 121, 153, 219, 18)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Elab_Do_LetOrReassign_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
lean_object* v_mutTk_x3f_7_; uint8_t v_erased_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v_mutTk_x3f_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_mutTk_x3f_7_);
v_erased_8_ = lean_ctor_get_uint8(v_t_5_, sizeof(void*)*1);
lean_dec_ref_known(v_t_5_, 1);
v___x_9_ = lean_box(v_erased_8_);
v___x_10_ = lean_apply_2(v_k_6_, v_mutTk_x3f_7_, v___x_9_);
return v___x_10_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorElim(lean_object* v_motive_11_, lean_object* v_ctorIdx_12_, lean_object* v_t_13_, lean_object* v_h_14_, lean_object* v_k_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_13_, v_k_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_ctorElim___boxed(lean_object* v_motive_17_, lean_object* v_ctorIdx_18_, lean_object* v_t_19_, lean_object* v_h_20_, lean_object* v_k_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Elab_Do_LetOrReassign_ctorElim(v_motive_17_, v_ctorIdx_18_, v_t_19_, v_h_20_, v_k_21_);
lean_dec(v_ctorIdx_18_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_let_elim___redArg(lean_object* v_t_23_, lean_object* v_let_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_23_, v_let_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_let_elim(lean_object* v_motive_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_let_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_27_, v_let_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_have_elim___redArg(lean_object* v_t_31_, lean_object* v_have_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_31_, v_have_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_have_elim(lean_object* v_motive_34_, lean_object* v_t_35_, lean_object* v_h_36_, lean_object* v_have_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_35_, v_have_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_reassign_elim___redArg(lean_object* v_t_39_, lean_object* v_reassign_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_39_, v_reassign_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_reassign_elim(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_reassign_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_Elab_Do_LetOrReassign_ctorElim___redArg(v_t_43_, v_reassign_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_getLetMutTk_x3f(lean_object* v_letOrReassign_47_){
_start:
{
if (lean_obj_tag(v_letOrReassign_47_) == 0)
{
lean_object* v_mutTk_x3f_48_; 
v_mutTk_x3f_48_ = lean_ctor_get(v_letOrReassign_47_, 0);
lean_inc(v_mutTk_x3f_48_);
return v_mutTk_x3f_48_;
}
else
{
lean_object* v___x_49_; 
v___x_49_ = lean_box(0);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_getLetMutTk_x3f___boxed(lean_object* v_letOrReassign_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_Elab_Do_LetOrReassign_getLetMutTk_x3f(v_letOrReassign_50_);
lean_dec(v_letOrReassign_50_);
return v_res_51_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Do_LetOrReassign_isErasedDecl(lean_object* v_letOrReassign_52_){
_start:
{
if (lean_obj_tag(v_letOrReassign_52_) == 0)
{
uint8_t v_erased_53_; 
v_erased_53_ = lean_ctor_get_uint8(v_letOrReassign_52_, sizeof(void*)*1);
return v_erased_53_;
}
else
{
uint8_t v___x_54_; 
v___x_54_ = 0;
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_isErasedDecl___boxed(lean_object* v_letOrReassign_55_){
_start:
{
uint8_t v_res_56_; lean_object* v_r_57_; 
v_res_56_ = l_Lean_Elab_Do_LetOrReassign_isErasedDecl(v_letOrReassign_55_);
lean_dec(v_letOrReassign_55_);
v_r_57_ = lean_box(v_res_56_);
return v_r_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_isErased___redArg(lean_object* v_letOrReassign_58_, lean_object* v_vars_59_, lean_object* v_a_60_){
_start:
{
switch(lean_obj_tag(v_letOrReassign_58_))
{
case 0:
{
uint8_t v_erased_62_; uint8_t v_tag_63_; lean_object* v___x_64_; 
v_erased_62_ = lean_ctor_get_uint8(v_letOrReassign_58_, sizeof(void*)*1);
v_tag_63_ = 0;
v___x_64_ = lean_box(v_erased_62_);
struct lean_results_1 _res = {v___x_64_, v_tag_63_};
return _res;
}
case 2:
{
lean_object* v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = lean_array_get_size(v_vars_59_);
v___x_67_ = lean_nat_dec_lt(v___x_65_, v___x_66_);
if (v___x_67_ == 0)
{
uint8_t v_tag_68_; lean_object* v___x_69_; 
v_tag_68_ = 0;
v___x_69_ = lean_box(v___x_67_);
struct lean_results_1 _res = {v___x_69_, v_tag_68_};
return _res;
}
else
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___y_72_; uint8_t v___y_73_; 
v___x_70_ = lean_array_fget_borrowed(v_vars_59_, v___x_65_);
v___x_71_ = l_Lean_TSyntax_getId(v___x_70_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_findMutVar_x3f___redArg(v___x_71_, v_a_60_);
v___y_72_ = _res.v0;
v___y_73_ = _res.v1;
}
lean_dec(v___x_71_);
if (v___y_73_ == 0)
{
if (lean_obj_tag(v___y_72_) == 1)
{
lean_object* v_val_74_; uint8_t v_erased_75_; uint8_t v_tag_76_; lean_object* v___x_77_; 
v_val_74_ = lean_ctor_get(v___y_72_, 0);
lean_inc(v_val_74_);
lean_dec_ref_known(v___y_72_, 1);
v_erased_75_ = lean_ctor_get_uint8(v_val_74_, sizeof(void*)*2);
lean_dec(v_val_74_);
v_tag_76_ = 0;
v___x_77_ = lean_box(v_erased_75_);
struct lean_results_1 _res = {v___x_77_, v_tag_76_};
return _res;
}
else
{
uint8_t v___x_78_; uint8_t v_tag_79_; lean_object* v___x_80_; 
lean_dec(v___y_72_);
v___x_78_ = 0;
v_tag_79_ = 0;
v___x_80_ = lean_box(v___x_78_);
struct lean_results_1 _res = {v___x_80_, v_tag_79_};
return _res;
}
}
else
{
uint8_t v_tag_81_; 
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_72_, v_tag_81_};
return _res;
}
}
}
default: 
{
uint8_t v___x_82_; uint8_t v_tag_83_; lean_object* v___x_84_; 
v___x_82_ = 0;
v_tag_83_ = 0;
v___x_84_ = lean_box(v___x_82_);
struct lean_results_1 _res = {v___x_84_, v_tag_83_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_isErased___redArg___boxed(lean_object* v_letOrReassign_85_, lean_object* v_vars_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_isErased___redArg(v_letOrReassign_85_, v_vars_86_, v_a_87_);
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
lean_dec_ref(v_a_87_);
lean_dec_ref(v_vars_86_);
lean_dec(v_letOrReassign_85_);
return v_res_89_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_isErased(lean_object* v_letOrReassign_90_, lean_object* v_vars_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
return l_Lean_Elab_Do_isErased___redArg(v_letOrReassign_90_, v_vars_91_, v_a_92_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_isErased___boxed(lean_object* v_letOrReassign_102_, lean_object* v_vars_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_isErased(v_letOrReassign_102_, v_vars_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec_ref(v_vars_103_);
lean_dec(v_letOrReassign_102_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1(lean_object* v_msgData_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v___x_119_; lean_object* v_env_120_; uint8_t v___x_121_; lean_object* v_env_122_; lean_object* v___x_123_; lean_object* v_toCold_124_; lean_object* v_mctx_125_; lean_object* v_lctx_126_; lean_object* v_options_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_119_ = lean_st_ref_get(v___y_117_);
v_env_120_ = lean_ctor_get(v___x_119_, 0);
lean_inc_ref(v_env_120_);
lean_dec(v___x_119_);
v___x_121_ = 0;
v_env_122_ = l_Lean_Environment_setRecordingDeps(v_env_120_, v___x_121_);
v___x_123_ = lean_st_ref_get(v___y_115_);
v_toCold_124_ = lean_ctor_get(v___y_116_, 0);
v_mctx_125_ = lean_ctor_get(v___x_123_, 0);
lean_inc_ref(v_mctx_125_);
lean_dec(v___x_123_);
v_lctx_126_ = lean_ctor_get(v___y_114_, 2);
v_options_127_ = lean_ctor_get(v_toCold_124_, 2);
lean_inc_ref(v_options_127_);
lean_inc_ref(v_lctx_126_);
v___x_128_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_128_, 0, v_env_122_);
lean_ctor_set(v___x_128_, 1, v_mctx_125_);
lean_ctor_set(v___x_128_, 2, v_lctx_126_);
lean_ctor_set(v___x_128_, 3, v_options_127_);
v___x_129_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
lean_ctor_set(v___x_129_, 1, v_msgData_113_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1(v_msgData_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(lean_object* v_msg_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
lean_object* v_ref_144_; lean_object* v___y_145_; uint8_t v___y_146_; lean_object* v___x_147_; uint8_t v_tag_148_; 
v_ref_144_ = lean_ctor_get(v___y_141_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1(v_msg_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
v___y_145_ = _res.v0;
v___y_146_ = _res.v1;
}
lean_inc(v_ref_144_);
v___x_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_147_, 0, v_ref_144_);
lean_ctor_set(v___x_147_, 1, v___y_145_);
v_tag_148_ = 1;
struct lean_results_1 _res = {v___x_147_, v_tag_148_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg___boxed(lean_object* v_msg_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(v_msg_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(lean_object* v_ref_156_, lean_object* v_msg_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
lean_object* v_toCold_166_; lean_object* v_currRecDepth_167_; lean_object* v_ref_168_; uint16_t v_optionFlags_169_; uint8_t v_suppressElabErrors_170_; uint8_t v_checkDeprecated_171_; uint8_t v_isRecordingDeps_172_; lean_object* v_ref_173_; lean_object* v___x_174_; lean_object* v___y_175_; uint8_t v___y_176_; 
v_toCold_166_ = lean_ctor_get(v___y_163_, 0);
v_currRecDepth_167_ = lean_ctor_get(v___y_163_, 1);
v_ref_168_ = lean_ctor_get(v___y_163_, 2);
v_optionFlags_169_ = lean_ctor_get_uint16(v___y_163_, sizeof(void*)*3);
v_suppressElabErrors_170_ = lean_ctor_get_uint8(v___y_163_, sizeof(void*)*3 + 2);
v_checkDeprecated_171_ = lean_ctor_get_uint8(v___y_163_, sizeof(void*)*3 + 3);
v_isRecordingDeps_172_ = lean_ctor_get_uint8(v___y_163_, sizeof(void*)*3 + 4);
v_ref_173_ = l_Lean_replaceRef(v_ref_156_, v_ref_168_);
lean_inc(v_currRecDepth_167_);
lean_inc_ref(v_toCold_166_);
v___x_174_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_174_, 0, v_toCold_166_);
lean_ctor_set(v___x_174_, 1, v_currRecDepth_167_);
lean_ctor_set(v___x_174_, 2, v_ref_173_);
lean_ctor_set_uint16(v___x_174_, sizeof(void*)*3, v_optionFlags_169_);
lean_ctor_set_uint8(v___x_174_, sizeof(void*)*3 + 2, v_suppressElabErrors_170_);
lean_ctor_set_uint8(v___x_174_, sizeof(void*)*3 + 3, v_checkDeprecated_171_);
lean_ctor_set_uint8(v___x_174_, sizeof(void*)*3 + 4, v_isRecordingDeps_172_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(v_msg_157_, v___y_161_, v___y_162_, v___x_174_, v___y_164_);
v___y_175_ = _res.v0;
v___y_176_ = _res.v1;
}
lean_dec_ref_known(v___x_174_, 3);
struct lean_results_1 _res = {v___y_175_, v___y_176_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg___boxed(lean_object* v_ref_177_, lean_object* v_msg_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(v_ref_177_, v_msg_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v___y_183_);
lean_dec_ref(v___y_182_);
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v_ref_177_);
return v_res_187_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__1(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__0));
v___x_190_ = l_Lean_stringToMessageData(v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__3(void){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__2));
v___x_193_ = l_Lean_stringToMessageData(v___x_192_);
return v___x_193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1(lean_object* v_as_194_, size_t v_sz_195_, size_t v_i_196_, lean_object* v_b_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
lean_object* v_a_207_; uint8_t v___x_212_; 
v___x_212_ = lean_usize_dec_lt(v_i_196_, v_sz_195_);
if (v___x_212_ == 0)
{
uint8_t v_tag_213_; 
v_tag_213_ = 0;
struct lean_results_1 _res = {v_b_197_, v_tag_213_};
return _res;
}
else
{
lean_object* v___x_214_; lean_object* v_a_215_; lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
v___x_214_ = lean_box(0);
v_a_215_ = lean_array_uget_borrowed(v_as_194_, v_i_196_);
v___x_216_ = l_Lean_TSyntax_getId(v_a_215_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_findMutVar_x3f___redArg(v___x_216_, v___y_198_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
if (!lean_is_scalar(v___y_217_))
{
lean_object* v_val_219_; uint8_t v_erased_220_; 
v_val_219_ = lean_ctor_get(v___y_217_, 0);
lean_inc(v_val_219_);
lean_dec_ref_known(v___y_217_, 1);
v_erased_220_ = lean_ctor_get_uint8(v_val_219_, sizeof(void*)*2);
lean_dec(v_val_219_);
if (v_erased_220_ == 0)
{
lean_dec(v___x_216_);
v_a_207_ = v___x_214_;
goto v___jp_206_;
}
else
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___y_226_; uint8_t v___y_227_; 
v___x_221_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__1);
v___x_222_ = l_Lean_MessageData_ofName(v___x_216_);
v___x_223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_221_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___closed__3);
v___x_225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_223_);
lean_ctor_set(v___x_225_, 1, v___x_224_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(v_a_215_, v___x_225_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
lean_dec(v___y_226_);
v_a_207_ = v___x_214_;
goto v___jp_206_;
}
else
{
struct lean_results_1 _res = {v___y_226_, v___y_227_};
return _res;
}
}
}
else
{
lean_dec(v___x_216_);
v_a_207_ = v___x_214_;
goto v___jp_206_;
}
}
else
{
uint8_t v_tag_228_; 
lean_dec(v___x_216_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_217_, v_tag_228_};
return _res;
}
}
v___jp_206_:
{
size_t v___x_208_; size_t v___x_209_; 
v___x_208_ = ((size_t)1ULL);
v___x_209_ = lean_usize_add(v_i_196_, v___x_208_);
v_i_196_ = v___x_209_;
v_b_197_ = v_a_207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1___boxed(lean_object* v_as_229_, lean_object* v_sz_230_, lean_object* v_i_231_, lean_object* v_b_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
size_t v_sz_boxed_241_; size_t v_i_boxed_242_; lean_object* v_res_243_; 
v_sz_boxed_241_ = lean_unbox_usize(v_sz_230_);
lean_dec(v_sz_230_);
v_i_boxed_242_ = lean_unbox_usize(v_i_231_);
lean_dec(v_i_231_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1(v_as_229_, v_sz_boxed_241_, v_i_boxed_242_, v_b_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec_ref(v___y_233_);
lean_dec_ref(v_as_229_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_LetOrReassign_checkMutVars(lean_object* v_letOrReassign_244_, lean_object* v_vars_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
if (lean_obj_tag(v_letOrReassign_244_) == 2)
{
lean_object* v___y_254_; uint8_t v___y_255_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_throwUnlessMutVarsDeclared(v_vars_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
if (v___y_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
lean_dec(v___y_254_);
v___x_256_ = lean_array_get_size(v_vars_245_);
v___x_257_ = lean_unsigned_to_nat(1u);
v___x_258_ = lean_nat_dec_eq(v___x_256_, v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; size_t v_sz_260_; size_t v___x_261_; lean_object* v___y_262_; uint8_t v___y_263_; 
v___x_259_ = lean_box(0);
v_sz_260_ = lean_array_size(v_vars_245_);
v___x_261_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__1(v_vars_245_, v_sz_260_, v___x_261_, v___x_259_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_262_ = _res.v0;
v___y_263_ = _res.v1;
}
if (v___y_263_ == 0)
{
uint8_t v_tag_264_; 
lean_dec(v___y_262_);
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_264_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_262_, v___y_263_};
return _res;
}
}
else
{
lean_object* v___x_265_; uint8_t v_tag_266_; 
v___x_265_ = lean_box(0);
v_tag_266_ = 0;
struct lean_results_1 _res = {v___x_265_, v_tag_266_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_254_, v___y_255_};
return _res;
}
}
else
{
return l_Lean_Elab_Do_checkMutVarsForShadowing(v_vars_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_checkMutVars___boxed(lean_object* v_letOrReassign_269_, lean_object* v_vars_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_LetOrReassign_checkMutVars(v_letOrReassign_269_, v_vars_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_);
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
lean_dec_ref(v_a_274_);
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec_ref(v_a_271_);
lean_dec_ref(v_vars_270_);
lean_dec(v_letOrReassign_269_);
return v_res_279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0(lean_object* v_00_u03b1_280_, lean_object* v_ref_281_, lean_object* v_msg_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(v_ref_281_, v_msg_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___boxed(lean_object* v_00_u03b1_293_, lean_object* v_ref_294_, lean_object* v_msg_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_){
_start:
{
lean_object* v_res_304_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0(v_00_u03b1_293_, v_ref_294_, v_msg_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
lean_dec(v___y_300_);
lean_dec_ref(v___y_299_);
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec_ref(v___y_296_);
lean_dec(v_ref_294_);
return v_res_304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0(lean_object* v_00_u03b1_305_, lean_object* v_msg_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(v_msg_306_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___boxed(lean_object* v_00_u03b1_317_, lean_object* v_msg_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0(v_00_u03b1_317_, v_msg_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec_ref(v___y_319_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo_spec__0(lean_object* v_as_328_, size_t v_sz_329_, size_t v_i_330_, lean_object* v_b_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
uint8_t v___x_340_; 
v___x_340_ = lean_usize_dec_lt(v_i_330_, v_sz_329_);
if (v___x_340_ == 0)
{
uint8_t v_tag_341_; 
v_tag_341_ = 0;
struct lean_results_1 _res = {v_b_331_, v_tag_341_};
return _res;
}
else
{
lean_object* v___x_342_; lean_object* v_a_343_; lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_342_ = lean_box(0);
v_a_343_ = lean_array_uget_borrowed(v_as_328_, v_i_330_);
v___x_344_ = l_Lean_TSyntax_getId(v_a_343_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_registerMutVarAlias(v___x_344_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
size_t v___x_347_; size_t v___x_348_; 
lean_dec(v___y_345_);
v___x_347_ = ((size_t)1ULL);
v___x_348_ = lean_usize_add(v_i_330_, v___x_347_);
v_i_330_ = v___x_348_;
v_b_331_ = v___x_342_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_345_, v___y_346_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo_spec__0___boxed(lean_object* v_as_351_, lean_object* v_sz_352_, lean_object* v_i_353_, lean_object* v_b_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
size_t v_sz_boxed_363_; size_t v_i_boxed_364_; lean_object* v_res_365_; 
v_sz_boxed_363_ = lean_unbox_usize(v_sz_352_);
lean_dec(v_sz_352_);
v_i_boxed_364_ = lean_unbox_usize(v_i_353_);
lean_dec(v_i_353_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo_spec__0(v_as_351_, v_sz_boxed_363_, v_i_boxed_364_, v_b_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec_ref(v_as_351_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo(lean_object* v_letOrReassign_366_, lean_object* v_vars_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_){
_start:
{
if (lean_obj_tag(v_letOrReassign_366_) == 2)
{
lean_object* v___x_376_; size_t v_sz_377_; size_t v___x_378_; lean_object* v___y_379_; uint8_t v___y_380_; 
v___x_376_ = lean_box(0);
v_sz_377_ = lean_array_size(v_vars_367_);
v___x_378_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo_spec__0(v_vars_367_, v_sz_377_, v___x_378_, v___x_376_, v_a_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
if (v___y_380_ == 0)
{
uint8_t v_tag_381_; 
lean_dec(v___y_379_);
v_tag_381_ = 0;
struct lean_results_1 _res = {v___x_376_, v_tag_381_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_379_, v___y_380_};
return _res;
}
}
else
{
lean_object* v___x_382_; uint8_t v_tag_383_; 
v___x_382_ = lean_box(0);
v_tag_383_ = 0;
struct lean_results_1 _res = {v___x_382_, v_tag_383_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo___boxed(lean_object* v_letOrReassign_384_, lean_object* v_vars_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo(v_letOrReassign_384_, v_vars_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec_ref(v_vars_385_);
lean_dec(v_letOrReassign_384_);
return v_res_394_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___lam__0(lean_object* v___x_395_, lean_object* v_b_396_, uint8_t v_a_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_){
_start:
{
return l_Lean_Elab_Do_withErasedProj(v___x_395_, v_b_396_, v_a_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___lam__0___boxed(lean_object* v___x_408_, lean_object* v_b_409_, lean_object* v_a_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
uint8_t v_a_618__boxed_419_; lean_object* v_res_420_; 
v_a_618__boxed_419_ = lean_unbox(v_a_410_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___lam__0(v___x_408_, v_b_409_, v_a_618__boxed_419_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec_ref(v___y_411_);
return v_res_420_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0(uint8_t v_a_421_, lean_object* v_as_422_, size_t v_i_423_, size_t v_stop_424_, lean_object* v_b_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_){
_start:
{
uint8_t v___x_434_; 
v___x_434_ = lean_usize_dec_eq(v_i_423_, v_stop_424_);
if (v___x_434_ == 0)
{
size_t v___x_435_; size_t v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___f_439_; 
v___x_435_ = ((size_t)1ULL);
v___x_436_ = lean_usize_sub(v_i_423_, v___x_435_);
v___x_437_ = lean_array_uget_borrowed(v_as_422_, v___x_436_);
v___x_438_ = lean_box(v_a_421_);
lean_inc(v___x_437_);
v___f_439_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___lam__0___boxed), 11, 3);
lean_closure_set(v___f_439_, 0, v___x_437_);
lean_closure_set(v___f_439_, 1, v_b_425_);
lean_closure_set(v___f_439_, 2, v___x_438_);
v_i_423_ = v___x_436_;
v_b_425_ = v___f_439_;
goto _start;
}
else
{
lean_object* v___x_442_; 
lean_inc(v___y_432_);
lean_inc_ref(v___y_431_);
lean_inc(v___y_430_);
lean_inc_ref(v___y_429_);
lean_inc(v___y_428_);
lean_inc_ref(v___y_427_);
lean_inc_ref(v___y_426_);
v___x_442_ = lean_apply_8(v_b_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_442_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_442_);
lean_dec_ref(v___x_442_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0___boxed(lean_object* v_a_443_, lean_object* v_as_444_, lean_object* v_i_445_, lean_object* v_stop_446_, lean_object* v_b_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
uint8_t v_a_653__boxed_456_; size_t v_i_boxed_457_; size_t v_stop_boxed_458_; lean_object* v_res_459_; 
v_a_653__boxed_456_ = lean_unbox(v_a_443_);
v_i_boxed_457_ = lean_unbox_usize(v_i_445_);
lean_dec(v_i_445_);
v_stop_boxed_458_ = lean_unbox_usize(v_stop_446_);
lean_dec(v_stop_446_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0(v_a_653__boxed_456_, v_as_444_, v_i_boxed_457_, v_stop_boxed_458_, v_b_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
v_res_459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_459_, 0, _res.v0);
}
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec_ref(v___y_448_);
lean_dec_ref(v_as_444_);
return v_res_459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabWithReassignments___lam__0(lean_object* v_letOrReassign_460_, lean_object* v_vars_461_, lean_object* v_k_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_){
_start:
{
lean_object* v___y_471_; uint8_t v___y_472_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_LetOrReassign_registerReassignAliasInfo(v_letOrReassign_460_, v_vars_461_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
v___y_471_ = _res.v0;
v___y_472_ = _res.v1;
}
if (v___y_472_ == 0)
{
lean_object* v___y_473_; uint8_t v___y_474_; 
lean_dec(v___y_471_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_isErased___redArg(v_letOrReassign_460_, v_vars_461_, v___y_463_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
uint8_t v___x_475_; 
v___x_475_ = lean_unbox(v___y_473_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
lean_dec(v___y_473_);
lean_inc(v___y_469_);
lean_inc_ref(v___y_468_);
lean_inc(v___y_467_);
lean_inc_ref(v___y_466_);
lean_inc(v___y_465_);
lean_inc_ref(v___y_464_);
lean_inc_ref(v___y_463_);
v___x_476_ = lean_apply_8(v_k_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_476_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_476_);
lean_dec_ref(v___x_476_);
return _res;
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_477_ = lean_array_get_size(v_vars_461_);
v___x_478_ = lean_unsigned_to_nat(0u);
v___x_479_ = lean_nat_dec_lt(v___x_478_, v___x_477_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
lean_dec(v___y_473_);
lean_inc(v___y_469_);
lean_inc_ref(v___y_468_);
lean_inc(v___y_467_);
lean_inc_ref(v___y_466_);
lean_inc(v___y_465_);
lean_inc_ref(v___y_464_);
lean_inc_ref(v___y_463_);
v___x_480_ = lean_apply_8(v_k_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_480_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_480_);
lean_dec_ref(v___x_480_);
return _res;
}
else
{
size_t v___x_481_; size_t v___x_482_; uint8_t v___x_483_; 
v___x_481_ = lean_usize_of_nat(v___x_477_);
v___x_482_ = ((size_t)0ULL);
v___x_483_ = lean_unbox(v___y_473_);
lean_dec(v___y_473_);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Do_elabWithReassignments_spec__0(v___x_483_, v_vars_461_, v___x_481_, v___x_482_, v_k_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_);
}
}
}
else
{
uint8_t v_tag_486_; 
lean_dec_ref(v_k_462_);
v_tag_486_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_486_};
return _res;
}
}
else
{
uint8_t v_tag_487_; 
lean_dec_ref(v_k_462_);
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_471_, v_tag_487_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabWithReassignments___lam__0___boxed(lean_object* v_letOrReassign_488_, lean_object* v_vars_489_, lean_object* v_k_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
lean_object* v_res_499_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabWithReassignments___lam__0(v_letOrReassign_488_, v_vars_489_, v_k_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec_ref(v___y_491_);
lean_dec_ref(v_vars_489_);
lean_dec(v_letOrReassign_488_);
return v_res_499_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabWithReassignments(lean_object* v_letOrReassign_500_, lean_object* v_vars_501_, lean_object* v_k_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___f_511_; lean_object* v___x_512_; uint8_t v___x_513_; lean_object* v___y_514_; uint8_t v___y_515_; 
lean_inc_ref(v_vars_501_);
lean_inc(v_letOrReassign_500_);
v___f_511_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabWithReassignments___lam__0___boxed), 11, 3);
lean_closure_set(v___f_511_, 0, v_letOrReassign_500_);
lean_closure_set(v___f_511_, 1, v_vars_501_);
lean_closure_set(v___f_511_, 2, v_k_502_);
v___x_512_ = l_Lean_Elab_Do_LetOrReassign_getLetMutTk_x3f(v_letOrReassign_500_);
v___x_513_ = l_Lean_Elab_Do_LetOrReassign_isErasedDecl(v_letOrReassign_500_);
lean_dec(v_letOrReassign_500_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_declareMutVars_x3f___redArg(v___x_512_, v_vars_501_, v___x_513_, v___f_511_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_);
v___y_514_ = _res.v0;
v___y_515_ = _res.v1;
}
lean_dec(v___x_512_);
struct lean_results_1 _res = {v___y_514_, v___y_515_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabWithReassignments___boxed(lean_object* v_letOrReassign_516_, lean_object* v_vars_517_, lean_object* v_k_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
lean_object* v_res_527_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabWithReassignments(v_letOrReassign_516_, v_vars_517_, v_k_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_);
v_res_527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_527_, 0, _res.v0);
}
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
lean_dec(v_a_523_);
lean_dec_ref(v_a_522_);
lean_dec(v_a_521_);
lean_dec_ref(v_a_520_);
lean_dec_ref(v_a_519_);
return v_res_527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___redArg(lean_object* v_a_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v_a_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___redArg___boxed(lean_object* v_a_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
lean_object* v_res_546_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___redArg(v_a_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
v_res_546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_546_, 0, _res.v0);
}
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
return v_res_546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1(lean_object* v_00_u03b1_547_, lean_object* v_a_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v_a_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1___boxed(lean_object* v_00_u03b1_558_, lean_object* v_a_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__1(v_00_u03b1_558_, v_a_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3(lean_object* v_x_575_, lean_object* v_x_576_){
_start:
{
if (!lean_is_scalar(v_x_576_))
{
lean_object* v_head_577_; lean_object* v_tail_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_600_; 
v_head_577_ = lean_ctor_get(v_x_576_, 0);
v_tail_578_ = lean_ctor_get(v_x_576_, 1);
v_isSharedCheck_600_ = !lean_is_exclusive(v_x_576_);
if (v_isSharedCheck_600_ == 0)
{
v___x_580_ = v_x_576_;
v_isShared_581_ = v_isSharedCheck_600_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_tail_578_);
lean_inc(v_head_577_);
lean_dec(v_x_576_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_600_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v_before_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_598_; 
v_before_582_ = lean_ctor_get(v_head_577_, 0);
v_isSharedCheck_598_ = !lean_is_exclusive(v_head_577_);
if (v_isSharedCheck_598_ == 0)
{
lean_object* v_unused_599_; 
v_unused_599_ = lean_ctor_get(v_head_577_, 1);
lean_dec(v_unused_599_);
v___x_584_ = v_head_577_;
v_isShared_585_ = v_isSharedCheck_598_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_before_582_);
lean_dec(v_head_577_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_598_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_588_; 
v___x_586_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__0));
if (v_isShared_585_ == 0)
{
lean_ctor_set_tag(v___x_584_, 8);
lean_ctor_set(v___x_584_, 1, v___x_586_);
lean_ctor_set(v___x_584_, 0, v_x_575_);
v___x_588_ = v___x_584_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_x_575_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v___x_586_);
v___x_588_ = v_reuseFailAlloc_597_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
lean_object* v___x_589_; lean_object* v___x_591_; 
v___x_589_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__3));
if (v_isShared_581_ == 0)
{
lean_ctor_set_tag(v___x_580_, 8);
lean_ctor_set(v___x_580_, 1, v___x_589_);
lean_ctor_set(v___x_580_, 0, v___x_588_);
v___x_591_ = v___x_580_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v___x_589_);
v___x_591_ = v_reuseFailAlloc_596_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = l_Lean_MessageData_ofSyntax(v_before_582_);
v___x_593_ = l_Lean_indentD(v___x_592_);
v___x_594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_591_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
v_x_575_ = v___x_594_;
v_x_576_ = v_tail_578_;
goto _start;
}
}
}
}
}
else
{
return v_x_575_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__2(lean_object* v_opts_601_, lean_object* v_opt_602_){
_start:
{
lean_object* v_name_603_; lean_object* v_defValue_604_; lean_object* v_map_605_; lean_object* v___x_606_; 
v_name_603_ = lean_ctor_get(v_opt_602_, 0);
v_defValue_604_ = lean_ctor_get(v_opt_602_, 1);
v_map_605_ = lean_ctor_get(v_opts_601_, 0);
v___x_606_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_605_, v_name_603_);
if (!lean_is_scalar(v___x_606_))
{
lean_object* v_val_608_; 
v_val_608_ = lean_ctor_get(v___x_606_, 0);
lean_inc(v_val_608_);
lean_dec_ref_known(v___x_606_, 1);
if (lean_obj_tag(v_val_608_) == 1)
{
uint8_t v_v_609_; 
v_v_609_ = lean_ctor_get_uint8(v_val_608_, 0);
lean_dec_ref_known(v_val_608_, 0);
return v_v_609_;
}
else
{
uint8_t v___x_610_; 
lean_dec(v_val_608_);
v___x_610_ = lean_unbox(v_defValue_604_);
return v___x_610_;
}
}
else
{
uint8_t v___x_607_; 
v___x_607_ = lean_unbox(v_defValue_604_);
return v___x_607_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__2___boxed(lean_object* v_opts_611_, lean_object* v_opt_612_){
_start:
{
uint8_t v_res_613_; lean_object* v_r_614_; 
v_res_613_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__2(v_opts_611_, v_opt_612_);
lean_dec_ref(v_opt_612_);
lean_dec_ref(v_opts_611_);
v_r_614_ = lean_box(v_res_613_);
return v_r_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg(lean_object* v_msgData_620_, lean_object* v_macroStack_621_, lean_object* v___y_622_){
_start:
{
lean_object* v___x_624_; lean_object* v___x_625_; uint8_t v___x_626_; 
v___x_624_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_622_);
v___x_625_ = l_Lean_Elab_pp_macroStack;
v___x_626_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__2(v___x_624_, v___x_625_);
lean_dec_ref(v___x_624_);
if (v___x_626_ == 0)
{
uint8_t v_tag_627_; 
lean_dec(v_macroStack_621_);
v_tag_627_ = 0;
struct lean_results_1 _res = {v_msgData_620_, v_tag_627_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_621_))
{
lean_object* v_head_629_; lean_object* v_after_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_645_; 
v_head_629_ = lean_ctor_get(v_macroStack_621_, 0);
lean_inc(v_head_629_);
v_after_630_ = lean_ctor_get(v_head_629_, 1);
v_isSharedCheck_645_ = !lean_is_exclusive(v_head_629_);
if (v_isSharedCheck_645_ == 0)
{
lean_object* v_unused_646_; 
v_unused_646_ = lean_ctor_get(v_head_629_, 0);
lean_dec(v_unused_646_);
v___x_632_ = v_head_629_;
v_isShared_633_ = v_isSharedCheck_645_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_after_630_);
lean_dec(v_head_629_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_645_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_634_; lean_object* v___x_636_; 
v___x_634_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3___closed__0));
if (v_isShared_633_ == 0)
{
lean_ctor_set_tag(v___x_632_, 8);
lean_ctor_set(v___x_632_, 1, v___x_634_);
lean_ctor_set(v___x_632_, 0, v_msgData_620_);
v___x_636_ = v___x_632_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_msgData_620_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v___x_634_);
v___x_636_ = v_reuseFailAlloc_644_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v_msgData_641_; lean_object* v___x_642_; uint8_t v_tag_643_; 
v___x_637_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___closed__2));
v___x_638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
v___x_639_ = l_Lean_MessageData_ofSyntax(v_after_630_);
v___x_640_ = l_Lean_indentD(v___x_639_);
v_msgData_641_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_641_, 0, v___x_638_);
lean_ctor_set(v_msgData_641_, 1, v___x_640_);
v___x_642_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0_spec__3(v_msgData_641_, v_macroStack_621_);
v_tag_643_ = 0;
struct lean_results_1 _res = {v___x_642_, v_tag_643_};
return _res;
}
}
}
else
{
uint8_t v_tag_628_; 
v_tag_628_ = 0;
struct lean_results_1 _res = {v_msgData_620_, v_tag_628_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg___boxed(lean_object* v_msgData_647_, lean_object* v_macroStack_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v_res_651_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg(v_msgData_647_, v_macroStack_648_, v___y_649_);
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
lean_dec_ref(v___y_649_);
return v_res_651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(lean_object* v_msg_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
lean_object* v_ref_660_; lean_object* v_macroStack_661_; lean_object* v___x_662_; lean_object* v___y_663_; uint8_t v___y_664_; lean_object* v___y_665_; uint8_t v___y_666_; lean_object* v___x_667_; uint8_t v_tag_668_; 
v_ref_660_ = lean_ctor_get(v___y_657_, 2);
v_macroStack_661_ = lean_ctor_get(v___y_653_, 1);
v___x_662_ = l_Lean_Elab_getBetterRef(v_ref_660_, v_macroStack_661_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1(v_msg_652_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
lean_inc(v_macroStack_661_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg(v___y_663_, v_macroStack_661_, v___y_657_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
v___x_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_667_, 0, v___x_662_);
lean_ctor_set(v___x_667_, 1, v___y_665_);
v_tag_668_ = 1;
struct lean_results_1 _res = {v___x_667_, v_tag_668_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg___boxed(lean_object* v_msg_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
lean_object* v_res_677_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v_msg_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
return v_res_677_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6(void){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__5));
v___x_689_ = l_Lean_stringToMessageData(v___x_688_);
return v___x_689_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13(void){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_Array_mkArray0___redArg();
return v___x_705_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23(void){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_724_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__22));
v___x_725_ = l_String_toRawSubstring_x27(v___x_724_);
return v___x_725_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment(lean_object* v_letOrReassign_772_, lean_object* v_decl_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
if (lean_obj_tag(v_letOrReassign_772_) == 2)
{
lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_781_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
lean_inc(v_decl_773_);
v___x_782_ = l_Lean_Syntax_isOfKind(v_decl_773_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_783_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_784_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_785_, 0, v___x_783_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_785_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; uint8_t v___x_791_; 
v___x_788_ = lean_unsigned_to_nat(0u);
v___x_789_ = l_Lean_Syntax_getArg(v_decl_773_, v___x_788_);
v___x_790_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
lean_inc(v___x_789_);
v___x_791_ = l_Lean_Syntax_isOfKind(v___x_789_, v___x_790_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; lean_object* v___y_794_; lean_object* v_pattern_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; uint8_t v___x_846_; 
v___x_792_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10));
lean_inc(v___x_789_);
v___x_846_ = l_Lean_Syntax_isOfKind(v___x_789_, v___x_792_);
if (v___x_846_ == 0)
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
lean_dec(v___x_789_);
v___x_847_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_848_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_849_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_849_, 0, v___x_847_);
lean_ctor_set(v___x_849_, 1, v___x_848_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_849_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_852_ = lean_unsigned_to_nat(1u);
v___x_853_ = l_Lean_Syntax_getArg(v___x_789_, v___x_852_);
v___x_854_ = l_Lean_Syntax_matchesNull(v___x_853_, v___x_788_);
if (v___x_854_ == 0)
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
lean_dec(v___x_789_);
v___x_855_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_856_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_855_);
lean_ctor_set(v___x_857_, 1, v___x_856_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_857_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v_pattern_860_; lean_object* v_xType_x3f_862_; lean_object* v___y_863_; lean_object* v___y_864_; lean_object* v___y_865_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___y_868_; lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; 
v_pattern_860_ = l_Lean_Syntax_getArg(v___x_789_, v___x_788_);
v___x_896_ = lean_unsigned_to_nat(2u);
v___x_897_ = l_Lean_Syntax_getArg(v___x_789_, v___x_896_);
v___x_898_ = l_Lean_Syntax_isNone(v___x_897_);
if (v___x_898_ == 0)
{
uint8_t v___x_899_; 
lean_inc(v___x_897_);
v___x_899_ = l_Lean_Syntax_matchesNull(v___x_897_, v___x_852_);
if (v___x_899_ == 0)
{
lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
lean_dec(v___x_897_);
lean_dec(v_pattern_860_);
lean_dec(v___x_789_);
v___x_900_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_901_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_902_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_902_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v___x_905_ = l_Lean_Syntax_getArg(v___x_897_, v___x_788_);
lean_dec(v___x_897_);
v___x_906_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_905_);
v___x_907_ = l_Lean_Syntax_isOfKind(v___x_905_, v___x_906_);
if (v___x_907_ == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec(v___x_905_);
lean_dec(v_pattern_860_);
lean_dec(v___x_789_);
v___x_908_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_909_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_908_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_910_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v_xType_x3f_913_; lean_object* v___x_914_; 
lean_dec(v_decl_773_);
v_xType_x3f_913_ = l_Lean_Syntax_getArg(v___x_905_, v___x_852_);
lean_dec(v___x_905_);
v___x_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_914_, 0, v_xType_x3f_913_);
v_xType_x3f_862_ = v___x_914_;
v___y_863_ = v_a_774_;
v___y_864_ = v_a_775_;
v___y_865_ = v_a_776_;
v___y_866_ = v_a_777_;
v___y_867_ = v_a_778_;
v___y_868_ = v_a_779_;
goto v___jp_861_;
}
}
}
else
{
lean_object* v___x_915_; 
lean_dec(v___x_897_);
lean_dec(v_decl_773_);
v___x_915_ = lean_box(0);
v_xType_x3f_862_ = v___x_915_;
v___y_863_ = v_a_774_;
v___y_864_ = v_a_775_;
v___y_865_ = v_a_776_;
v___y_866_ = v_a_777_;
v___y_867_ = v_a_778_;
v___y_868_ = v_a_779_;
goto v___jp_861_;
}
v___jp_861_:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = lean_unsigned_to_nat(4u);
v___x_870_ = l_Lean_Syntax_getArg(v___x_789_, v___x_869_);
lean_dec(v___x_789_);
if (!lean_is_scalar(v_xType_x3f_862_))
{
lean_object* v_toCold_871_; lean_object* v_val_872_; lean_object* v_ref_873_; lean_object* v_quotContext_874_; lean_object* v_currMacroScope_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v_toCold_871_ = lean_ctor_get(v___y_867_, 0);
v_val_872_ = lean_ctor_get(v_xType_x3f_862_, 0);
lean_inc(v_val_872_);
lean_dec_ref_known(v_xType_x3f_862_, 1);
v_ref_873_ = lean_ctor_get(v___y_867_, 2);
v_quotContext_874_ = lean_ctor_get(v_toCold_871_, 8);
v_currMacroScope_875_ = lean_ctor_get(v_toCold_871_, 9);
v___x_876_ = l_Lean_SourceInfo_fromRef(v_ref_873_, v___x_791_);
v___x_877_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16));
v___x_878_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18));
v___x_879_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19));
lean_inc_n(v___x_876_, 7);
v___x_880_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_876_);
lean_ctor_set(v___x_880_, 1, v___x_879_);
v___x_881_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21));
v___x_882_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23);
v___x_883_ = lean_box(0);
lean_inc(v_currMacroScope_875_);
lean_inc(v_quotContext_874_);
v___x_884_ = l_Lean_addMacroScope(v_quotContext_874_, v___x_883_, v_currMacroScope_875_);
v___x_885_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__35));
v___x_886_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_886_, 0, v___x_876_);
lean_ctor_set(v___x_886_, 1, v___x_882_);
lean_ctor_set(v___x_886_, 2, v___x_884_);
lean_ctor_set(v___x_886_, 3, v___x_885_);
v___x_887_ = l_Lean_Syntax_node1(v___x_876_, v___x_881_, v___x_886_);
v___x_888_ = l_Lean_Syntax_node2(v___x_876_, v___x_878_, v___x_880_, v___x_887_);
v___x_889_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_890_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_876_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_892_ = l_Lean_Syntax_node1(v___x_876_, v___x_891_, v_val_872_);
v___x_893_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37));
v___x_894_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_876_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = l_Lean_Syntax_node5(v___x_876_, v___x_877_, v___x_888_, v_pattern_860_, v___x_890_, v___x_892_, v___x_894_);
v___y_794_ = v___x_870_;
v_pattern_795_ = v___x_895_;
v___y_796_ = v___y_863_;
v___y_797_ = v___y_864_;
v___y_798_ = v___y_865_;
v___y_799_ = v___y_866_;
v___y_800_ = v___y_867_;
v___y_801_ = v___y_868_;
goto v___jp_793_;
}
else
{
v___y_794_ = v___x_870_;
v_pattern_795_ = v_pattern_860_;
v___y_796_ = v___y_863_;
v___y_797_ = v___y_864_;
v___y_798_ = v___y_865_;
v___y_799_ = v___y_866_;
v___y_800_ = v___y_867_;
v___y_801_ = v___y_868_;
goto v___jp_793_;
}
}
}
}
v___jp_793_:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___y_806_; uint8_t v___y_807_; 
v___x_802_ = lean_box(0);
v___x_803_ = lean_box(v___x_782_);
v___x_804_ = lean_box(v___x_782_);
lean_inc(v_pattern_795_);
v___x_805_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTerm___boxed), 11, 4);
lean_closure_set(v___x_805_, 0, v_pattern_795_);
lean_closure_set(v___x_805_, 1, v___x_802_);
lean_closure_set(v___x_805_, 2, v___x_803_);
lean_closure_set(v___x_805_, 3, v___x_804_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___x_805_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
if (v___y_807_ == 0)
{
lean_object* v___x_808_; 
v___x_808_ = lean_infer_type(v___y_806_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
if (lean_ptr_tag(v___x_808_) == 0)
{
lean_object* v_a_809_; lean_object* v___y_810_; uint8_t v___y_811_; 
v_a_809_ = lean_ctor_get(v___x_808_, 0);
lean_inc(v_a_809_);
lean_dec_ref_known(v___x_808_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_a_809_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
lean_object* v_toCold_812_; lean_object* v_ref_813_; lean_object* v_quotContext_814_; lean_object* v_currMacroScope_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v_tag_842_; 
v_toCold_812_ = lean_ctor_get(v___y_800_, 0);
v_ref_813_ = lean_ctor_get(v___y_800_, 2);
v_quotContext_814_ = lean_ctor_get(v_toCold_812_, 8);
v_currMacroScope_815_ = lean_ctor_get(v_toCold_812_, 9);
v___x_816_ = l_Lean_SourceInfo_fromRef(v_ref_813_, v___x_791_);
v___x_817_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_818_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
lean_inc_n(v___x_816_, 11);
v___x_819_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_819_, 0, v___x_816_);
lean_ctor_set(v___x_819_, 1, v___x_817_);
lean_ctor_set(v___x_819_, 2, v___x_818_);
v___x_820_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_821_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_821_, 0, v___x_816_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
v___x_822_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16));
v___x_823_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18));
v___x_824_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19));
v___x_825_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_816_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v___x_826_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21));
v___x_827_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23);
v___x_828_ = lean_box(0);
lean_inc(v_currMacroScope_815_);
lean_inc(v_quotContext_814_);
v___x_829_ = l_Lean_addMacroScope(v_quotContext_814_, v___x_828_, v_currMacroScope_815_);
v___x_830_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__35));
v___x_831_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_831_, 0, v___x_816_);
lean_ctor_set(v___x_831_, 1, v___x_827_);
lean_ctor_set(v___x_831_, 2, v___x_829_);
lean_ctor_set(v___x_831_, 3, v___x_830_);
v___x_832_ = l_Lean_Syntax_node1(v___x_816_, v___x_826_, v___x_831_);
v___x_833_ = l_Lean_Syntax_node2(v___x_816_, v___x_823_, v___x_825_, v___x_832_);
v___x_834_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_835_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_816_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
v___x_836_ = l_Lean_Syntax_node1(v___x_816_, v___x_817_, v___y_810_);
v___x_837_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37));
v___x_838_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_816_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
v___x_839_ = l_Lean_Syntax_node5(v___x_816_, v___x_822_, v___x_833_, v___y_794_, v___x_835_, v___x_836_, v___x_838_);
lean_inc_ref(v___x_819_);
v___x_840_ = l_Lean_Syntax_node5(v___x_816_, v___x_792_, v_pattern_795_, v___x_819_, v___x_819_, v___x_821_, v___x_839_);
v___x_841_ = l_Lean_Syntax_node1(v___x_816_, v___x_781_, v___x_840_);
v_tag_842_ = 0;
struct lean_results_1 _res = {v___x_841_, v_tag_842_};
return _res;
}
else
{
lean_dec(v_pattern_795_);
lean_dec(v___y_794_);
struct lean_results_1 _res = {v___y_810_, v___y_811_};
return _res;
}
}
else
{
lean_object* v_a_843_; uint8_t v_tag_844_; 
lean_dec(v_pattern_795_);
lean_dec(v___y_794_);
v_a_843_ = lean_ctor_get(v___x_808_, 0);
lean_inc(v_a_843_);
lean_dec_ref_known(v___x_808_, 1);
v_tag_844_ = 1;
struct lean_results_1 _res = {v_a_843_, v_tag_844_};
return _res;
}
}
else
{
uint8_t v_tag_845_; 
lean_dec(v_pattern_795_);
lean_dec(v___y_794_);
v_tag_845_ = 1;
struct lean_results_1 _res = {v___y_806_, v_tag_845_};
return _res;
}
}
}
else
{
lean_object* v___x_916_; lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_916_ = l_Lean_Syntax_getArg(v___x_789_, v___x_788_);
v___x_917_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc(v___x_916_);
v___x_918_ = l_Lean_Syntax_isOfKind(v___x_916_, v___x_917_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
lean_dec(v___x_916_);
lean_dec(v___x_789_);
v___x_919_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_920_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_921_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_919_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_921_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v_x_924_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v_a_933_; lean_object* v_xType_x3f_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___x_984_; uint8_t v___x_985_; 
v_x_924_ = l_Lean_Syntax_getArg(v___x_916_, v___x_788_);
lean_dec(v___x_916_);
v___x_984_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v_x_924_);
v___x_985_ = l_Lean_Syntax_isOfKind(v_x_924_, v___x_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
lean_dec(v_x_924_);
lean_dec(v___x_789_);
v___x_986_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_987_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_988_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_986_);
lean_ctor_set(v___x_988_, 1, v___x_987_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_988_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_991_ = lean_unsigned_to_nat(1u);
v___x_992_ = l_Lean_Syntax_getArg(v___x_789_, v___x_991_);
v___x_993_ = l_Lean_Syntax_matchesNull(v___x_992_, v___x_788_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
lean_dec(v_x_924_);
lean_dec(v___x_789_);
v___x_994_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_995_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_994_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_996_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_999_ = lean_unsigned_to_nat(2u);
v___x_1000_ = l_Lean_Syntax_getArg(v___x_789_, v___x_999_);
v___x_1001_ = l_Lean_Syntax_isNone(v___x_1000_);
if (v___x_1001_ == 0)
{
uint8_t v___x_1002_; 
lean_inc(v___x_1000_);
v___x_1002_ = l_Lean_Syntax_matchesNull(v___x_1000_, v___x_991_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
lean_dec(v___x_1000_);
lean_dec(v_x_924_);
lean_dec(v___x_789_);
v___x_1003_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_1004_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_1005_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1003_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_1005_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = l_Lean_Syntax_getArg(v___x_1000_, v___x_788_);
lean_dec(v___x_1000_);
v___x_1009_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_1008_);
v___x_1010_ = l_Lean_Syntax_isOfKind(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
lean_dec(v___x_1008_);
lean_dec(v_x_924_);
lean_dec(v___x_789_);
v___x_1011_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__6);
v___x_1012_ = l_Lean_MessageData_ofSyntax(v_decl_773_);
v___x_1013_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1011_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v___x_1013_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
}
else
{
lean_object* v_xType_x3f_1016_; lean_object* v___x_1017_; 
lean_dec(v_decl_773_);
v_xType_x3f_1016_ = l_Lean_Syntax_getArg(v___x_1008_, v___x_991_);
lean_dec(v___x_1008_);
v___x_1017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1017_, 0, v_xType_x3f_1016_);
v_xType_x3f_963_ = v___x_1017_;
v___y_964_ = v_a_774_;
v___y_965_ = v_a_775_;
v___y_966_ = v_a_776_;
v___y_967_ = v_a_777_;
v___y_968_ = v_a_778_;
v___y_969_ = v_a_779_;
goto v___jp_962_;
}
}
}
else
{
lean_object* v___x_1018_; 
lean_dec(v___x_1000_);
lean_dec(v_decl_773_);
v___x_1018_ = lean_box(0);
v_xType_x3f_963_ = v___x_1018_;
v___y_964_ = v_a_774_;
v___y_965_ = v_a_775_;
v___y_966_ = v_a_776_;
v___y_967_ = v_a_777_;
v___y_968_ = v_a_778_;
v___y_969_ = v_a_779_;
goto v___jp_962_;
}
}
}
v___jp_925_:
{
lean_object* v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v___x_934_ = lean_box(0);
lean_inc(v_x_924_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTermEnsuringType(v_x_924_, v_a_933_, v___x_782_, v___x_782_, v___x_934_, v___y_932_, v___y_927_, v___y_926_, v___y_931_, v___y_928_, v___y_930_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___y_938_; uint8_t v___y_939_; 
lean_dec(v___y_935_);
v___x_937_ = l_Lean_TSyntax_getId(v_x_924_);
{
struct lean_results_1 _res = l_Lean_Meta_getLocalDeclFromUserName(v___x_937_, v___y_926_, v___y_931_, v___y_928_, v___y_930_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
lean_object* v___x_940_; lean_object* v___y_941_; uint8_t v___y_942_; 
v___x_940_ = l_Lean_LocalDecl_type(v___y_938_);
lean_dec(v___y_938_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v___x_940_, v___y_932_, v___y_927_, v___y_926_, v___y_931_, v___y_928_, v___y_930_);
v___y_941_ = _res.v0;
v___y_942_ = _res.v1;
}
if (v___y_942_ == 0)
{
lean_object* v_ref_943_; uint8_t v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v_tag_959_; 
v_ref_943_ = lean_ctor_get(v___y_928_, 2);
v___x_944_ = 0;
v___x_945_ = l_Lean_SourceInfo_fromRef(v_ref_943_, v___x_944_);
lean_inc_n(v___x_945_, 7);
v___x_946_ = l_Lean_Syntax_node1(v___x_945_, v___x_917_, v_x_924_);
v___x_947_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_948_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_949_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_949_, 0, v___x_945_);
lean_ctor_set(v___x_949_, 1, v___x_947_);
lean_ctor_set(v___x_949_, 2, v___x_948_);
v___x_950_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
v___x_951_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_952_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_952_, 0, v___x_945_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = l_Lean_Syntax_node2(v___x_945_, v___x_950_, v___x_952_, v___y_941_);
v___x_954_ = l_Lean_Syntax_node1(v___x_945_, v___x_947_, v___x_953_);
v___x_955_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_956_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_945_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = l_Lean_Syntax_node5(v___x_945_, v___x_790_, v___x_946_, v___x_949_, v___x_954_, v___x_956_, v___y_929_);
v___x_958_ = l_Lean_Syntax_node1(v___x_945_, v___x_781_, v___x_957_);
v_tag_959_ = 0;
struct lean_results_1 _res = {v___x_958_, v_tag_959_};
return _res;
}
else
{
lean_dec(v___y_929_);
lean_dec(v_x_924_);
struct lean_results_1 _res = {v___y_941_, v___y_942_};
return _res;
}
}
else
{
uint8_t v_tag_960_; 
lean_dec(v___y_929_);
lean_dec(v_x_924_);
v_tag_960_ = 1;
struct lean_results_1 _res = {v___y_938_, v_tag_960_};
return _res;
}
}
else
{
uint8_t v_tag_961_; 
lean_dec(v___y_929_);
lean_dec(v_x_924_);
v_tag_961_ = 1;
struct lean_results_1 _res = {v___y_935_, v_tag_961_};
return _res;
}
}
v___jp_962_:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_unsigned_to_nat(4u);
v___x_971_ = l_Lean_Syntax_getArg(v___x_789_, v___x_970_);
lean_dec(v___x_789_);
if (!lean_is_scalar(v_xType_x3f_963_))
{
lean_object* v_val_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_983_; 
v_val_973_ = lean_ctor_get(v_xType_x3f_963_, 0);
v_isSharedCheck_983_ = !lean_is_exclusive(v_xType_x3f_963_);
if (v_isSharedCheck_983_ == 0)
{
v___x_975_ = v_xType_x3f_963_;
v_isShared_976_ = v_isSharedCheck_983_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_val_973_);
lean_dec(v_xType_x3f_963_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_983_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___y_977_; uint8_t v___y_978_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v_val_973_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
lean_object* v___x_980_; 
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 0, v___y_977_);
v___x_980_ = v___x_975_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___y_977_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
v___y_926_ = v___y_966_;
v___y_927_ = v___y_965_;
v___y_928_ = v___y_968_;
v___y_929_ = v___x_971_;
v___y_930_ = v___y_969_;
v___y_931_ = v___y_967_;
v___y_932_ = v___y_964_;
v_a_933_ = v___x_980_;
goto v___jp_925_;
}
}
else
{
uint8_t v_tag_982_; 
lean_del_object(v___x_975_);
lean_dec(v___x_971_);
lean_dec(v_x_924_);
v_tag_982_ = 1;
struct lean_results_1 _res = {v___y_977_, v_tag_982_};
return _res;
}
}
}
else
{
lean_object* v___x_972_; 
v___x_972_ = lean_box(0);
v___y_926_ = v___y_966_;
v___y_927_ = v___y_965_;
v___y_928_ = v___y_968_;
v___y_929_ = v___x_971_;
v___y_930_ = v___y_969_;
v___y_931_ = v___y_967_;
v___y_932_ = v___y_964_;
v_a_933_ = v___x_972_;
goto v___jp_925_;
}
}
}
}
}
}
else
{
uint8_t v_tag_1019_; 
v_tag_1019_ = 0;
struct lean_results_1 _res = {v_decl_773_, v_tag_1019_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___boxed(lean_object* v_letOrReassign_1020_, lean_object* v_decl_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment(v_letOrReassign_1020_, v_decl_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
lean_dec(v_a_1027_);
lean_dec_ref(v_a_1026_);
lean_dec(v_a_1025_);
lean_dec_ref(v_a_1024_);
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
lean_dec(v_letOrReassign_1020_);
return v_res_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0(lean_object* v_00_u03b1_1030_, lean_object* v_msg_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___redArg(v_msg_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0___boxed(lean_object* v_00_u03b1_1041_, lean_object* v_msg_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v_res_1050_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0(v_00_u03b1_1041_, v_msg_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
v_res_1050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1050_, 0, _res.v0);
}
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec(v___y_1044_);
lean_dec_ref(v___y_1043_);
return v_res_1050_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0(lean_object* v_msgData_1051_, lean_object* v_macroStack_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___redArg(v_msgData_1051_, v_macroStack_1052_, v___y_1057_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0___boxed(lean_object* v_msgData_1062_, lean_object* v_macroStack_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment_spec__0_spec__0(v_msgData_1062_, v_macroStack_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
return v_res_1071_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__1(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__0));
v___x_1074_ = l_Lean_stringToMessageData(v___x_1073_);
return v___x_1074_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__3(void){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__2));
v___x_1077_ = l_Lean_stringToMessageData(v___x_1076_);
return v___x_1077_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo(lean_object* v_config_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_){
_start:
{
uint8_t v_postponeValue_1087_; uint8_t v_generalize_1088_; lean_object* v_eq_x3f_1089_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1104_; lean_object* v___y_1105_; lean_object* v___y_1106_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; 
v_postponeValue_1087_ = lean_ctor_get_uint8(v_config_1078_, sizeof(void*)*1 + 3);
v_generalize_1088_ = lean_ctor_get_uint8(v_config_1078_, sizeof(void*)*1 + 4);
v_eq_x3f_1089_ = lean_ctor_get(v_config_1078_, 0);
if (v_postponeValue_1087_ == 0)
{
v___y_1104_ = v_a_1079_;
v___y_1105_ = v_a_1080_;
v___y_1106_ = v_a_1081_;
v___y_1107_ = v_a_1082_;
v___y_1108_ = v_a_1083_;
v___y_1109_ = v_a_1084_;
v___y_1110_ = v_a_1085_;
goto v___jp_1103_;
}
else
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__3, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__3);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(v___x_1114_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_);
}
v___jp_1090_:
{
if (lean_obj_tag(v_eq_x3f_1089_) == 1)
{
lean_object* v_val_1098_; 
v_val_1098_ = lean_ctor_get(v_eq_x3f_1089_, 0);
return l_Lean_Elab_Do_checkMutVarsForShadowingOne(v_val_1098_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
}
else
{
lean_object* v___x_1101_; uint8_t v_tag_1102_; 
v___x_1101_ = lean_box(0);
v_tag_1102_ = 0;
struct lean_results_1 _res = {v___x_1101_, v_tag_1102_};
return _res;
}
}
v___jp_1103_:
{
if (v_generalize_1088_ == 0)
{
v___y_1091_ = v___y_1104_;
v___y_1092_ = v___y_1105_;
v___y_1093_ = v___y_1106_;
v___y_1094_ = v___y_1107_;
v___y_1095_ = v___y_1108_;
v___y_1096_ = v___y_1109_;
v___y_1097_ = v___y_1110_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1111_; 
v___x_1111_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__1, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__1_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___closed__1);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(v___x_1111_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo___boxed(lean_object* v_config_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v_res_1126_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo(v_config_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_);
v_res_1126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1126_, 0, _res.v0);
}
lean_dec(v_a_1124_);
lean_dec_ref(v_a_1123_);
lean_dec(v_a_1122_);
lean_dec_ref(v_a_1121_);
lean_dec(v_a_1120_);
lean_dec_ref(v_a_1119_);
lean_dec_ref(v_a_1118_);
lean_dec_ref(v_config_1117_);
return v_res_1126_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1127_ = lean_box(0);
v___x_1128_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1128_);
lean_ctor_set(v___x_1129_, 1, v___x_1127_);
return v___x_1129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg(){
_start:
{
lean_object* v___x_1131_; uint8_t v_tag_1132_; 
v___x_1131_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___closed__0);
v_tag_1132_ = 1;
struct lean_results_1 _res = {v___x_1131_, v_tag_1132_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg___boxed(lean_object* v___y_1133_){
_start:
{
lean_object* v_res_1134_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
v_res_1134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1134_, 0, _res.v0);
}
return v_res_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0(lean_object* v_00_u03b1_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___boxed(lean_object* v_00_u03b1_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v_res_1155_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0(v_00_u03b1_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec_ref(v___y_1147_);
return v_res_1155_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__2));
v___x_1164_ = l_String_toRawSubstring_x27(v___x_1163_);
return v___x_1164_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__9(void){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1176_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__4));
v___x_1177_ = l_String_toRawSubstring_x27(v___x_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl(lean_object* v_decl_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_){
_start:
{
lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1209_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
lean_inc(v_decl_1200_);
v___x_1210_ = l_Lean_Syntax_isOfKind(v_decl_1200_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_dec(v_decl_1200_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1213_ = lean_unsigned_to_nat(0u);
v___x_1214_ = l_Lean_Syntax_getArg(v_decl_1200_, v___x_1213_);
lean_dec(v_decl_1200_);
v___x_1215_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
lean_inc(v___x_1214_);
v___x_1216_ = l_Lean_Syntax_isOfKind(v___x_1214_, v___x_1215_);
if (v___x_1216_ == 0)
{
lean_dec(v___x_1214_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; 
v___x_1219_ = l_Lean_Syntax_getArg(v___x_1214_, v___x_1213_);
v___x_1220_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc(v___x_1219_);
v___x_1221_ = l_Lean_Syntax_isOfKind(v___x_1219_, v___x_1220_);
if (v___x_1221_ == 0)
{
lean_dec(v___x_1219_);
lean_dec(v___x_1214_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_1224_; lean_object* v_t_x3f_1226_; lean_object* v___y_1227_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v___x_1224_ = l_Lean_Syntax_getArg(v___x_1219_, v___x_1213_);
lean_dec(v___x_1219_);
v___x_1304_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v___x_1224_);
v___x_1305_ = l_Lean_Syntax_isOfKind(v___x_1224_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_dec(v___x_1224_);
lean_dec(v___x_1214_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_1308_; lean_object* v___x_1309_; uint8_t v___x_1310_; 
v___x_1308_ = lean_unsigned_to_nat(1u);
v___x_1309_ = l_Lean_Syntax_getArg(v___x_1214_, v___x_1308_);
v___x_1310_ = l_Lean_Syntax_matchesNull(v___x_1309_, v___x_1213_);
if (v___x_1310_ == 0)
{
lean_dec(v___x_1224_);
lean_dec(v___x_1214_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_1313_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1313_ = lean_unsigned_to_nat(2u);
v___x_1314_ = l_Lean_Syntax_getArg(v___x_1214_, v___x_1313_);
v___x_1315_ = l_Lean_Syntax_isNone(v___x_1314_);
if (v___x_1315_ == 0)
{
uint8_t v___x_1316_; 
lean_inc(v___x_1314_);
v___x_1316_ = l_Lean_Syntax_matchesNull(v___x_1314_, v___x_1308_);
if (v___x_1316_ == 0)
{
lean_dec(v___x_1314_);
lean_dec(v___x_1224_);
lean_dec(v___x_1214_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1319_ = l_Lean_Syntax_getArg(v___x_1314_, v___x_1213_);
lean_dec(v___x_1314_);
v___x_1320_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_1319_);
v___x_1321_ = l_Lean_Syntax_isOfKind(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_dec(v___x_1319_);
lean_dec(v___x_1224_);
lean_dec(v___x_1214_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_t_x3f_1324_; lean_object* v___x_1325_; 
v_t_x3f_1324_ = l_Lean_Syntax_getArg(v___x_1319_, v___x_1308_);
lean_dec(v___x_1319_);
v___x_1325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1325_, 0, v_t_x3f_1324_);
v_t_x3f_1226_ = v___x_1325_;
v___y_1227_ = v_a_1206_;
goto v___jp_1225_;
}
}
}
else
{
lean_object* v___x_1326_; 
lean_dec(v___x_1314_);
v___x_1326_ = lean_box(0);
v_t_x3f_1226_ = v___x_1326_;
v___y_1227_ = v_a_1206_;
goto v___jp_1225_;
}
}
}
v___jp_1225_:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1228_ = lean_unsigned_to_nat(4u);
v___x_1229_ = l_Lean_Syntax_getArg(v___x_1214_, v___x_1228_);
lean_dec(v___x_1214_);
if (!lean_is_scalar(v_t_x3f_1226_))
{
lean_object* v_toCold_1253_; lean_object* v_val_1254_; lean_object* v_ref_1255_; lean_object* v_quotContext_1256_; lean_object* v_currMacroScope_1257_; uint8_t v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; uint8_t v_tag_1303_; 
v_toCold_1253_ = lean_ctor_get(v___y_1227_, 0);
v_val_1254_ = lean_ctor_get(v_t_x3f_1226_, 0);
lean_inc(v_val_1254_);
lean_dec_ref_known(v_t_x3f_1226_, 1);
v_ref_1255_ = lean_ctor_get(v___y_1227_, 2);
v_quotContext_1256_ = lean_ctor_get(v_toCold_1253_, 8);
v_currMacroScope_1257_ = lean_ctor_get(v_toCold_1253_, 9);
v___x_1258_ = 0;
v___x_1259_ = l_Lean_SourceInfo_fromRef(v_ref_1255_, v___x_1258_);
lean_inc_n(v___x_1259_, 19);
v___x_1260_ = l_Lean_Syntax_node1(v___x_1259_, v___x_1220_, v___x_1224_);
v___x_1261_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_1262_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_1263_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1259_);
lean_ctor_set(v___x_1263_, 1, v___x_1261_);
lean_ctor_set(v___x_1263_, 2, v___x_1262_);
v___x_1264_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
v___x_1265_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_1266_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1259_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
v___x_1267_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1));
v___x_1268_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__9, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__9_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__9);
v___x_1269_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__10));
lean_inc_n(v_currMacroScope_1257_, 3);
lean_inc_n(v_quotContext_1256_, 3);
v___x_1270_ = l_Lean_addMacroScope(v_quotContext_1256_, v___x_1269_, v_currMacroScope_1257_);
v___x_1271_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__14));
v___x_1272_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1259_);
lean_ctor_set(v___x_1272_, 1, v___x_1268_);
lean_ctor_set(v___x_1272_, 2, v___x_1270_);
lean_ctor_set(v___x_1272_, 3, v___x_1271_);
v___x_1273_ = l_Lean_Syntax_node1(v___x_1259_, v___x_1261_, v_val_1254_);
lean_inc(v___x_1273_);
v___x_1274_ = l_Lean_Syntax_node2(v___x_1259_, v___x_1267_, v___x_1272_, v___x_1273_);
lean_inc_ref(v___x_1266_);
v___x_1275_ = l_Lean_Syntax_node2(v___x_1259_, v___x_1264_, v___x_1266_, v___x_1274_);
v___x_1276_ = l_Lean_Syntax_node1(v___x_1259_, v___x_1261_, v___x_1275_);
v___x_1277_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_1278_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1259_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3);
v___x_1280_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6));
v___x_1281_ = l_Lean_addMacroScope(v_quotContext_1256_, v___x_1280_, v_currMacroScope_1257_);
v___x_1282_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__8));
v___x_1283_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1259_);
lean_ctor_set(v___x_1283_, 1, v___x_1279_);
lean_ctor_set(v___x_1283_, 2, v___x_1281_);
lean_ctor_set(v___x_1283_, 3, v___x_1282_);
v___x_1284_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__16));
v___x_1285_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__18));
v___x_1286_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19));
v___x_1287_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1259_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
v___x_1288_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21));
v___x_1289_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23);
v___x_1290_ = lean_box(0);
v___x_1291_ = l_Lean_addMacroScope(v_quotContext_1256_, v___x_1290_, v_currMacroScope_1257_);
v___x_1292_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__17));
v___x_1293_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1259_);
lean_ctor_set(v___x_1293_, 1, v___x_1289_);
lean_ctor_set(v___x_1293_, 2, v___x_1291_);
lean_ctor_set(v___x_1293_, 3, v___x_1292_);
v___x_1294_ = l_Lean_Syntax_node1(v___x_1259_, v___x_1288_, v___x_1293_);
v___x_1295_ = l_Lean_Syntax_node2(v___x_1259_, v___x_1285_, v___x_1287_, v___x_1294_);
v___x_1296_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37));
v___x_1297_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1259_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
v___x_1298_ = l_Lean_Syntax_node5(v___x_1259_, v___x_1284_, v___x_1295_, v___x_1229_, v___x_1266_, v___x_1273_, v___x_1297_);
v___x_1299_ = l_Lean_Syntax_node1(v___x_1259_, v___x_1261_, v___x_1298_);
v___x_1300_ = l_Lean_Syntax_node2(v___x_1259_, v___x_1267_, v___x_1283_, v___x_1299_);
v___x_1301_ = l_Lean_Syntax_node5(v___x_1259_, v___x_1215_, v___x_1260_, v___x_1263_, v___x_1276_, v___x_1278_, v___x_1300_);
v___x_1302_ = l_Lean_Syntax_node1(v___x_1259_, v___x_1209_, v___x_1301_);
v_tag_1303_ = 0;
struct lean_results_1 _res = {v___x_1302_, v_tag_1303_};
return _res;
}
else
{
lean_object* v_toCold_1230_; lean_object* v_ref_1231_; lean_object* v_quotContext_1232_; lean_object* v_currMacroScope_1233_; uint8_t v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v_tag_1252_; 
v_toCold_1230_ = lean_ctor_get(v___y_1227_, 0);
v_ref_1231_ = lean_ctor_get(v___y_1227_, 2);
v_quotContext_1232_ = lean_ctor_get(v_toCold_1230_, 8);
v_currMacroScope_1233_ = lean_ctor_get(v_toCold_1230_, 9);
v___x_1234_ = 0;
v___x_1235_ = l_Lean_SourceInfo_fromRef(v_ref_1231_, v___x_1234_);
lean_inc_n(v___x_1235_, 7);
v___x_1236_ = l_Lean_Syntax_node1(v___x_1235_, v___x_1220_, v___x_1224_);
v___x_1237_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_1238_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_1239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1235_);
lean_ctor_set(v___x_1239_, 1, v___x_1237_);
lean_ctor_set(v___x_1239_, 2, v___x_1238_);
v___x_1240_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_1241_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1235_);
lean_ctor_set(v___x_1241_, 1, v___x_1240_);
v___x_1242_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1));
v___x_1243_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__3);
v___x_1244_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__6));
lean_inc(v_currMacroScope_1233_);
lean_inc(v_quotContext_1232_);
v___x_1245_ = l_Lean_addMacroScope(v_quotContext_1232_, v___x_1244_, v_currMacroScope_1233_);
v___x_1246_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__8));
v___x_1247_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1235_);
lean_ctor_set(v___x_1247_, 1, v___x_1243_);
lean_ctor_set(v___x_1247_, 2, v___x_1245_);
lean_ctor_set(v___x_1247_, 3, v___x_1246_);
v___x_1248_ = l_Lean_Syntax_node1(v___x_1235_, v___x_1237_, v___x_1229_);
v___x_1249_ = l_Lean_Syntax_node2(v___x_1235_, v___x_1242_, v___x_1247_, v___x_1248_);
lean_inc_ref(v___x_1239_);
v___x_1250_ = l_Lean_Syntax_node5(v___x_1235_, v___x_1215_, v___x_1236_, v___x_1239_, v___x_1239_, v___x_1241_, v___x_1249_);
v___x_1251_ = l_Lean_Syntax_node1(v___x_1235_, v___x_1209_, v___x_1250_);
v_tag_1252_ = 0;
struct lean_results_1 _res = {v___x_1251_, v_tag_1252_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___boxed(lean_object* v_decl_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_){
_start:
{
lean_object* v_res_1336_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl(v_decl_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_);
v_res_1336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1336_, 0, _res.v0);
}
lean_dec(v_a_1334_);
lean_dec_ref(v_a_1333_);
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
lean_dec_ref(v_a_1328_);
return v_res_1336_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg(lean_object* v_lctx_1337_, lean_object* v_x_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
lean_object* v_keyedConfig_1346_; uint8_t v_trackZetaDelta_1347_; lean_object* v_zetaDeltaSet_1348_; lean_object* v_localInstances_1349_; lean_object* v_defEqCtx_x3f_1350_; lean_object* v_synthPendingDepth_1351_; lean_object* v_customCanUnfoldPredicate_x3f_1352_; uint8_t v_univApprox_1353_; uint8_t v_inTypeClassResolution_1354_; uint8_t v_cacheInferType_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v_keyedConfig_1346_ = lean_ctor_get(v___y_1341_, 0);
v_trackZetaDelta_1347_ = lean_ctor_get_uint8(v___y_1341_, sizeof(void*)*7);
v_zetaDeltaSet_1348_ = lean_ctor_get(v___y_1341_, 1);
v_localInstances_1349_ = lean_ctor_get(v___y_1341_, 3);
v_defEqCtx_x3f_1350_ = lean_ctor_get(v___y_1341_, 4);
v_synthPendingDepth_1351_ = lean_ctor_get(v___y_1341_, 5);
v_customCanUnfoldPredicate_x3f_1352_ = lean_ctor_get(v___y_1341_, 6);
v_univApprox_1353_ = lean_ctor_get_uint8(v___y_1341_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1354_ = lean_ctor_get_uint8(v___y_1341_, sizeof(void*)*7 + 2);
v_cacheInferType_1355_ = lean_ctor_get_uint8(v___y_1341_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_1352_);
lean_inc(v_synthPendingDepth_1351_);
lean_inc(v_defEqCtx_x3f_1350_);
lean_inc_ref(v_localInstances_1349_);
lean_inc(v_zetaDeltaSet_1348_);
lean_inc_ref(v_keyedConfig_1346_);
v___x_1356_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1356_, 0, v_keyedConfig_1346_);
lean_ctor_set(v___x_1356_, 1, v_zetaDeltaSet_1348_);
lean_ctor_set(v___x_1356_, 2, v_lctx_1337_);
lean_ctor_set(v___x_1356_, 3, v_localInstances_1349_);
lean_ctor_set(v___x_1356_, 4, v_defEqCtx_x3f_1350_);
lean_ctor_set(v___x_1356_, 5, v_synthPendingDepth_1351_);
lean_ctor_set(v___x_1356_, 6, v_customCanUnfoldPredicate_x3f_1352_);
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*7, v_trackZetaDelta_1347_);
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*7 + 1, v_univApprox_1353_);
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1354_);
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*7 + 3, v_cacheInferType_1355_);
lean_inc(v___y_1344_);
lean_inc_ref(v___y_1343_);
lean_inc(v___y_1342_);
lean_inc(v___y_1340_);
lean_inc_ref(v___y_1339_);
v___x_1357_ = lean_apply_7(v_x_1338_, v___y_1339_, v___y_1340_, v___x_1356_, v___y_1342_, v___y_1343_, v___y_1344_, lean_box(0));
if (lean_ptr_tag(v___x_1357_) == 0)
{
lean_object* v_a_1358_; uint8_t v_tag_1359_; 
v_a_1358_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_a_1358_);
lean_dec_ref_known(v___x_1357_, 1);
v_tag_1359_ = 0;
struct lean_results_1 _res = {v_a_1358_, v_tag_1359_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1357_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1357_);
lean_dec_ref(v___x_1357_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg___boxed(lean_object* v_lctx_1360_, lean_object* v_x_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg(v_lctx_1360_, v_x_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
return v_res_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2(lean_object* v_00_u03b1_1370_, lean_object* v_lctx_1371_, lean_object* v_x_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg(v_lctx_1371_, v_x_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___boxed(lean_object* v_00_u03b1_1382_, lean_object* v_lctx_1383_, lean_object* v_x_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v_res_1392_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2(v_00_u03b1_1382_, v_lctx_1383_, v_x_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg(lean_object* v_e_1393_, lean_object* v___y_1394_){
_start:
{
uint8_t v___x_1396_; 
v___x_1396_ = l_Lean_Expr_hasMVar(v_e_1393_);
if (v___x_1396_ == 0)
{
uint8_t v_tag_1397_; 
v_tag_1397_ = 0;
struct lean_results_1 _res = {v_e_1393_, v_tag_1397_};
return _res;
}
else
{
lean_object* v___x_1398_; lean_object* v_mctx_1399_; lean_object* v___x_1400_; lean_object* v_fst_1401_; lean_object* v_snd_1402_; lean_object* v___x_1403_; lean_object* v_cache_1404_; lean_object* v_zetaDeltaFVarIds_1405_; lean_object* v_postponed_1406_; lean_object* v_diag_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1416_; 
v___x_1398_ = lean_st_ref_get(v___y_1394_);
v_mctx_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc_ref(v_mctx_1399_);
lean_dec(v___x_1398_);
v___x_1400_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1393_, v_mctx_1399_);
v_fst_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_fst_1401_);
v_snd_1402_ = lean_ctor_get(v___x_1400_, 1);
lean_inc(v_snd_1402_);
lean_dec_ref(v___x_1400_);
v___x_1403_ = lean_st_ref_take(v___y_1394_);
v_cache_1404_ = lean_ctor_get(v___x_1403_, 1);
v_zetaDeltaFVarIds_1405_ = lean_ctor_get(v___x_1403_, 2);
v_postponed_1406_ = lean_ctor_get(v___x_1403_, 3);
v_diag_1407_ = lean_ctor_get(v___x_1403_, 4);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1403_);
if (v_isSharedCheck_1416_ == 0)
{
lean_object* v_unused_1417_; 
v_unused_1417_ = lean_ctor_get(v___x_1403_, 0);
lean_dec(v_unused_1417_);
v___x_1409_ = v___x_1403_;
v_isShared_1410_ = v_isSharedCheck_1416_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_diag_1407_);
lean_inc(v_postponed_1406_);
lean_inc(v_zetaDeltaFVarIds_1405_);
lean_inc(v_cache_1404_);
lean_dec(v___x_1403_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1416_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1412_; 
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 0, v_snd_1402_);
v___x_1412_ = v___x_1409_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_snd_1402_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_cache_1404_);
lean_ctor_set(v_reuseFailAlloc_1415_, 2, v_zetaDeltaFVarIds_1405_);
lean_ctor_set(v_reuseFailAlloc_1415_, 3, v_postponed_1406_);
lean_ctor_set(v_reuseFailAlloc_1415_, 4, v_diag_1407_);
v___x_1412_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; uint8_t v_tag_1414_; 
v___x_1413_ = lean_st_ref_put(v___y_1394_, v___x_1412_);
v_tag_1414_ = 0;
struct lean_results_1 _res = {v_fst_1401_, v_tag_1414_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg___boxed(lean_object* v_e_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg(v_e_1418_, v___y_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v___y_1419_);
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4(lean_object* v_e_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg(v_e_1422_, v___y_1427_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___boxed(lean_object* v_e_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
lean_object* v_res_1442_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4(v_e_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
v_res_1442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1442_, 0, _res.v0);
}
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec_ref(v___y_1434_);
return v_res_1442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___lam__0(lean_object* v_k_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v_b_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v___x_1453_; 
lean_inc(v___y_1451_);
lean_inc_ref(v___y_1450_);
lean_inc(v___y_1449_);
lean_inc_ref(v___y_1448_);
lean_inc(v___y_1446_);
lean_inc_ref(v___y_1445_);
lean_inc_ref(v___y_1444_);
v___x_1453_ = lean_apply_9(v_k_1443_, v_b_1447_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1453_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1453_);
lean_dec_ref(v___x_1453_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___lam__0___boxed(lean_object* v_k_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v_b_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___lam__0(v_k_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v_b_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
lean_dec(v___y_1457_);
lean_dec_ref(v___y_1456_);
lean_dec_ref(v___y_1455_);
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(lean_object* v_name_1465_, lean_object* v_type_1466_, lean_object* v_val_1467_, lean_object* v_k_1468_, uint8_t v_nondep_1469_, uint8_t v_kind_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v___f_1479_; lean_object* v___y_1480_; uint8_t v___y_1481_; 
lean_inc(v___y_1473_);
lean_inc_ref(v___y_1472_);
lean_inc_ref(v___y_1471_);
v___f_1479_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1479_, 0, v_k_1468_);
lean_closure_set(v___f_1479_, 1, v___y_1471_);
lean_closure_set(v___f_1479_, 2, v___y_1472_);
lean_closure_set(v___f_1479_, 3, v___y_1473_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1465_, v_type_1466_, v_val_1467_, v___f_1479_, v_nondep_1469_, v_kind_1470_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
struct lean_results_1 _res = {v___y_1480_, v___y_1481_};
return _res;
}
else
{
uint8_t v_tag_1482_; 
v_tag_1482_ = 1;
struct lean_results_1 _res = {v___y_1480_, v_tag_1482_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg___boxed(lean_object* v_name_1483_, lean_object* v_type_1484_, lean_object* v_val_1485_, lean_object* v_k_1486_, lean_object* v_nondep_1487_, lean_object* v_kind_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
uint8_t v_nondep_boxed_1497_; uint8_t v_kind_boxed_1498_; lean_object* v_res_1499_; 
v_nondep_boxed_1497_ = lean_unbox(v_nondep_1487_);
v_kind_boxed_1498_ = lean_unbox(v_kind_1488_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(v_name_1483_, v_type_1484_, v_val_1485_, v_k_1486_, v_nondep_boxed_1497_, v_kind_boxed_1498_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_);
v_res_1499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1499_, 0, _res.v0);
}
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec_ref(v___y_1489_);
return v_res_1499_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5(lean_object* v_00_u03b1_1500_, lean_object* v_name_1501_, lean_object* v_type_1502_, lean_object* v_val_1503_, lean_object* v_k_1504_, uint8_t v_nondep_1505_, uint8_t v_kind_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(v_name_1501_, v_type_1502_, v_val_1503_, v_k_1504_, v_nondep_1505_, v_kind_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___boxed(lean_object* v_00_u03b1_1517_, lean_object* v_name_1518_, lean_object* v_type_1519_, lean_object* v_val_1520_, lean_object* v_k_1521_, lean_object* v_nondep_1522_, lean_object* v_kind_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
uint8_t v_nondep_boxed_1532_; uint8_t v_kind_boxed_1533_; lean_object* v_res_1534_; 
v_nondep_boxed_1532_ = lean_unbox(v_nondep_1522_);
v_kind_boxed_1533_ = lean_unbox(v_kind_1523_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5(v_00_u03b1_1517_, v_name_1518_, v_type_1519_, v_val_1520_, v_k_1521_, v_nondep_boxed_1532_, v_kind_boxed_1533_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_);
v_res_1534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1534_, 0, _res.v0);
}
lean_dec(v___y_1530_);
lean_dec_ref(v___y_1529_);
lean_dec(v___y_1528_);
lean_dec_ref(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec_ref(v___y_1524_);
return v_res_1534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__0(lean_object* v_value_1535_, lean_object* v___x_1536_, uint8_t v___x_1537_, lean_object* v___x_1538_, lean_object* v___x_1539_, uint8_t v___x_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v___y_1548_; uint8_t v___y_1549_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTermEnsuringType(v_value_1535_, v___x_1536_, v___x_1537_, v___x_1537_, v___x_1538_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
uint8_t v___x_1550_; 
v___x_1550_ = 1;
return l_Lean_Meta_mkLambdaFVars(v___x_1539_, v___y_1548_, v___x_1540_, v___x_1540_, v___x_1540_, v___x_1537_, v___x_1550_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
}
else
{
struct lean_results_1 _res = {v___y_1548_, v___y_1549_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__0___boxed(lean_object* v_value_1553_, lean_object* v___x_1554_, lean_object* v___x_1555_, lean_object* v___x_1556_, lean_object* v___x_1557_, lean_object* v___x_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
uint8_t v___x_84916__boxed_1566_; uint8_t v___x_84919__boxed_1567_; lean_object* v_res_1568_; 
v___x_84916__boxed_1566_ = lean_unbox(v___x_1555_);
v___x_84919__boxed_1567_ = lean_unbox(v___x_1558_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__0(v_value_1553_, v___x_1554_, v___x_84916__boxed_1566_, v___x_1556_, v___x_1557_, v___x_84919__boxed_1567_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
v_res_1568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1568_, 0, _res.v0);
}
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec_ref(v___x_1557_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__1(size_t v_sz_1569_, size_t v_i_1570_, lean_object* v_bs_1571_){
_start:
{
uint8_t v___x_1572_; 
v___x_1572_ = lean_usize_dec_lt(v_i_1570_, v_sz_1569_);
if (v___x_1572_ == 0)
{
return v_bs_1571_;
}
else
{
lean_object* v_v_1573_; lean_object* v_snd_1574_; lean_object* v___x_1575_; lean_object* v_bs_x27_1576_; size_t v___x_1577_; size_t v___x_1578_; lean_object* v___x_1579_; 
v_v_1573_ = lean_array_uget_borrowed(v_bs_1571_, v_i_1570_);
v_snd_1574_ = lean_ctor_get(v_v_1573_, 1);
lean_inc(v_snd_1574_);
v___x_1575_ = lean_unsigned_to_nat(0u);
v_bs_x27_1576_ = lean_array_uset(v_bs_1571_, v_i_1570_, v___x_1575_);
v___x_1577_ = ((size_t)1ULL);
v___x_1578_ = lean_usize_add(v_i_1570_, v___x_1577_);
v___x_1579_ = lean_array_uset(v_bs_x27_1576_, v_i_1570_, v_snd_1574_);
v_i_1570_ = v___x_1578_;
v_bs_1571_ = v___x_1579_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__1___boxed(lean_object* v_sz_1581_, lean_object* v_i_1582_, lean_object* v_bs_1583_){
_start:
{
size_t v_sz_boxed_1584_; size_t v_i_boxed_1585_; lean_object* v_res_1586_; 
v_sz_boxed_1584_ = lean_unbox_usize(v_sz_1581_);
lean_dec(v_sz_1581_);
v_i_boxed_1585_ = lean_unbox_usize(v_i_1582_);
lean_dec(v_i_1582_);
v_res_1586_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__1(v_sz_boxed_1584_, v_i_boxed_1585_, v_bs_1583_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4_spec__15___redArg(lean_object* v_x_1587_, lean_object* v_x_1588_, lean_object* v_x_1589_, lean_object* v_x_1590_){
_start:
{
lean_object* v_ks_1591_; lean_object* v_vs_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1616_; 
v_ks_1591_ = lean_ctor_get(v_x_1587_, 0);
v_vs_1592_ = lean_ctor_get(v_x_1587_, 1);
v_isSharedCheck_1616_ = !lean_is_exclusive(v_x_1587_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1594_ = v_x_1587_;
v_isShared_1595_ = v_isSharedCheck_1616_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_vs_1592_);
lean_inc(v_ks_1591_);
lean_dec(v_x_1587_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1616_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v___x_1596_; uint8_t v___x_1597_; 
v___x_1596_ = lean_array_get_size(v_ks_1591_);
v___x_1597_ = lean_nat_dec_lt(v_x_1588_, v___x_1596_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1601_; 
lean_dec(v_x_1588_);
v___x_1598_ = lean_array_push(v_ks_1591_, v_x_1589_);
v___x_1599_ = lean_array_push(v_vs_1592_, v_x_1590_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 1, v___x_1599_);
lean_ctor_set(v___x_1594_, 0, v___x_1598_);
v___x_1601_ = v___x_1594_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v___x_1598_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v___x_1599_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
else
{
lean_object* v_k_x27_1603_; uint8_t v___x_1604_; 
v_k_x27_1603_ = lean_array_fget_borrowed(v_ks_1591_, v_x_1588_);
v___x_1604_ = l_Lean_instBEqFVarId_beq(v_x_1589_, v_k_x27_1603_);
if (v___x_1604_ == 0)
{
lean_object* v___x_1606_; 
if (v_isShared_1595_ == 0)
{
v___x_1606_ = v___x_1594_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_ks_1591_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_vs_1592_);
v___x_1606_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = lean_unsigned_to_nat(1u);
v___x_1608_ = lean_nat_add(v_x_1588_, v___x_1607_);
lean_dec(v_x_1588_);
v_x_1587_ = v___x_1606_;
v_x_1588_ = v___x_1608_;
goto _start;
}
}
else
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1614_; 
v___x_1611_ = lean_array_fset(v_ks_1591_, v_x_1588_, v_x_1589_);
v___x_1612_ = lean_array_fset(v_vs_1592_, v_x_1588_, v_x_1590_);
lean_dec(v_x_1588_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 1, v___x_1612_);
lean_ctor_set(v___x_1594_, 0, v___x_1611_);
v___x_1614_ = v___x_1594_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v___x_1611_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v___x_1612_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4___redArg(lean_object* v_n_1617_, lean_object* v_k_1618_, lean_object* v_v_1619_){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_unsigned_to_nat(0u);
v___x_1621_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4_spec__15___redArg(v_n_1617_, v___x_1620_, v_k_1618_, v_v_1619_);
return v___x_1621_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1622_; 
v___x_1622_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(lean_object* v_x_1623_, size_t v_x_1624_, size_t v_x_1625_, lean_object* v_x_1626_, lean_object* v_x_1627_){
_start:
{
if (lean_ptr_tag(v_x_1623_) == 0)
{
lean_object* v_es_1628_; size_t v___x_1629_; size_t v___x_1630_; lean_object* v_j_1631_; lean_object* v___x_1632_; uint8_t v___x_1633_; 
v_es_1628_ = lean_ctor_get(v_x_1623_, 0);
v___x_1629_ = ((size_t)31ULL);
v___x_1630_ = lean_usize_land(v_x_1624_, v___x_1629_);
v_j_1631_ = lean_usize_to_nat(v___x_1630_);
v___x_1632_ = lean_array_get_size(v_es_1628_);
v___x_1633_ = lean_nat_dec_lt(v_j_1631_, v___x_1632_);
if (v___x_1633_ == 0)
{
lean_dec(v_j_1631_);
lean_dec(v_x_1627_);
lean_dec(v_x_1626_);
return v_x_1623_;
}
else
{
lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1673_; 
lean_inc_ref(v_es_1628_);
v_isSharedCheck_1673_ = !lean_is_exclusive(v_x_1623_);
if (v_isSharedCheck_1673_ == 0)
{
lean_object* v_unused_1674_; 
v_unused_1674_ = lean_ctor_get(v_x_1623_, 0);
lean_dec(v_unused_1674_);
v___x_1635_ = v_x_1623_;
v_isShared_1636_ = v_isSharedCheck_1673_;
goto v_resetjp_1634_;
}
else
{
lean_dec(v_x_1623_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1673_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v_xs_1637_; lean_object* v_v_1638_; lean_object* v___x_1639_; lean_object* v_xs_x27_1640_; lean_object* v___y_1642_; 
v_xs_1637_ = lean_ensure_exclusive_array(v_es_1628_);
v_v_1638_ = lean_array_fget_borrowed(v_xs_1637_, v_j_1631_);
v___x_1639_ = lean_box(0);
v_xs_x27_1640_ = lean_array_fset_exclusive_no_dec(v_xs_1637_, v_j_1631_, v___x_1639_);
switch(lean_obj_tag(v_v_1638_))
{
case 0:
{
lean_object* v_key_1647_; lean_object* v_val_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1658_; 
v_key_1647_ = lean_ctor_get(v_v_1638_, 0);
v_val_1648_ = lean_ctor_get(v_v_1638_, 1);
v_isSharedCheck_1658_ = !lean_is_exclusive(v_v_1638_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1650_ = v_v_1638_;
v_isShared_1651_ = v_isSharedCheck_1658_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_val_1648_);
lean_inc(v_key_1647_);
lean_dec(v_v_1638_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1658_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
uint8_t v___x_1652_; 
v___x_1652_ = l_Lean_instBEqFVarId_beq(v_x_1626_, v_key_1647_);
if (v___x_1652_ == 0)
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
lean_del_object(v___x_1650_);
v___x_1653_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1647_, v_val_1648_, v_x_1626_, v_x_1627_);
v___x_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1653_);
v___y_1642_ = v___x_1654_;
goto v___jp_1641_;
}
else
{
lean_object* v___x_1656_; 
lean_dec(v_val_1648_);
lean_dec(v_key_1647_);
if (v_isShared_1651_ == 0)
{
lean_ctor_set(v___x_1650_, 1, v_x_1627_);
lean_ctor_set(v___x_1650_, 0, v_x_1626_);
v___x_1656_ = v___x_1650_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_x_1626_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_x_1627_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
v___y_1642_ = v___x_1656_;
goto v___jp_1641_;
}
}
}
}
case 1:
{
lean_object* v_node_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1671_; 
v_node_1659_ = lean_ctor_get(v_v_1638_, 0);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_v_1638_);
if (v_isSharedCheck_1671_ == 0)
{
v___x_1661_ = v_v_1638_;
v_isShared_1662_ = v_isSharedCheck_1671_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_node_1659_);
lean_dec(v_v_1638_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1671_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
size_t v___x_1663_; size_t v___x_1664_; size_t v___x_1665_; size_t v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1669_; 
v___x_1663_ = ((size_t)5ULL);
v___x_1664_ = lean_usize_shift_right(v_x_1624_, v___x_1663_);
v___x_1665_ = ((size_t)1ULL);
v___x_1666_ = lean_usize_add(v_x_1625_, v___x_1665_);
v___x_1667_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(v_node_1659_, v___x_1664_, v___x_1666_, v_x_1626_, v_x_1627_);
if (v_isShared_1662_ == 0)
{
lean_ctor_set(v___x_1661_, 0, v___x_1667_);
v___x_1669_ = v___x_1661_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
v___y_1642_ = v___x_1669_;
goto v___jp_1641_;
}
}
}
case 2:
{
lean_object* v___x_1672_; 
v___x_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1672_, 0, v_x_1626_);
lean_ctor_set(v___x_1672_, 1, v_x_1627_);
v___y_1642_ = v___x_1672_;
goto v___jp_1641_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1641_:
{
lean_object* v___x_1643_; lean_object* v___x_1645_; 
v___x_1643_ = lean_array_fset(v_xs_x27_1640_, v_j_1631_, v___y_1642_);
lean_dec(v_j_1631_);
if (v_isShared_1636_ == 0)
{
lean_ctor_set(v___x_1635_, 0, v___x_1643_);
v___x_1645_ = v___x_1635_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v___x_1643_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
}
}
}
else
{
lean_object* v_ks_1675_; lean_object* v_vs_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1694_; 
v_ks_1675_ = lean_ctor_get(v_x_1623_, 0);
v_vs_1676_ = lean_ctor_get(v_x_1623_, 1);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_x_1623_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1678_ = v_x_1623_;
v_isShared_1679_ = v_isSharedCheck_1694_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_vs_1676_);
lean_inc(v_ks_1675_);
lean_dec(v_x_1623_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1694_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
lean_object* v___x_1681_; 
if (v_isShared_1679_ == 0)
{
v___x_1681_ = v___x_1678_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_ks_1675_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_vs_1676_);
v___x_1681_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
lean_object* v_newNode_1682_; size_t v___x_1683_; uint8_t v___x_1684_; 
v_newNode_1682_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4___redArg(v___x_1681_, v_x_1626_, v_x_1627_);
v___x_1683_ = ((size_t)7ULL);
v___x_1684_ = lean_usize_dec_le(v___x_1683_, v_x_1625_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1685_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1682_);
v___x_1686_ = lean_unsigned_to_nat(4u);
v___x_1687_ = lean_nat_dec_lt(v___x_1685_, v___x_1686_);
lean_dec(v___x_1685_);
if (v___x_1687_ == 0)
{
lean_object* v_ks_1688_; lean_object* v_vs_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v_ks_1688_ = lean_ctor_get(v_newNode_1682_, 0);
lean_inc_ref(v_ks_1688_);
v_vs_1689_ = lean_ctor_get(v_newNode_1682_, 1);
lean_inc_ref(v_vs_1689_);
lean_dec_ref(v_newNode_1682_);
v___x_1690_ = lean_unsigned_to_nat(0u);
v___x_1691_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___closed__0);
v___x_1692_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg(v_x_1625_, v_ks_1688_, v_vs_1689_, v___x_1690_, v___x_1691_);
lean_dec_ref(v_vs_1689_);
lean_dec_ref(v_ks_1688_);
return v___x_1692_;
}
else
{
return v_newNode_1682_;
}
}
else
{
return v_newNode_1682_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg(size_t v_depth_1695_, lean_object* v_keys_1696_, lean_object* v_vals_1697_, lean_object* v_i_1698_, lean_object* v_entries_1699_){
_start:
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = lean_array_get_size(v_keys_1696_);
v___x_1701_ = lean_nat_dec_lt(v_i_1698_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_dec(v_i_1698_);
return v_entries_1699_;
}
else
{
lean_object* v_k_1702_; lean_object* v_v_1703_; uint64_t v___x_1704_; size_t v_h_1705_; size_t v___x_1706_; lean_object* v___x_1707_; size_t v___x_1708_; size_t v___x_1709_; size_t v___x_1710_; size_t v_h_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v_k_1702_ = lean_array_fget_borrowed(v_keys_1696_, v_i_1698_);
v_v_1703_ = lean_array_fget_borrowed(v_vals_1697_, v_i_1698_);
v___x_1704_ = l_Lean_instHashableFVarId_hash(v_k_1702_);
v_h_1705_ = lean_uint64_to_usize(v___x_1704_);
v___x_1706_ = ((size_t)5ULL);
v___x_1707_ = lean_unsigned_to_nat(1u);
v___x_1708_ = ((size_t)1ULL);
v___x_1709_ = lean_usize_sub(v_depth_1695_, v___x_1708_);
v___x_1710_ = lean_usize_mul(v___x_1706_, v___x_1709_);
v_h_1711_ = lean_usize_shift_right(v_h_1705_, v___x_1710_);
v___x_1712_ = lean_nat_add(v_i_1698_, v___x_1707_);
lean_dec(v_i_1698_);
lean_inc(v_v_1703_);
lean_inc(v_k_1702_);
v___x_1713_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(v_entries_1699_, v_h_1711_, v_depth_1695_, v_k_1702_, v_v_1703_);
v_i_1698_ = v___x_1712_;
v_entries_1699_ = v___x_1713_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg___boxed(lean_object* v_depth_1715_, lean_object* v_keys_1716_, lean_object* v_vals_1717_, lean_object* v_i_1718_, lean_object* v_entries_1719_){
_start:
{
size_t v_depth_boxed_1720_; lean_object* v_res_1721_; 
v_depth_boxed_1720_ = lean_unbox_usize(v_depth_1715_);
lean_dec(v_depth_1715_);
v_res_1721_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg(v_depth_boxed_1720_, v_keys_1716_, v_vals_1717_, v_i_1718_, v_entries_1719_);
lean_dec_ref(v_vals_1717_);
lean_dec_ref(v_keys_1716_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg___boxed(lean_object* v_x_1722_, lean_object* v_x_1723_, lean_object* v_x_1724_, lean_object* v_x_1725_, lean_object* v_x_1726_){
_start:
{
size_t v_x_85052__boxed_1727_; size_t v_x_85053__boxed_1728_; lean_object* v_res_1729_; 
v_x_85052__boxed_1727_ = lean_unbox_usize(v_x_1723_);
lean_dec(v_x_1723_);
v_x_85053__boxed_1728_ = lean_unbox_usize(v_x_1724_);
lean_dec(v_x_1724_);
v_res_1729_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(v_x_1722_, v_x_85052__boxed_1727_, v_x_85053__boxed_1728_, v_x_1725_, v_x_1726_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0___redArg(lean_object* v_x_1730_, lean_object* v_x_1731_, lean_object* v_x_1732_){
_start:
{
uint64_t v___x_1733_; size_t v___x_1734_; size_t v___x_1735_; lean_object* v___x_1736_; 
v___x_1733_ = l_Lean_instHashableFVarId_hash(v_x_1731_);
v___x_1734_ = lean_uint64_to_usize(v___x_1733_);
v___x_1735_ = ((size_t)1ULL);
v___x_1736_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(v_x_1730_, v___x_1734_, v___x_1735_, v_x_1731_, v_x_1732_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__3(lean_object* v_as_1737_, size_t v_i_1738_, size_t v_stop_1739_, lean_object* v_b_1740_){
_start:
{
lean_object* v___y_1742_; uint8_t v___x_1746_; 
v___x_1746_ = lean_usize_dec_eq(v_i_1738_, v_stop_1739_);
if (v___x_1746_ == 0)
{
lean_object* v_fvarIdToDecl_1747_; lean_object* v_decls_1748_; lean_object* v_auxDeclToFullName_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v_fvarIdToDecl_1747_ = lean_ctor_get(v_b_1740_, 0);
v_decls_1748_ = lean_ctor_get(v_b_1740_, 1);
v_auxDeclToFullName_1749_ = lean_ctor_get(v_b_1740_, 2);
v___x_1750_ = lean_array_uget_borrowed(v_as_1737_, v_i_1738_);
v___x_1751_ = l_Lean_Expr_fvarId_x21(v___x_1750_);
v___x_1752_ = lean_local_ctx_find(v_b_1740_, v___x_1751_);
lean_dec(v___x_1751_);
if (!lean_is_scalar(v___x_1752_))
{
lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1779_; 
lean_inc(v_auxDeclToFullName_1749_);
lean_inc_ref(v_decls_1748_);
lean_inc_ref(v_fvarIdToDecl_1747_);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_b_1740_);
if (v_isSharedCheck_1779_ == 0)
{
lean_object* v_unused_1780_; lean_object* v_unused_1781_; lean_object* v_unused_1782_; 
v_unused_1780_ = lean_ctor_get(v_b_1740_, 2);
lean_dec(v_unused_1780_);
v_unused_1781_ = lean_ctor_get(v_b_1740_, 1);
lean_dec(v_unused_1781_);
v_unused_1782_ = lean_ctor_get(v_b_1740_, 0);
lean_dec(v_unused_1782_);
v___x_1754_ = v_b_1740_;
v_isShared_1755_ = v_isSharedCheck_1779_;
goto v_resetjp_1753_;
}
else
{
lean_dec(v_b_1740_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1779_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v_val_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1778_; 
v_val_1756_ = lean_ctor_get(v___x_1752_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1752_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1758_ = v___x_1752_;
v_isShared_1759_ = v_isSharedCheck_1778_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_val_1756_);
lean_dec(v___x_1752_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1778_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1774_; lean_object* v_fvarId_1777_; 
v___x_1760_ = l_Lean_LocalDecl_type(v_val_1756_);
v___x_1761_ = l_Lean_Expr_cleanupAnnotations(v___x_1760_);
lean_dec_ref(v___x_1760_);
v___x_1762_ = l_Lean_LocalDecl_setType(v_val_1756_, v___x_1761_);
v_fvarId_1777_ = lean_ctor_get(v___x_1762_, 1);
lean_inc(v_fvarId_1777_);
v___y_1774_ = v_fvarId_1777_;
goto v___jp_1773_;
v___jp_1763_:
{
lean_object* v___x_1767_; 
if (v_isShared_1759_ == 0)
{
lean_ctor_set(v___x_1758_, 0, v___x_1762_);
v___x_1767_ = v___x_1758_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___x_1762_);
v___x_1767_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1768_; lean_object* v___x_1770_; 
v___x_1768_ = l_Lean_PersistentArray_set___redArg(v_decls_1748_, v___y_1765_, v___x_1767_);
lean_dec(v___y_1765_);
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 1, v___x_1768_);
lean_ctor_set(v___x_1754_, 0, v___y_1764_);
v___x_1770_ = v___x_1754_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___y_1764_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1771_, 2, v_auxDeclToFullName_1749_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
v___y_1742_ = v___x_1770_;
goto v___jp_1741_;
}
}
}
v___jp_1773_:
{
lean_object* v___x_1775_; lean_object* v_index_1776_; 
lean_inc_ref(v___x_1762_);
v___x_1775_ = l_Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0___redArg(v_fvarIdToDecl_1747_, v___y_1774_, v___x_1762_);
v_index_1776_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_index_1776_);
v___y_1764_ = v___x_1775_;
v___y_1765_ = v_index_1776_;
goto v___jp_1763_;
}
}
}
}
else
{
v___y_1742_ = v_b_1740_;
goto v___jp_1741_;
}
}
else
{
return v_b_1740_;
}
v___jp_1741_:
{
size_t v___x_1743_; size_t v___x_1744_; 
v___x_1743_ = ((size_t)1ULL);
v___x_1744_ = lean_usize_add(v_i_1738_, v___x_1743_);
v_i_1738_ = v___x_1744_;
v_b_1740_ = v___y_1742_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__3___boxed(lean_object* v_as_1783_, lean_object* v_i_1784_, lean_object* v_stop_1785_, lean_object* v_b_1786_){
_start:
{
size_t v_i_boxed_1787_; size_t v_stop_boxed_1788_; lean_object* v_res_1789_; 
v_i_boxed_1787_ = lean_unbox_usize(v_i_1784_);
lean_dec(v_i_1784_);
v_stop_boxed_1788_ = lean_unbox_usize(v_stop_1785_);
lean_dec(v_stop_1785_);
v_res_1789_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__3(v_as_1783_, v_i_boxed_1787_, v_stop_boxed_1788_, v_b_1786_);
lean_dec_ref(v_as_1783_);
return v_res_1789_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; 
v___x_1791_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__0));
v___x_1792_ = l_Lean_stringToMessageData(v___x_1791_);
return v___x_1792_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__2));
v___x_1795_ = l_Lean_stringToMessageData(v___x_1794_);
return v___x_1795_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__4));
v___x_1798_ = l_Lean_stringToMessageData(v___x_1797_);
return v___x_1798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__1(lean_object* v_type_1801_, lean_object* v_value_1802_, uint8_t v___x_1803_, uint8_t v___x_1804_, lean_object* v___x_1805_, uint8_t v___y_1806_, lean_object* v_xs_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_){
_start:
{
size_t v_sz_1815_; size_t v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
v_sz_1815_ = lean_array_size(v_xs_1807_);
v___x_1816_ = ((size_t)0ULL);
v___x_1817_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__1(v_sz_1815_, v___x_1816_, v_xs_1807_);
lean_inc(v_type_1801_);
v___x_1818_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabType___boxed), 8, 1);
lean_closure_set(v___x_1818_, 0, v_type_1801_);
v___x_1819_ = 2;
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1818_, v___x_1819_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
if (v___y_1821_ == 0)
{
lean_object* v___y_1823_; lean_object* v___y_1839_; 
if (v___y_1806_ == 0)
{
lean_object* v___x_1860_; 
v___x_1860_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
v___y_1839_ = v___x_1860_;
goto v___jp_1838_;
}
else
{
lean_object* v___x_1861_; 
v___x_1861_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__7));
v___y_1839_ = v___x_1861_;
goto v___jp_1838_;
}
v___jp_1822_:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___f_1828_; lean_object* v___y_1829_; uint8_t v___y_1830_; 
lean_inc(v___y_1820_);
v___x_1824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1824_, 0, v___y_1820_);
v___x_1825_ = lean_box(0);
v___x_1826_ = lean_box(v___x_1803_);
v___x_1827_ = lean_box(v___x_1804_);
lean_inc_ref(v___x_1817_);
v___f_1828_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__0___boxed), 13, 6);
lean_closure_set(v___f_1828_, 0, v_value_1802_);
lean_closure_set(v___f_1828_, 1, v___x_1824_);
lean_closure_set(v___f_1828_, 2, v___x_1826_);
lean_closure_set(v___f_1828_, 3, v___x_1825_);
lean_closure_set(v___f_1828_, 4, v___x_1817_);
lean_closure_set(v___f_1828_, 5, v___x_1827_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__2___redArg(v___y_1823_, v___f_1828_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
if (v___y_1830_ == 0)
{
uint8_t v___x_1831_; lean_object* v___y_1832_; uint8_t v___y_1833_; 
v___x_1831_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1817_, v___y_1820_, v___x_1804_, v___x_1803_, v___x_1803_, v___x_1831_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
lean_dec_ref(v___x_1817_);
if (v___y_1833_ == 0)
{
lean_object* v___x_1834_; uint8_t v_tag_1835_; 
v___x_1834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1834_, 0, v___y_1832_);
lean_ctor_set(v___x_1834_, 1, v___y_1829_);
v_tag_1835_ = 0;
struct lean_results_1 _res = {v___x_1834_, v_tag_1835_};
return _res;
}
else
{
uint8_t v_tag_1836_; 
lean_dec(v___y_1829_);
v_tag_1836_ = 1;
struct lean_results_1 _res = {v___y_1832_, v_tag_1836_};
return _res;
}
}
else
{
uint8_t v_tag_1837_; 
lean_dec(v___y_1820_);
lean_dec_ref(v___x_1817_);
v_tag_1837_ = 1;
struct lean_results_1 _res = {v___y_1829_, v_tag_1837_};
return _res;
}
}
v___jp_1838_:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___y_1845_; uint8_t v___y_1846_; 
v___x_1840_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__1, &l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__1_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__1);
lean_inc_ref(v___y_1839_);
v___x_1841_ = l_Lean_stringToMessageData(v___y_1839_);
lean_inc_ref(v___x_1841_);
v___x_1842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1840_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
v___x_1843_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__3, &l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__3_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__3);
v___x_1844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v___x_1843_);
lean_inc(v_type_1801_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_registerCustomErrorIfMVar___redArg(v___y_1820_, v_type_1801_, v___x_1844_, v___y_1809_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___y_1851_; uint8_t v___y_1852_; 
lean_dec(v___y_1845_);
v___x_1847_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__5, &l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__5_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__5);
v___x_1848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1847_);
lean_ctor_set(v___x_1848_, 1, v___x_1841_);
v___x_1849_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
lean_ctor_set(v___x_1849_, 1, v___x_1843_);
v___x_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1850_, 0, v___x_1849_);
lean_inc(v___y_1820_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_registerLevelMVarErrorExprInfo___redArg(v___y_1820_, v_type_1801_, v___x_1850_, v___y_1809_, v___y_1810_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
if (v___y_1852_ == 0)
{
lean_object* v_lctx_1853_; lean_object* v___x_1854_; uint8_t v___x_1855_; 
lean_dec(v___y_1851_);
v_lctx_1853_ = lean_ctor_get(v___y_1810_, 2);
v___x_1854_ = lean_array_get_size(v___x_1817_);
v___x_1855_ = lean_nat_dec_lt(v___x_1805_, v___x_1854_);
if (v___x_1855_ == 0)
{
lean_inc_ref(v_lctx_1853_);
v___y_1823_ = v_lctx_1853_;
goto v___jp_1822_;
}
else
{
size_t v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = lean_usize_of_nat(v___x_1854_);
lean_inc_ref(v_lctx_1853_);
v___x_1857_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__3(v___x_1817_, v___x_1816_, v___x_1856_, v_lctx_1853_);
v___y_1823_ = v___x_1857_;
goto v___jp_1822_;
}
}
else
{
uint8_t v_tag_1858_; 
lean_dec(v___y_1820_);
lean_dec_ref(v___x_1817_);
lean_dec(v_value_1802_);
v_tag_1858_ = 1;
struct lean_results_1 _res = {v___y_1851_, v_tag_1858_};
return _res;
}
}
else
{
uint8_t v_tag_1859_; 
lean_dec_ref(v___x_1841_);
lean_dec(v___y_1820_);
lean_dec_ref(v___x_1817_);
lean_dec(v_value_1802_);
lean_dec(v_type_1801_);
v_tag_1859_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1859_};
return _res;
}
}
}
else
{
uint8_t v_tag_1862_; 
lean_dec_ref(v___x_1817_);
lean_dec(v_value_1802_);
lean_dec(v_type_1801_);
v_tag_1862_ = 1;
struct lean_results_1 _res = {v___y_1820_, v_tag_1862_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___boxed(lean_object* v_type_1863_, lean_object* v_value_1864_, lean_object* v___x_1865_, lean_object* v___x_1866_, lean_object* v___x_1867_, lean_object* v___y_1868_, lean_object* v_xs_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_){
_start:
{
uint8_t v___x_85367__boxed_1877_; uint8_t v___x_85368__boxed_1878_; uint8_t v___y_85370__boxed_1879_; lean_object* v_res_1880_; 
v___x_85367__boxed_1877_ = lean_unbox(v___x_1865_);
v___x_85368__boxed_1878_ = lean_unbox(v___x_1866_);
v___y_85370__boxed_1879_ = lean_unbox(v___y_1868_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__1(v_type_1863_, v_value_1864_, v___x_85367__boxed_1877_, v___x_85368__boxed_1878_, v___x_1867_, v___y_85370__boxed_1879_, v_xs_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_);
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
lean_dec(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___x_1867_);
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__2(lean_object* v_val_1881_, lean_object* v_a_1882_, lean_object* v_letOrReassign_1883_, lean_object* v_a_1884_, uint8_t v_zeta_1885_, uint8_t v___y_1886_, lean_object* v_x_1887_, uint8_t v_usedOnly_1888_, uint8_t v___x_1889_, lean_object* v_snd_1890_, lean_object* v_h_x27_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_){
_start:
{
lean_object* v___y_1900_; uint8_t v___y_1901_; 
lean_inc_ref(v_h_x27_1891_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_val_1881_, v_h_x27_1891_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1900_ = _res.v0;
v___y_1901_ = _res.v1;
}
if (v___y_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v___y_1903_; uint8_t v___y_1904_; 
lean_dec(v___y_1900_);
v___x_1902_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_1902_, 0, v_a_1882_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabWithReassignments(v_letOrReassign_1883_, v_a_1884_, v___x_1902_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1903_ = _res.v0;
v___y_1904_ = _res.v1;
}
if (v___y_1904_ == 0)
{
lean_object* v___y_1905_; uint8_t v___y_1906_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg(v___y_1903_, v___y_1896_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
if (v_zeta_1885_ == 0)
{
if (v___y_1886_ == 0)
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; uint8_t v___x_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
lean_dec_ref(v_snd_1890_);
v___x_1907_ = lean_unsigned_to_nat(2u);
v___x_1908_ = lean_mk_empty_array_with_capacity(v___x_1907_);
v___x_1909_ = lean_array_push(v___x_1908_, v_x_1887_);
v___x_1910_ = lean_array_push(v___x_1909_, v_h_x27_1891_);
v___x_1911_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_1910_, v___y_1905_, v_usedOnly_1888_, v___y_1886_, v___x_1911_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
lean_dec_ref(v___x_1910_);
struct lean_results_1 _res = {v___y_1912_, v___y_1913_};
return _res;
}
else
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; uint8_t v___x_1918_; lean_object* v___y_1919_; uint8_t v___y_1920_; 
v___x_1914_ = lean_unsigned_to_nat(2u);
v___x_1915_ = lean_mk_empty_array_with_capacity(v___x_1914_);
v___x_1916_ = lean_array_push(v___x_1915_, v_x_1887_);
v___x_1917_ = lean_array_push(v___x_1916_, v_h_x27_1891_);
v___x_1918_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1917_, v___y_1905_, v_zeta_1885_, v___x_1889_, v_zeta_1885_, v___x_1889_, v___x_1918_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1919_ = _res.v0;
v___y_1920_ = _res.v1;
}
lean_dec_ref(v___x_1917_);
if (v___y_1920_ == 0)
{
lean_object* v___y_1921_; uint8_t v___y_1922_; 
lean_inc_ref(v_snd_1890_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_snd_1890_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
if (v___y_1922_ == 0)
{
lean_object* v___x_1923_; uint8_t v_tag_1924_; 
v___x_1923_ = l_Lean_mkAppB(v___y_1919_, v_snd_1890_, v___y_1921_);
v_tag_1924_ = 0;
struct lean_results_1 _res = {v___x_1923_, v_tag_1924_};
return _res;
}
else
{
lean_dec(v___y_1919_);
lean_dec_ref(v_snd_1890_);
struct lean_results_1 _res = {v___y_1921_, v___y_1922_};
return _res;
}
}
else
{
lean_dec_ref(v_snd_1890_);
struct lean_results_1 _res = {v___y_1919_, v___y_1920_};
return _res;
}
}
}
else
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
v___x_1925_ = lean_unsigned_to_nat(2u);
v___x_1926_ = lean_mk_empty_array_with_capacity(v___x_1925_);
lean_inc_ref(v___x_1926_);
v___x_1927_ = lean_array_push(v___x_1926_, v_x_1887_);
v___x_1928_ = lean_array_push(v___x_1927_, v_h_x27_1891_);
{
struct lean_results_1 _res = l_Lean_Expr_abstractM(v___y_1905_, v___x_1928_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
lean_dec_ref(v___x_1928_);
if (v___y_1930_ == 0)
{
lean_object* v___y_1931_; uint8_t v___y_1932_; 
lean_inc_ref(v_snd_1890_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_snd_1890_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
v___y_1931_ = _res.v0;
v___y_1932_ = _res.v1;
}
if (v___y_1932_ == 0)
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; uint8_t v_tag_1936_; 
v___x_1933_ = lean_array_push(v___x_1926_, v_snd_1890_);
v___x_1934_ = lean_array_push(v___x_1933_, v___y_1931_);
v___x_1935_ = lean_expr_instantiate_rev(v___y_1929_, v___x_1934_);
lean_dec_ref(v___x_1934_);
lean_dec(v___y_1929_);
v_tag_1936_ = 0;
struct lean_results_1 _res = {v___x_1935_, v_tag_1936_};
return _res;
}
else
{
lean_dec(v___y_1929_);
lean_dec_ref(v___x_1926_);
lean_dec_ref(v_snd_1890_);
struct lean_results_1 _res = {v___y_1931_, v___y_1932_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1926_);
lean_dec_ref(v_snd_1890_);
struct lean_results_1 _res = {v___y_1929_, v___y_1930_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h_x27_1891_);
lean_dec_ref(v_snd_1890_);
lean_dec_ref(v_x_1887_);
struct lean_results_1 _res = {v___y_1905_, v___y_1906_};
return _res;
}
}
else
{
lean_dec_ref(v_h_x27_1891_);
lean_dec_ref(v_snd_1890_);
lean_dec_ref(v_x_1887_);
struct lean_results_1 _res = {v___y_1903_, v___y_1904_};
return _res;
}
}
else
{
uint8_t v_tag_1937_; 
lean_dec_ref(v_h_x27_1891_);
lean_dec_ref(v_snd_1890_);
lean_dec_ref(v_x_1887_);
lean_dec_ref(v_a_1884_);
lean_dec(v_letOrReassign_1883_);
lean_dec_ref(v_a_1882_);
v_tag_1937_ = 1;
struct lean_results_1 _res = {v___y_1900_, v_tag_1937_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__2___boxed(lean_object** _args){
lean_object* v_val_1938_ = _args[0];
lean_object* v_a_1939_ = _args[1];
lean_object* v_letOrReassign_1940_ = _args[2];
lean_object* v_a_1941_ = _args[3];
lean_object* v_zeta_1942_ = _args[4];
lean_object* v___y_1943_ = _args[5];
lean_object* v_x_1944_ = _args[6];
lean_object* v_usedOnly_1945_ = _args[7];
lean_object* v___x_1946_ = _args[8];
lean_object* v_snd_1947_ = _args[9];
lean_object* v_h_x27_1948_ = _args[10];
lean_object* v___y_1949_ = _args[11];
lean_object* v___y_1950_ = _args[12];
lean_object* v___y_1951_ = _args[13];
lean_object* v___y_1952_ = _args[14];
lean_object* v___y_1953_ = _args[15];
lean_object* v___y_1954_ = _args[16];
lean_object* v___y_1955_ = _args[17];
lean_object* v___y_1956_ = _args[18];
_start:
{
uint8_t v_zeta_boxed_1957_; uint8_t v___y_85529__boxed_1958_; uint8_t v_usedOnly_boxed_1959_; uint8_t v___x_85530__boxed_1960_; lean_object* v_res_1961_; 
v_zeta_boxed_1957_ = lean_unbox(v_zeta_1942_);
v___y_85529__boxed_1958_ = lean_unbox(v___y_1943_);
v_usedOnly_boxed_1959_ = lean_unbox(v_usedOnly_1945_);
v___x_85530__boxed_1960_ = lean_unbox(v___x_1946_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__2(v_val_1938_, v_a_1939_, v_letOrReassign_1940_, v_a_1941_, v_zeta_boxed_1957_, v___y_85529__boxed_1958_, v_x_1944_, v_usedOnly_boxed_1959_, v___x_85530__boxed_1960_, v_snd_1947_, v_h_x27_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v_res_1961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1961_, 0, _res.v0);
}
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
lean_dec(v___y_1951_);
lean_dec_ref(v___y_1950_);
lean_dec_ref(v___y_1949_);
return v_res_1961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__3(lean_object* v_id_1962_, lean_object* v_eq_x3f_1963_, lean_object* v_a_1964_, lean_object* v_letOrReassign_1965_, lean_object* v_a_1966_, uint8_t v_zeta_1967_, uint8_t v_usedOnly_1968_, lean_object* v_snd_1969_, uint8_t v___y_1970_, uint8_t v___x_1971_, lean_object* v_x_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v___y_1981_; uint8_t v___y_1982_; 
lean_inc_ref(v_x_1972_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_id_1962_, v_x_1972_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
lean_dec(v___y_1981_);
if (!lean_is_scalar(v_eq_x3f_1963_))
{
lean_object* v_val_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___f_2006_; lean_object* v___y_2007_; uint8_t v___y_2008_; 
v_val_2001_ = lean_ctor_get(v_eq_x3f_1963_, 0);
lean_inc_n(v_val_2001_, 2);
lean_dec_ref_known(v_eq_x3f_1963_, 1);
v___x_2002_ = lean_box(v_zeta_1967_);
v___x_2003_ = lean_box(v___y_1970_);
v___x_2004_ = lean_box(v_usedOnly_1968_);
v___x_2005_ = lean_box(v___x_1971_);
lean_inc_ref(v_snd_1969_);
lean_inc_ref_n(v_x_1972_, 2);
v___f_2006_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__2___boxed), 19, 10);
lean_closure_set(v___f_2006_, 0, v_val_2001_);
lean_closure_set(v___f_2006_, 1, v_a_1964_);
lean_closure_set(v___f_2006_, 2, v_letOrReassign_1965_);
lean_closure_set(v___f_2006_, 3, v_a_1966_);
lean_closure_set(v___f_2006_, 4, v___x_2002_);
lean_closure_set(v___f_2006_, 5, v___x_2003_);
lean_closure_set(v___f_2006_, 6, v_x_1972_);
lean_closure_set(v___f_2006_, 7, v___x_2004_);
lean_closure_set(v___f_2006_, 8, v___x_2005_);
lean_closure_set(v___f_2006_, 9, v_snd_1969_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_x_1972_, v_snd_1969_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
if (v___y_2008_ == 0)
{
lean_object* v___y_2009_; uint8_t v___y_2010_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_x_1972_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_2009_ = _res.v0;
v___y_2010_ = _res.v1;
}
if (v___y_2010_ == 0)
{
lean_object* v___x_2011_; uint8_t v___x_2012_; 
v___x_2011_ = l_Lean_TSyntax_getId(v_val_2001_);
lean_dec(v_val_2001_);
v___x_2012_ = 0;
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(v___x_2011_, v___y_2007_, v___y_2009_, v___f_2006_, v___x_1971_, v___x_2012_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
}
else
{
lean_dec(v___y_2007_);
lean_dec_ref(v___f_2006_);
lean_dec(v_val_2001_);
struct lean_results_1 _res = {v___y_2009_, v___y_2010_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2006_);
lean_dec(v_val_2001_);
lean_dec_ref(v_x_1972_);
struct lean_results_1 _res = {v___y_2007_, v___y_2008_};
return _res;
}
}
else
{
lean_object* v___x_1983_; lean_object* v___y_1984_; uint8_t v___y_1985_; 
v___x_1983_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_1983_, 0, v_a_1964_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabWithReassignments(v_letOrReassign_1965_, v_a_1966_, v___x_1983_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1984_ = _res.v0;
v___y_1985_ = _res.v1;
}
if (v___y_1985_ == 0)
{
lean_object* v___y_1986_; uint8_t v___y_1987_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__4___redArg(v___y_1984_, v___y_1977_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
if (v_zeta_1967_ == 0)
{
lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; uint8_t v___x_1991_; lean_object* v___y_1992_; uint8_t v___y_1993_; 
lean_dec_ref(v_snd_1969_);
v___x_1988_ = lean_unsigned_to_nat(1u);
v___x_1989_ = lean_mk_empty_array_with_capacity(v___x_1988_);
v___x_1990_ = lean_array_push(v___x_1989_, v_x_1972_);
v___x_1991_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_1990_, v___y_1986_, v_usedOnly_1968_, v_zeta_1967_, v___x_1991_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1992_ = _res.v0;
v___y_1993_ = _res.v1;
}
lean_dec_ref(v___x_1990_);
struct lean_results_1 _res = {v___y_1992_, v___y_1993_};
return _res;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___y_1997_; uint8_t v___y_1998_; 
v___x_1994_ = lean_unsigned_to_nat(1u);
v___x_1995_ = lean_mk_empty_array_with_capacity(v___x_1994_);
v___x_1996_ = lean_array_push(v___x_1995_, v_x_1972_);
{
struct lean_results_1 _res = l_Lean_Expr_abstractM(v___y_1986_, v___x_1996_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1997_ = _res.v0;
v___y_1998_ = _res.v1;
}
lean_dec_ref(v___x_1996_);
if (v___y_1998_ == 0)
{
lean_object* v___x_1999_; uint8_t v_tag_2000_; 
v___x_1999_ = lean_expr_instantiate1(v___y_1997_, v_snd_1969_);
lean_dec_ref(v_snd_1969_);
lean_dec(v___y_1997_);
v_tag_2000_ = 0;
struct lean_results_1 _res = {v___x_1999_, v_tag_2000_};
return _res;
}
else
{
lean_dec_ref(v_snd_1969_);
struct lean_results_1 _res = {v___y_1997_, v___y_1998_};
return _res;
}
}
}
else
{
lean_dec_ref(v_x_1972_);
lean_dec_ref(v_snd_1969_);
struct lean_results_1 _res = {v___y_1986_, v___y_1987_};
return _res;
}
}
else
{
lean_dec_ref(v_x_1972_);
lean_dec_ref(v_snd_1969_);
struct lean_results_1 _res = {v___y_1984_, v___y_1985_};
return _res;
}
}
}
else
{
uint8_t v_tag_2015_; 
lean_dec_ref(v_x_1972_);
lean_dec_ref(v_snd_1969_);
lean_dec_ref(v_a_1966_);
lean_dec(v_letOrReassign_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_eq_x3f_1963_);
v_tag_2015_ = 1;
struct lean_results_1 _res = {v___y_1981_, v_tag_2015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__3___boxed(lean_object** _args){
lean_object* v_id_2016_ = _args[0];
lean_object* v_eq_x3f_2017_ = _args[1];
lean_object* v_a_2018_ = _args[2];
lean_object* v_letOrReassign_2019_ = _args[3];
lean_object* v_a_2020_ = _args[4];
lean_object* v_zeta_2021_ = _args[5];
lean_object* v_usedOnly_2022_ = _args[6];
lean_object* v_snd_2023_ = _args[7];
lean_object* v___y_2024_ = _args[8];
lean_object* v___x_2025_ = _args[9];
lean_object* v_x_2026_ = _args[10];
lean_object* v___y_2027_ = _args[11];
lean_object* v___y_2028_ = _args[12];
lean_object* v___y_2029_ = _args[13];
lean_object* v___y_2030_ = _args[14];
lean_object* v___y_2031_ = _args[15];
lean_object* v___y_2032_ = _args[16];
lean_object* v___y_2033_ = _args[17];
lean_object* v___y_2034_ = _args[18];
_start:
{
uint8_t v_zeta_boxed_2035_; uint8_t v_usedOnly_boxed_2036_; uint8_t v___y_85665__boxed_2037_; uint8_t v___x_85666__boxed_2038_; lean_object* v_res_2039_; 
v_zeta_boxed_2035_ = lean_unbox(v_zeta_2021_);
v_usedOnly_boxed_2036_ = lean_unbox(v_usedOnly_2022_);
v___y_85665__boxed_2037_ = lean_unbox(v___y_2024_);
v___x_85666__boxed_2038_ = lean_unbox(v___x_2025_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__3(v_id_2016_, v_eq_x3f_2017_, v_a_2018_, v_letOrReassign_2019_, v_a_2020_, v_zeta_boxed_2035_, v_usedOnly_boxed_2036_, v_snd_2023_, v___y_85665__boxed_2037_, v___x_85666__boxed_2038_, v_x_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
v_res_2039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2039_, 0, _res.v0);
}
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec_ref(v___y_2030_);
lean_dec(v___y_2029_);
lean_dec_ref(v___y_2028_);
lean_dec_ref(v___y_2027_);
return v_res_2039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__4(uint8_t v___x_2040_, lean_object* v_____do__lift_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v___x_2050_; uint8_t v_tag_2051_; 
v___x_2050_ = l_Lean_SourceInfo_fromRef(v_____do__lift_2041_, v___x_2040_);
v_tag_2051_ = 0;
struct lean_results_1 _res = {v___x_2050_, v_tag_2051_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__4___boxed(lean_object* v___x_2052_, lean_object* v_____do__lift_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_){
_start:
{
uint8_t v___x_85772__boxed_2062_; lean_object* v_res_2063_; 
v___x_85772__boxed_2062_ = lean_unbox(v___x_2052_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__4(v___x_85772__boxed_2062_, v_____do__lift_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_, v___y_2060_);
v_res_2063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2063_, 0, _res.v0);
}
lean_dec(v___y_2060_);
lean_dec_ref(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec_ref(v___y_2057_);
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v_____do__lift_2053_);
return v_res_2063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__5(lean_object* v_term_2064_, lean_object* v___x_2065_, uint8_t v___x_2066_, lean_object* v___x_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_){
_start:
{
return l_Lean_Elab_Term_elabTermEnsuringType(v_term_2064_, v___x_2065_, v___x_2066_, v___x_2066_, v___x_2067_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__5___boxed(lean_object* v_term_2078_, lean_object* v___x_2079_, lean_object* v___x_2080_, lean_object* v___x_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
uint8_t v___x_85809__boxed_2090_; lean_object* v_res_2091_; 
v___x_85809__boxed_2090_ = lean_unbox(v___x_2080_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__5(v_term_2078_, v___x_2079_, v___x_85809__boxed_2090_, v___x_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
v_res_2091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2091_, 0, _res.v0);
}
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
lean_dec_ref(v___y_2082_);
return v_res_2091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___lam__0(lean_object* v_x_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v___x_2101_; 
lean_inc_ref(v___y_2093_);
v___x_2101_ = lean_apply_8(v_x_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2101_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2101_);
lean_dec_ref(v___x_2101_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___lam__0___boxed(lean_object* v_x_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v_res_2111_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___lam__0(v_x_2102_, v___y_2103_, v___y_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
v_res_2111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2111_, 0, _res.v0);
}
lean_dec_ref(v___y_2103_);
return v_res_2111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___redArg(lean_object* v_beforeStx_2112_, lean_object* v_afterStx_2113_, lean_object* v_x_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_){
_start:
{
lean_object* v_declName_x3f_2122_; lean_object* v_macroStack_2123_; uint8_t v_mayPostpone_2124_; uint8_t v_errToSorry_2125_; lean_object* v_autoBoundImplicitContext_2126_; lean_object* v_autoBoundImplicitForbidden_2127_; lean_object* v_sectionVars_2128_; lean_object* v_sectionFVars_2129_; uint8_t v_implicitLambda_2130_; uint8_t v_heedElabAsElim_2131_; uint8_t v_isNoncomputableSection_2132_; uint8_t v_isMetaSection_2133_; uint8_t v_ignoreTCFailures_2134_; uint8_t v_inPattern_2135_; lean_object* v_tacSnap_x3f_2136_; uint8_t v_saveRecAppSyntax_2137_; uint8_t v_holesAsSyntheticOpaque_2138_; lean_object* v_fixedTermElabs_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v_declName_x3f_2122_ = lean_ctor_get(v___y_2115_, 0);
v_macroStack_2123_ = lean_ctor_get(v___y_2115_, 1);
v_mayPostpone_2124_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8);
v_errToSorry_2125_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 1);
v_autoBoundImplicitContext_2126_ = lean_ctor_get(v___y_2115_, 2);
v_autoBoundImplicitForbidden_2127_ = lean_ctor_get(v___y_2115_, 3);
v_sectionVars_2128_ = lean_ctor_get(v___y_2115_, 4);
v_sectionFVars_2129_ = lean_ctor_get(v___y_2115_, 5);
v_implicitLambda_2130_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 2);
v_heedElabAsElim_2131_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 3);
v_isNoncomputableSection_2132_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 4);
v_isMetaSection_2133_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 5);
v_ignoreTCFailures_2134_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 6);
v_inPattern_2135_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 7);
v_tacSnap_x3f_2136_ = lean_ctor_get(v___y_2115_, 6);
v_saveRecAppSyntax_2137_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 8);
v_holesAsSyntheticOpaque_2138_ = lean_ctor_get_uint8(v___y_2115_, sizeof(void*)*8 + 9);
v_fixedTermElabs_2139_ = lean_ctor_get(v___y_2115_, 7);
v___x_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2140_, 0, v_beforeStx_2112_);
lean_ctor_set(v___x_2140_, 1, v_afterStx_2113_);
lean_inc(v_macroStack_2123_);
v___x_2141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2140_);
lean_ctor_set(v___x_2141_, 1, v_macroStack_2123_);
lean_inc_ref(v_fixedTermElabs_2139_);
lean_inc(v_tacSnap_x3f_2136_);
lean_inc(v_sectionFVars_2129_);
lean_inc(v_sectionVars_2128_);
lean_inc_ref(v_autoBoundImplicitForbidden_2127_);
lean_inc(v_autoBoundImplicitContext_2126_);
lean_inc(v_declName_x3f_2122_);
v___x_2142_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_2142_, 0, v_declName_x3f_2122_);
lean_ctor_set(v___x_2142_, 1, v___x_2141_);
lean_ctor_set(v___x_2142_, 2, v_autoBoundImplicitContext_2126_);
lean_ctor_set(v___x_2142_, 3, v_autoBoundImplicitForbidden_2127_);
lean_ctor_set(v___x_2142_, 4, v_sectionVars_2128_);
lean_ctor_set(v___x_2142_, 5, v_sectionFVars_2129_);
lean_ctor_set(v___x_2142_, 6, v_tacSnap_x3f_2136_);
lean_ctor_set(v___x_2142_, 7, v_fixedTermElabs_2139_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8, v_mayPostpone_2124_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 1, v_errToSorry_2125_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 2, v_implicitLambda_2130_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 3, v_heedElabAsElim_2131_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 4, v_isNoncomputableSection_2132_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 5, v_isMetaSection_2133_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 6, v_ignoreTCFailures_2134_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 7, v_inPattern_2135_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 8, v_saveRecAppSyntax_2137_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 9, v_holesAsSyntheticOpaque_2138_);
lean_inc(v___y_2120_);
lean_inc_ref(v___y_2119_);
lean_inc(v___y_2118_);
lean_inc_ref(v___y_2117_);
lean_inc(v___y_2116_);
v___x_2143_ = lean_apply_7(v_x_2114_, v___x_2142_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2143_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2143_);
lean_dec_ref(v___x_2143_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___redArg___boxed(lean_object* v_beforeStx_2144_, lean_object* v_afterStx_2145_, lean_object* v_x_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
lean_object* v_res_2154_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___redArg(v_beforeStx_2144_, v_afterStx_2145_, v_x_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_);
v_res_2154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2154_, 0, _res.v0);
}
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec(v___y_2150_);
lean_dec_ref(v___y_2149_);
lean_dec(v___y_2148_);
lean_dec_ref(v___y_2147_);
return v_res_2154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10(lean_object* v_00_u03b1_2155_, lean_object* v_beforeStx_2156_, lean_object* v_afterStx_2157_, lean_object* v_x_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
return l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___redArg(v_beforeStx_2156_, v_afterStx_2157_, v_x_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___boxed(lean_object* v_00_u03b1_2168_, lean_object* v_beforeStx_2169_, lean_object* v_afterStx_2170_, lean_object* v_x_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v_res_2179_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10(v_00_u03b1_2168_, v_beforeStx_2169_, v_afterStx_2170_, v_x_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v_res_2179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2179_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
return v_res_2179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___lam__0(lean_object* v_stx_2180_, lean_object* v_output_2181_, lean_object* v_trees_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v_lctx_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; uint8_t v_tag_2194_; 
v_lctx_2190_ = lean_ctor_get(v___y_2185_, 2);
lean_inc_ref(v_lctx_2190_);
v___x_2191_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2191_, 0, v_lctx_2190_);
lean_ctor_set(v___x_2191_, 1, v_stx_2180_);
lean_ctor_set(v___x_2191_, 2, v_output_2181_);
v___x_2192_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2192_, 0, v___x_2191_);
v___x_2193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2192_);
lean_ctor_set(v___x_2193_, 1, v_trees_2182_);
v_tag_2194_ = 0;
struct lean_results_1 _res = {v___x_2193_, v_tag_2194_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___lam__0___boxed(lean_object* v_stx_2195_, lean_object* v_output_2196_, lean_object* v_trees_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
lean_object* v_res_2205_; 
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___lam__0(v_stx_2195_, v_output_2196_, v_trees_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
v_res_2205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2205_, 0, _res.v0);
}
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
return v_res_2205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0(lean_object* v___y_2206_, lean_object* v_mkInfoTree_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v_a_2213_, lean_object* v_a_x3f_2214_){
_start:
{
lean_object* v___x_2216_; lean_object* v_infoState_2217_; lean_object* v_trees_2218_; lean_object* v___x_2219_; 
v___x_2216_ = lean_st_ref_get(v___y_2206_);
v_infoState_2217_ = lean_ctor_get(v___x_2216_, 8);
lean_inc_ref(v_infoState_2217_);
lean_dec(v___x_2216_);
v_trees_2218_ = lean_ctor_get(v_infoState_2217_, 2);
lean_inc_ref(v_trees_2218_);
lean_dec_ref(v_infoState_2217_);
lean_inc(v___y_2206_);
lean_inc_ref(v___y_2212_);
lean_inc(v___y_2211_);
lean_inc_ref(v___y_2210_);
lean_inc(v___y_2209_);
lean_inc_ref(v___y_2208_);
v___x_2219_ = lean_apply_8(v_mkInfoTree_2207_, v_trees_2218_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2206_, lean_box(0));
if (lean_ptr_tag(v___x_2219_) == 0)
{
lean_object* v_a_2220_; lean_object* v___x_2221_; lean_object* v_infoState_2222_; lean_object* v_env_2223_; lean_object* v_nextMacroScope_2224_; lean_object* v_ngen_2225_; lean_object* v_auxDeclNGen_2226_; lean_object* v_traceState_2227_; lean_object* v_cache_2228_; lean_object* v_recordedDeps_2229_; lean_object* v_messages_2230_; lean_object* v_snapshotTasks_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2253_; 
v_a_2220_ = lean_ctor_get(v___x_2219_, 0);
lean_inc(v_a_2220_);
lean_dec_ref_known(v___x_2219_, 1);
v___x_2221_ = lean_st_ref_take(v___y_2206_);
v_infoState_2222_ = lean_ctor_get(v___x_2221_, 8);
v_env_2223_ = lean_ctor_get(v___x_2221_, 0);
v_nextMacroScope_2224_ = lean_ctor_get(v___x_2221_, 1);
v_ngen_2225_ = lean_ctor_get(v___x_2221_, 2);
v_auxDeclNGen_2226_ = lean_ctor_get(v___x_2221_, 3);
v_traceState_2227_ = lean_ctor_get(v___x_2221_, 4);
v_cache_2228_ = lean_ctor_get(v___x_2221_, 5);
v_recordedDeps_2229_ = lean_ctor_get(v___x_2221_, 6);
v_messages_2230_ = lean_ctor_get(v___x_2221_, 7);
v_snapshotTasks_2231_ = lean_ctor_get(v___x_2221_, 9);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2221_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2233_ = v___x_2221_;
v_isShared_2234_ = v_isSharedCheck_2253_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_snapshotTasks_2231_);
lean_inc(v_infoState_2222_);
lean_inc(v_messages_2230_);
lean_inc(v_recordedDeps_2229_);
lean_inc(v_cache_2228_);
lean_inc(v_traceState_2227_);
lean_inc(v_auxDeclNGen_2226_);
lean_inc(v_ngen_2225_);
lean_inc(v_nextMacroScope_2224_);
lean_inc(v_env_2223_);
lean_dec(v___x_2221_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2253_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
uint8_t v_enabled_2235_; lean_object* v_assignment_2236_; lean_object* v_lazyAssignment_2237_; lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2251_; 
v_enabled_2235_ = lean_ctor_get_uint8(v_infoState_2222_, sizeof(void*)*3);
v_assignment_2236_ = lean_ctor_get(v_infoState_2222_, 0);
v_lazyAssignment_2237_ = lean_ctor_get(v_infoState_2222_, 1);
v_isSharedCheck_2251_ = !lean_is_exclusive(v_infoState_2222_);
if (v_isSharedCheck_2251_ == 0)
{
lean_object* v_unused_2252_; 
v_unused_2252_ = lean_ctor_get(v_infoState_2222_, 2);
lean_dec(v_unused_2252_);
v___x_2239_ = v_infoState_2222_;
v_isShared_2240_ = v_isSharedCheck_2251_;
goto v_resetjp_2238_;
}
else
{
lean_inc(v_lazyAssignment_2237_);
lean_inc(v_assignment_2236_);
lean_dec(v_infoState_2222_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2251_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2244_; 
v___x_2241_ = lean_box(0);
v___x_2242_ = l_Lean_PersistentArray_push___redArg(v_a_2213_, v_a_2220_);
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 2, v___x_2242_);
v___x_2244_ = v___x_2239_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_assignment_2236_);
lean_ctor_set(v_reuseFailAlloc_2250_, 1, v_lazyAssignment_2237_);
lean_ctor_set(v_reuseFailAlloc_2250_, 2, v___x_2242_);
lean_ctor_set_uint8(v_reuseFailAlloc_2250_, sizeof(void*)*3, v_enabled_2235_);
v___x_2244_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
lean_object* v___x_2246_; 
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 8, v___x_2244_);
v___x_2246_ = v___x_2233_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v_env_2223_);
lean_ctor_set(v_reuseFailAlloc_2249_, 1, v_nextMacroScope_2224_);
lean_ctor_set(v_reuseFailAlloc_2249_, 2, v_ngen_2225_);
lean_ctor_set(v_reuseFailAlloc_2249_, 3, v_auxDeclNGen_2226_);
lean_ctor_set(v_reuseFailAlloc_2249_, 4, v_traceState_2227_);
lean_ctor_set(v_reuseFailAlloc_2249_, 5, v_cache_2228_);
lean_ctor_set(v_reuseFailAlloc_2249_, 6, v_recordedDeps_2229_);
lean_ctor_set(v_reuseFailAlloc_2249_, 7, v_messages_2230_);
lean_ctor_set(v_reuseFailAlloc_2249_, 8, v___x_2244_);
lean_ctor_set(v_reuseFailAlloc_2249_, 9, v_snapshotTasks_2231_);
v___x_2246_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
lean_object* v___x_2247_; uint8_t v_tag_2248_; 
v___x_2247_ = lean_st_ref_put(v___y_2206_, v___x_2246_);
v_tag_2248_ = 0;
struct lean_results_1 _res = {v___x_2241_, v_tag_2248_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2254_; uint8_t v_tag_2255_; 
lean_dec_ref(v_a_2213_);
v_a_2254_ = lean_ctor_get(v___x_2219_, 0);
lean_inc(v_a_2254_);
lean_dec_ref_known(v___x_2219_, 1);
v_tag_2255_ = 1;
struct lean_results_1 _res = {v_a_2254_, v_tag_2255_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0___boxed(lean_object* v___y_2256_, lean_object* v_mkInfoTree_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v_a_2263_, lean_object* v_a_x3f_2264_, lean_object* v___y_2265_){
_start:
{
lean_object* v_res_2266_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0(v___y_2256_, v_mkInfoTree_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v_a_2263_, v_a_x3f_2264_);
v_res_2266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2266_, 0, _res.v0);
}
lean_dec(v_a_x3f_2264_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec(v___y_2256_);
return v_res_2266_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__0(void){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2267_ = lean_unsigned_to_nat(32u);
v___x_2268_ = lean_mk_empty_array_with_capacity(v___x_2267_);
v___x_2269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2268_);
return v___x_2269_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__1(void){
_start:
{
size_t v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2270_ = ((size_t)5ULL);
v___x_2271_ = lean_unsigned_to_nat(0u);
v___x_2272_ = lean_unsigned_to_nat(32u);
v___x_2273_ = lean_mk_empty_array_with_capacity(v___x_2272_);
v___x_2274_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__0, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__0);
v___x_2275_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2275_, 0, v___x_2274_);
lean_ctor_set(v___x_2275_, 1, v___x_2273_);
lean_ctor_set(v___x_2275_, 2, v___x_2271_);
lean_ctor_set(v___x_2275_, 3, v___x_2271_);
lean_ctor_set_usize(v___x_2275_, 4, v___x_2270_);
return v___x_2275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg(lean_object* v___y_2276_){
_start:
{
lean_object* v___x_2278_; lean_object* v_infoState_2279_; lean_object* v_trees_2280_; lean_object* v___x_2281_; lean_object* v_infoState_2282_; lean_object* v_env_2283_; lean_object* v_nextMacroScope_2284_; lean_object* v_ngen_2285_; lean_object* v_auxDeclNGen_2286_; lean_object* v_traceState_2287_; lean_object* v_cache_2288_; lean_object* v_recordedDeps_2289_; lean_object* v_messages_2290_; lean_object* v_snapshotTasks_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2312_; 
v___x_2278_ = lean_st_ref_get(v___y_2276_);
v_infoState_2279_ = lean_ctor_get(v___x_2278_, 8);
lean_inc_ref(v_infoState_2279_);
lean_dec(v___x_2278_);
v_trees_2280_ = lean_ctor_get(v_infoState_2279_, 2);
lean_inc_ref(v_trees_2280_);
lean_dec_ref(v_infoState_2279_);
v___x_2281_ = lean_st_ref_take(v___y_2276_);
v_infoState_2282_ = lean_ctor_get(v___x_2281_, 8);
v_env_2283_ = lean_ctor_get(v___x_2281_, 0);
v_nextMacroScope_2284_ = lean_ctor_get(v___x_2281_, 1);
v_ngen_2285_ = lean_ctor_get(v___x_2281_, 2);
v_auxDeclNGen_2286_ = lean_ctor_get(v___x_2281_, 3);
v_traceState_2287_ = lean_ctor_get(v___x_2281_, 4);
v_cache_2288_ = lean_ctor_get(v___x_2281_, 5);
v_recordedDeps_2289_ = lean_ctor_get(v___x_2281_, 6);
v_messages_2290_ = lean_ctor_get(v___x_2281_, 7);
v_snapshotTasks_2291_ = lean_ctor_get(v___x_2281_, 9);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2281_);
if (v_isSharedCheck_2312_ == 0)
{
v___x_2293_ = v___x_2281_;
v_isShared_2294_ = v_isSharedCheck_2312_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_snapshotTasks_2291_);
lean_inc(v_infoState_2282_);
lean_inc(v_messages_2290_);
lean_inc(v_recordedDeps_2289_);
lean_inc(v_cache_2288_);
lean_inc(v_traceState_2287_);
lean_inc(v_auxDeclNGen_2286_);
lean_inc(v_ngen_2285_);
lean_inc(v_nextMacroScope_2284_);
lean_inc(v_env_2283_);
lean_dec(v___x_2281_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2312_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
uint8_t v_enabled_2295_; lean_object* v_assignment_2296_; lean_object* v_lazyAssignment_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2310_; 
v_enabled_2295_ = lean_ctor_get_uint8(v_infoState_2282_, sizeof(void*)*3);
v_assignment_2296_ = lean_ctor_get(v_infoState_2282_, 0);
v_lazyAssignment_2297_ = lean_ctor_get(v_infoState_2282_, 1);
v_isSharedCheck_2310_ = !lean_is_exclusive(v_infoState_2282_);
if (v_isSharedCheck_2310_ == 0)
{
lean_object* v_unused_2311_; 
v_unused_2311_ = lean_ctor_get(v_infoState_2282_, 2);
lean_dec(v_unused_2311_);
v___x_2299_ = v_infoState_2282_;
v_isShared_2300_ = v_isSharedCheck_2310_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_lazyAssignment_2297_);
lean_inc(v_assignment_2296_);
lean_dec(v_infoState_2282_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2310_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v___x_2301_; lean_object* v___x_2303_; 
v___x_2301_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__1, &l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___closed__1);
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 2, v___x_2301_);
v___x_2303_ = v___x_2299_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_assignment_2296_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_lazyAssignment_2297_);
lean_ctor_set(v_reuseFailAlloc_2309_, 2, v___x_2301_);
lean_ctor_set_uint8(v_reuseFailAlloc_2309_, sizeof(void*)*3, v_enabled_2295_);
v___x_2303_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
lean_object* v___x_2305_; 
if (v_isShared_2294_ == 0)
{
lean_ctor_set(v___x_2293_, 8, v___x_2303_);
v___x_2305_ = v___x_2293_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v_env_2283_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v_nextMacroScope_2284_);
lean_ctor_set(v_reuseFailAlloc_2308_, 2, v_ngen_2285_);
lean_ctor_set(v_reuseFailAlloc_2308_, 3, v_auxDeclNGen_2286_);
lean_ctor_set(v_reuseFailAlloc_2308_, 4, v_traceState_2287_);
lean_ctor_set(v_reuseFailAlloc_2308_, 5, v_cache_2288_);
lean_ctor_set(v_reuseFailAlloc_2308_, 6, v_recordedDeps_2289_);
lean_ctor_set(v_reuseFailAlloc_2308_, 7, v_messages_2290_);
lean_ctor_set(v_reuseFailAlloc_2308_, 8, v___x_2303_);
lean_ctor_set(v_reuseFailAlloc_2308_, 9, v_snapshotTasks_2291_);
v___x_2305_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
lean_object* v___x_2306_; uint8_t v_tag_2307_; 
v___x_2306_ = lean_st_ref_put(v___y_2276_, v___x_2305_);
v_tag_2307_ = 0;
struct lean_results_1 _res = {v_trees_2280_, v_tag_2307_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg___boxed(lean_object* v___y_2313_, lean_object* v___y_2314_){
_start:
{
lean_object* v_res_2315_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg(v___y_2313_);
v_res_2315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2315_, 0, _res.v0);
}
lean_dec(v___y_2313_);
return v_res_2315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg(lean_object* v_x_2316_, lean_object* v_mkInfoTree_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_){
_start:
{
lean_object* v___x_2325_; lean_object* v_infoState_2326_; uint8_t v_enabled_2327_; 
v___x_2325_ = lean_st_ref_get(v___y_2323_);
v_infoState_2326_ = lean_ctor_get(v___x_2325_, 8);
lean_inc_ref(v_infoState_2326_);
lean_dec(v___x_2325_);
v_enabled_2327_ = lean_ctor_get_uint8(v_infoState_2326_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2326_);
if (v_enabled_2327_ == 0)
{
lean_object* v___x_2328_; 
lean_dec_ref(v_mkInfoTree_2317_);
lean_inc(v___y_2323_);
lean_inc_ref(v___y_2322_);
lean_inc(v___y_2321_);
lean_inc_ref(v___y_2320_);
lean_inc(v___y_2319_);
lean_inc_ref(v___y_2318_);
v___x_2328_ = lean_apply_7(v_x_2316_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2328_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2328_);
lean_dec_ref(v___x_2328_);
return _res;
}
else
{
lean_object* v___y_2329_; uint8_t v___y_2330_; lean_object* v_r_2331_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg(v___y_2323_);
v___y_2329_ = _res.v0;
v___y_2330_ = _res.v1;
}
lean_inc(v___y_2323_);
lean_inc_ref(v___y_2322_);
lean_inc(v___y_2321_);
lean_inc_ref(v___y_2320_);
lean_inc(v___y_2319_);
lean_inc_ref(v___y_2318_);
v_r_2331_ = lean_apply_7(v_x_2316_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, lean_box(0));
if (lean_ptr_tag(v_r_2331_) == 0)
{
lean_object* v_a_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2343_; 
v_a_2332_ = lean_ctor_get(v_r_2331_, 0);
v_isSharedCheck_2343_ = !lean_is_exclusive(v_r_2331_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2334_ = v_r_2331_;
v_isShared_2335_ = v_isSharedCheck_2343_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_a_2332_);
lean_dec(v_r_2331_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2343_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
lean_inc(v_a_2332_);
if (v_isShared_2335_ == 0)
{
lean_ctor_set_tag(v___x_2334_, 1);
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v_a_2332_);
v___x_2337_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___y_2338_; uint8_t v___y_2339_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0(v___y_2323_, v_mkInfoTree_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2329_, v___x_2337_);
v___y_2338_ = _res.v0;
v___y_2339_ = _res.v1;
}
lean_dec_ref(v___x_2337_);
if (v___y_2339_ == 0)
{
uint8_t v_tag_2340_; 
lean_dec(v___y_2338_);
v_tag_2340_ = 0;
struct lean_results_1 _res = {v_a_2332_, v_tag_2340_};
return _res;
}
else
{
uint8_t v_tag_2341_; 
lean_dec(v_a_2332_);
v_tag_2341_ = 1;
struct lean_results_1 _res = {v___y_2338_, v_tag_2341_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2344_; lean_object* v___x_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; 
v_a_2344_ = lean_ctor_get(v_r_2331_, 0);
lean_inc(v_a_2344_);
lean_dec_ref_known(v_r_2331_, 1);
v___x_2345_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___lam__0(v___y_2323_, v_mkInfoTree_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2329_, v___x_2345_);
v___y_2346_ = _res.v0;
v___y_2347_ = _res.v1;
}
if (v___y_2347_ == 0)
{
uint8_t v_tag_2348_; 
lean_dec(v___y_2346_);
v_tag_2348_ = 1;
struct lean_results_1 _res = {v_a_2344_, v_tag_2348_};
return _res;
}
else
{
uint8_t v_tag_2349_; 
lean_dec(v_a_2344_);
v_tag_2349_ = 1;
struct lean_results_1 _res = {v___y_2346_, v_tag_2349_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg___boxed(lean_object* v_x_2350_, lean_object* v_mkInfoTree_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_){
_start:
{
lean_object* v_res_2359_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg(v_x_2350_, v_mkInfoTree_2351_, v___y_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v_res_2359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2359_, 0, _res.v0);
}
lean_dec(v___y_2357_);
lean_dec_ref(v___y_2356_);
lean_dec(v___y_2355_);
lean_dec_ref(v___y_2354_);
lean_dec(v___y_2353_);
lean_dec_ref(v___y_2352_);
return v_res_2359_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg(lean_object* v_stx_2360_, lean_object* v_output_2361_, lean_object* v_x_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_){
_start:
{
lean_object* v___f_2370_; 
v___f_2370_ = lean_alloc_closure((void*)(l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_2370_, 0, v_stx_2360_);
lean_closure_set(v___f_2370_, 1, v_output_2361_);
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg(v_x_2362_, v___f_2370_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg___boxed(lean_object* v_stx_2373_, lean_object* v_output_2374_, lean_object* v_x_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_){
_start:
{
lean_object* v_res_2383_; 
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg(v_stx_2373_, v_output_2374_, v_x_2375_, v___y_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_);
v_res_2383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2383_, 0, _res.v0);
}
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec(v___y_2379_);
lean_dec_ref(v___y_2378_);
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
return v_res_2383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg(lean_object* v_beforeStx_2384_, lean_object* v_afterStx_2385_, lean_object* v_x_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v___f_2395_; lean_object* v___x_2396_; lean_object* v___y_2397_; uint8_t v___y_2398_; 
lean_inc_ref(v___y_2387_);
v___f_2395_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_2395_, 0, v_x_2386_);
lean_closure_set(v___f_2395_, 1, v___y_2387_);
lean_inc(v_afterStx_2385_);
lean_inc(v_beforeStx_2384_);
v___x_2396_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_withPushMacroExpansionStack___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__10___boxed), 11, 4);
lean_closure_set(v___x_2396_, 0, lean_box(0));
lean_closure_set(v___x_2396_, 1, v_beforeStx_2384_);
lean_closure_set(v___x_2396_, 2, v_afterStx_2385_);
lean_closure_set(v___x_2396_, 3, v___f_2395_);
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg(v_beforeStx_2384_, v_afterStx_2385_, v___x_2396_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2397_ = _res.v0;
v___y_2398_ = _res.v1;
}
if (v___y_2398_ == 0)
{
struct lean_results_1 _res = {v___y_2397_, v___y_2398_};
return _res;
}
else
{
uint8_t v_tag_2399_; 
v_tag_2399_ = 1;
struct lean_results_1 _res = {v___y_2397_, v_tag_2399_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg___boxed(lean_object* v_beforeStx_2400_, lean_object* v_afterStx_2401_, lean_object* v_x_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_res_2411_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg(v_beforeStx_2400_, v_afterStx_2401_, v_x_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
v_res_2411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2411_, 0, _res.v0);
}
lean_dec(v___y_2409_);
lean_dec_ref(v___y_2408_);
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2406_);
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec_ref(v___y_2403_);
return v_res_2411_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__2(void){
_start:
{
lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2414_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__1));
v___x_2415_ = l_String_toRawSubstring_x27(v___x_2414_);
return v___x_2415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign___lam__6(lean_object* v_rhs_2437_, uint8_t v___x_2438_, lean_object* v_config_2439_, lean_object* v_a_2440_, uint8_t v___x_2441_, lean_object* v___x_2442_, lean_object* v___x_2443_, lean_object* v___x_2444_, lean_object* v___f_2445_, lean_object* v___x_2446_, lean_object* v_body_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_){
_start:
{
lean_object* v_term_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v_ref_2464_; lean_object* v___y_2465_; lean_object* v_toCold_2472_; lean_object* v_ref_2473_; lean_object* v_quotContext_2474_; lean_object* v_currMacroScope_2475_; lean_object* v_ref_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v_eq_x3f_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v_toCold_2472_ = lean_ctor_get(v___y_2453_, 0);
v_ref_2473_ = lean_ctor_get(v___y_2453_, 2);
v_quotContext_2474_ = lean_ctor_get(v_toCold_2472_, 8);
v_currMacroScope_2475_ = lean_ctor_get(v_toCold_2472_, 9);
v_ref_2476_ = l_Lean_replaceRef(v_rhs_2437_, v_ref_2473_);
v___x_2477_ = l_Lean_SourceInfo_fromRef(v_ref_2476_, v___x_2438_);
lean_dec(v_ref_2476_);
v___x_2478_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__0));
lean_inc_n(v___x_2477_, 2);
v___x_2479_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2477_);
lean_ctor_set(v___x_2479_, 1, v___x_2478_);
v___x_2480_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__2, &l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__2_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__2);
v_eq_x3f_2481_ = lean_ctor_get(v_config_2439_, 0);
lean_inc(v_eq_x3f_2481_);
lean_dec_ref(v_config_2439_);
v___x_2482_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__3));
lean_inc(v_currMacroScope_2475_);
lean_inc(v_quotContext_2474_);
v___x_2483_ = l_Lean_addMacroScope(v_quotContext_2474_, v___x_2482_, v_currMacroScope_2475_);
v___x_2484_ = lean_box(0);
lean_inc(v___x_2483_);
v___x_2485_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2477_);
lean_ctor_set(v___x_2485_, 1, v___x_2480_);
lean_ctor_set(v___x_2485_, 2, v___x_2483_);
lean_ctor_set(v___x_2485_, 3, v___x_2484_);
v___x_2486_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__4));
lean_inc_ref(v___x_2444_);
lean_inc_ref(v___x_2443_);
lean_inc_ref(v___x_2442_);
v___x_2487_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2486_);
v___x_2488_ = l_Lean_Syntax_node2(v___x_2477_, v___x_2487_, v___x_2479_, v___x_2485_);
if (lean_obj_tag(v_eq_x3f_2481_) == 1)
{
lean_object* v_val_2489_; lean_object* v___x_2490_; 
v_val_2489_ = lean_ctor_get(v_eq_x3f_2481_, 0);
lean_inc(v_val_2489_);
lean_dec_ref_known(v_eq_x3f_2481_, 1);
lean_inc(v___y_2454_);
lean_inc_ref(v___y_2453_);
lean_inc(v___y_2452_);
lean_inc_ref(v___y_2451_);
lean_inc(v___y_2450_);
lean_inc_ref(v___y_2449_);
lean_inc_ref(v___y_2448_);
lean_inc(v_ref_2473_);
v___x_2490_ = lean_apply_9(v___f_2445_, v_ref_2473_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, lean_box(0));
if (lean_ptr_tag(v___x_2490_) == 0)
{
lean_object* v_a_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v_a_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc_n(v_a_2491_, 23);
lean_dec_ref_known(v___x_2490_, 1);
v___x_2492_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__5));
lean_inc_ref_n(v___x_2444_, 5);
lean_inc_ref_n(v___x_2443_, 5);
lean_inc_ref_n(v___x_2442_, 5);
v___x_2493_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2492_);
v___x_2494_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__6));
v___x_2495_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2495_, 0, v_a_2491_);
lean_ctor_set(v___x_2495_, 1, v___x_2494_);
v___x_2496_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2496_, 0, v_a_2491_);
lean_ctor_set(v___x_2496_, 1, v___x_2478_);
v___x_2497_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2497_, 0, v_a_2491_);
lean_ctor_set(v___x_2497_, 1, v___x_2480_);
lean_ctor_set(v___x_2497_, 2, v___x_2483_);
lean_ctor_set(v___x_2497_, 3, v___x_2484_);
v___x_2498_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_2499_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2499_, 0, v_a_2491_);
lean_ctor_set(v___x_2499_, 1, v___x_2498_);
v___x_2500_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7));
v___x_2501_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2501_, 0, v_a_2491_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__8));
v___x_2503_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2502_);
v___x_2504_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__9));
v___x_2505_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2505_, 0, v_a_2491_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
v___x_2506_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10));
v___x_2507_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2506_);
v___x_2508_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2508_, 0, v_a_2491_);
lean_ctor_set(v___x_2508_, 1, v___x_2506_);
v___x_2509_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_2510_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_2511_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2511_, 0, v_a_2491_);
lean_ctor_set(v___x_2511_, 1, v___x_2509_);
lean_ctor_set(v___x_2511_, 2, v___x_2510_);
v___x_2512_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__11));
v___x_2513_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2512_);
v___x_2514_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_2515_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2515_, 0, v_a_2491_);
lean_ctor_set(v___x_2515_, 1, v___x_2514_);
v___x_2516_ = l_Lean_Syntax_node2(v_a_2491_, v___x_2509_, v_val_2489_, v___x_2515_);
v___x_2517_ = l_Lean_Syntax_node2(v_a_2491_, v___x_2513_, v___x_2516_, v___x_2488_);
v___x_2518_ = l_Lean_Syntax_node1(v_a_2491_, v___x_2509_, v___x_2517_);
v___x_2519_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12));
v___x_2520_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2520_, 0, v_a_2491_);
lean_ctor_set(v___x_2520_, 1, v___x_2519_);
v___x_2521_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__13));
v___x_2522_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2521_);
v___x_2523_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__14));
v___x_2524_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2523_);
v___x_2525_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15));
v___x_2526_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2526_, 0, v_a_2491_);
lean_ctor_set(v___x_2526_, 1, v___x_2525_);
v___x_2527_ = l_Lean_Syntax_node1(v_a_2491_, v___x_2509_, v___x_2446_);
v___x_2528_ = l_Lean_Syntax_node1(v_a_2491_, v___x_2509_, v___x_2527_);
v___x_2529_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16));
v___x_2530_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2530_, 0, v_a_2491_);
lean_ctor_set(v___x_2530_, 1, v___x_2529_);
v___x_2531_ = l_Lean_Syntax_node4(v_a_2491_, v___x_2524_, v___x_2526_, v___x_2528_, v___x_2530_, v_body_2447_);
v___x_2532_ = l_Lean_Syntax_node1(v_a_2491_, v___x_2509_, v___x_2531_);
v___x_2533_ = l_Lean_Syntax_node1(v_a_2491_, v___x_2522_, v___x_2532_);
lean_inc_ref(v___x_2511_);
v___x_2534_ = l_Lean_Syntax_node6(v_a_2491_, v___x_2507_, v___x_2508_, v___x_2511_, v___x_2511_, v___x_2518_, v___x_2520_, v___x_2533_);
lean_inc_ref(v___x_2501_);
lean_inc_ref(v___x_2497_);
lean_inc_ref(v___x_2496_);
v___x_2535_ = l_Lean_Syntax_node5(v_a_2491_, v___x_2503_, v___x_2505_, v___x_2496_, v___x_2497_, v___x_2501_, v___x_2534_);
v___x_2536_ = l_Lean_Syntax_node7(v_a_2491_, v___x_2493_, v___x_2495_, v___x_2496_, v___x_2497_, v___x_2499_, v_rhs_2437_, v___x_2501_, v___x_2535_);
lean_inc(v_ref_2473_);
v_term_2457_ = v___x_2536_;
v___y_2458_ = v___y_2448_;
v___y_2459_ = v___y_2449_;
v___y_2460_ = v___y_2450_;
v___y_2461_ = v___y_2451_;
v___y_2462_ = v___y_2452_;
v___y_2463_ = v___y_2453_;
v_ref_2464_ = v_ref_2473_;
v___y_2465_ = v___y_2454_;
goto v___jp_2456_;
}
else
{
lean_object* v_a_2537_; uint8_t v_tag_2538_; 
lean_dec(v_val_2489_);
lean_dec(v___x_2488_);
lean_dec(v___x_2483_);
lean_dec(v_body_2447_);
lean_dec(v___x_2446_);
lean_dec_ref(v___x_2444_);
lean_dec_ref(v___x_2443_);
lean_dec_ref(v___x_2442_);
lean_dec_ref(v_a_2440_);
lean_dec(v_rhs_2437_);
v_a_2537_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2537_);
lean_dec_ref_known(v___x_2490_, 1);
v_tag_2538_ = 1;
struct lean_results_1 _res = {v_a_2537_, v_tag_2538_};
return _res;
}
}
else
{
lean_object* v___y_2539_; uint8_t v___y_2540_; 
lean_dec(v_eq_x3f_2481_);
lean_inc_ref(v_a_2440_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_a_2440_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_);
v___y_2539_ = _res.v0;
v___y_2540_ = _res.v1;
}
if (v___y_2540_ == 0)
{
lean_object* v___x_2541_; 
lean_inc(v___y_2454_);
lean_inc_ref(v___y_2453_);
lean_inc(v___y_2452_);
lean_inc_ref(v___y_2451_);
lean_inc(v___y_2450_);
lean_inc_ref(v___y_2449_);
lean_inc_ref(v___y_2448_);
lean_inc(v_ref_2473_);
v___x_2541_ = lean_apply_9(v___f_2445_, v_ref_2473_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, lean_box(0));
if (lean_ptr_tag(v___x_2541_) == 0)
{
lean_object* v_a_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; 
v_a_2542_ = lean_ctor_get(v___x_2541_, 0);
lean_inc_n(v_a_2542_, 32);
lean_dec_ref_known(v___x_2541_, 1);
v___x_2543_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__5));
lean_inc_ref_n(v___x_2444_, 8);
lean_inc_ref_n(v___x_2443_, 8);
lean_inc_ref_n(v___x_2442_, 8);
v___x_2544_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2543_);
v___x_2545_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__6));
v___x_2546_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2546_, 0, v_a_2542_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
v___x_2547_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2547_, 0, v_a_2542_);
lean_ctor_set(v___x_2547_, 1, v___x_2478_);
v___x_2548_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2548_, 0, v_a_2542_);
lean_ctor_set(v___x_2548_, 1, v___x_2480_);
lean_ctor_set(v___x_2548_, 2, v___x_2483_);
lean_ctor_set(v___x_2548_, 3, v___x_2484_);
v___x_2549_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_2550_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2550_, 0, v_a_2542_);
lean_ctor_set(v___x_2550_, 1, v___x_2549_);
v___x_2551_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7));
v___x_2552_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2552_, 0, v_a_2542_);
lean_ctor_set(v___x_2552_, 1, v___x_2551_);
v___x_2553_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__8));
v___x_2554_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2553_);
v___x_2555_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__9));
v___x_2556_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2556_, 0, v_a_2542_);
lean_ctor_set(v___x_2556_, 1, v___x_2555_);
v___x_2557_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10));
v___x_2558_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2557_);
v___x_2559_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2559_, 0, v_a_2542_);
lean_ctor_set(v___x_2559_, 1, v___x_2557_);
v___x_2560_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_2561_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_2562_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2562_, 0, v_a_2542_);
lean_ctor_set(v___x_2562_, 1, v___x_2560_);
lean_ctor_set(v___x_2562_, 2, v___x_2561_);
v___x_2563_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__17));
v___x_2564_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2563_);
v___x_2565_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19));
v___x_2566_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2566_, 0, v_a_2542_);
lean_ctor_set(v___x_2566_, 1, v___x_2565_);
v___x_2567_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2567_, 0, v_a_2542_);
lean_ctor_set(v___x_2567_, 1, v___x_2563_);
v___x_2568_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__18));
v___x_2569_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2568_);
v___x_2570_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__19));
v___x_2571_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2571_, 0, v_a_2542_);
lean_ctor_set(v___x_2571_, 1, v___x_2570_);
v___x_2572_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__20));
v___x_2573_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2572_);
v___x_2574_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__21));
v___x_2575_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2575_, 0, v_a_2542_);
lean_ctor_set(v___x_2575_, 1, v___x_2574_);
v___x_2576_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2573_, v___x_2575_);
v___x_2577_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2560_, v___x_2576_);
v___x_2578_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__22));
v___x_2579_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2579_, 0, v_a_2542_);
lean_ctor_set(v___x_2579_, 1, v___x_2578_);
lean_inc_ref_n(v___x_2562_, 2);
v___x_2580_ = l_Lean_Syntax_node5(v_a_2542_, v___x_2569_, v___x_2571_, v___x_2577_, v___x_2562_, v___x_2579_, v___y_2539_);
v___x_2581_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37));
v___x_2582_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2582_, 0, v_a_2542_);
lean_ctor_set(v___x_2582_, 1, v___x_2581_);
lean_inc_ref(v___x_2550_);
v___x_2583_ = l_Lean_Syntax_node5(v_a_2542_, v___x_2564_, v___x_2566_, v___x_2567_, v___x_2550_, v___x_2580_, v___x_2582_);
v___x_2584_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2560_, v___x_2583_);
v___x_2585_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__11));
v___x_2586_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2585_);
v___x_2587_ = l_Lean_Syntax_node2(v_a_2542_, v___x_2586_, v___x_2562_, v___x_2488_);
v___x_2588_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2560_, v___x_2587_);
v___x_2589_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12));
v___x_2590_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2590_, 0, v_a_2542_);
lean_ctor_set(v___x_2590_, 1, v___x_2589_);
v___x_2591_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__13));
v___x_2592_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2591_);
v___x_2593_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__14));
v___x_2594_ = l_Lean_Name_mkStr4(v___x_2442_, v___x_2443_, v___x_2444_, v___x_2593_);
v___x_2595_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15));
v___x_2596_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2596_, 0, v_a_2542_);
lean_ctor_set(v___x_2596_, 1, v___x_2595_);
v___x_2597_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2560_, v___x_2446_);
v___x_2598_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2560_, v___x_2597_);
v___x_2599_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16));
v___x_2600_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2600_, 0, v_a_2542_);
lean_ctor_set(v___x_2600_, 1, v___x_2599_);
v___x_2601_ = l_Lean_Syntax_node4(v_a_2542_, v___x_2594_, v___x_2596_, v___x_2598_, v___x_2600_, v_body_2447_);
v___x_2602_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2560_, v___x_2601_);
v___x_2603_ = l_Lean_Syntax_node1(v_a_2542_, v___x_2592_, v___x_2602_);
v___x_2604_ = l_Lean_Syntax_node6(v_a_2542_, v___x_2558_, v___x_2559_, v___x_2562_, v___x_2584_, v___x_2588_, v___x_2590_, v___x_2603_);
lean_inc_ref(v___x_2552_);
lean_inc_ref(v___x_2548_);
lean_inc_ref(v___x_2547_);
v___x_2605_ = l_Lean_Syntax_node5(v_a_2542_, v___x_2554_, v___x_2556_, v___x_2547_, v___x_2548_, v___x_2552_, v___x_2604_);
v___x_2606_ = l_Lean_Syntax_node7(v_a_2542_, v___x_2544_, v___x_2546_, v___x_2547_, v___x_2548_, v___x_2550_, v_rhs_2437_, v___x_2552_, v___x_2605_);
lean_inc(v_ref_2473_);
v_term_2457_ = v___x_2606_;
v___y_2458_ = v___y_2448_;
v___y_2459_ = v___y_2449_;
v___y_2460_ = v___y_2450_;
v___y_2461_ = v___y_2451_;
v___y_2462_ = v___y_2452_;
v___y_2463_ = v___y_2453_;
v_ref_2464_ = v_ref_2473_;
v___y_2465_ = v___y_2454_;
goto v___jp_2456_;
}
else
{
lean_object* v_a_2607_; uint8_t v_tag_2608_; 
lean_dec(v___y_2539_);
lean_dec(v___x_2488_);
lean_dec(v___x_2483_);
lean_dec(v_body_2447_);
lean_dec(v___x_2446_);
lean_dec_ref(v___x_2444_);
lean_dec_ref(v___x_2443_);
lean_dec_ref(v___x_2442_);
lean_dec_ref(v_a_2440_);
lean_dec(v_rhs_2437_);
v_a_2607_ = lean_ctor_get(v___x_2541_, 0);
lean_inc(v_a_2607_);
lean_dec_ref_known(v___x_2541_, 1);
v_tag_2608_ = 1;
struct lean_results_1 _res = {v_a_2607_, v_tag_2608_};
return _res;
}
}
else
{
uint8_t v_tag_2609_; 
lean_dec(v___x_2488_);
lean_dec(v___x_2483_);
lean_dec(v_body_2447_);
lean_dec(v___x_2446_);
lean_dec_ref(v___f_2445_);
lean_dec_ref(v___x_2444_);
lean_dec_ref(v___x_2443_);
lean_dec_ref(v___x_2442_);
lean_dec_ref(v_a_2440_);
lean_dec(v_rhs_2437_);
v_tag_2609_ = 1;
struct lean_results_1 _res = {v___y_2539_, v_tag_2609_};
return _res;
}
}
v___jp_2456_:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___f_2469_; 
v___x_2466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2466_, 0, v_a_2440_);
v___x_2467_ = lean_box(0);
v___x_2468_ = lean_box(v___x_2441_);
lean_inc(v_term_2457_);
v___f_2469_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__5___boxed), 12, 4);
lean_closure_set(v___f_2469_, 0, v_term_2457_);
lean_closure_set(v___f_2469_, 1, v___x_2466_);
lean_closure_set(v___f_2469_, 2, v___x_2468_);
lean_closure_set(v___f_2469_, 3, v___x_2467_);
return l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg(v_ref_2464_, v_term_2457_, v___f_2469_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2465_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___boxed(lean_object** _args){
lean_object* v_rhs_2610_ = _args[0];
lean_object* v___x_2611_ = _args[1];
lean_object* v_config_2612_ = _args[2];
lean_object* v_a_2613_ = _args[3];
lean_object* v___x_2614_ = _args[4];
lean_object* v___x_2615_ = _args[5];
lean_object* v___x_2616_ = _args[6];
lean_object* v___x_2617_ = _args[7];
lean_object* v___f_2618_ = _args[8];
lean_object* v___x_2619_ = _args[9];
lean_object* v_body_2620_ = _args[10];
lean_object* v___y_2621_ = _args[11];
lean_object* v___y_2622_ = _args[12];
lean_object* v___y_2623_ = _args[13];
lean_object* v___y_2624_ = _args[14];
lean_object* v___y_2625_ = _args[15];
lean_object* v___y_2626_ = _args[16];
lean_object* v___y_2627_ = _args[17];
lean_object* v___y_2628_ = _args[18];
_start:
{
uint8_t v___x_86332__boxed_2629_; uint8_t v___x_86334__boxed_2630_; lean_object* v_res_2631_; 
v___x_86332__boxed_2629_ = lean_unbox(v___x_2611_);
v___x_86334__boxed_2630_ = lean_unbox(v___x_2614_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign___lam__6(v_rhs_2610_, v___x_86332__boxed_2629_, v_config_2612_, v_a_2613_, v___x_86334__boxed_2630_, v___x_2615_, v___x_2616_, v___x_2617_, v___f_2618_, v___x_2619_, v_body_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v_res_2631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2631_, 0, _res.v0);
}
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec_ref(v___y_2621_);
return v_res_2631_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0(void){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2632_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__1(void){
_start:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; 
v___x_2633_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0);
v___x_2634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2633_);
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg(){
_start:
{
lean_object* v___x_2636_; 
v___x_2636_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__1);
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___boxed(lean_object* v___dummy_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg();
return v_res_2638_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___closed__0(void){
_start:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; 
v___x_2639_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0);
v___x_2640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2639_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg(){
_start:
{
lean_object* v___x_2642_; 
v___x_2642_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___closed__0);
return v___x_2642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg___boxed(lean_object* v___dummy_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg();
return v_res_2644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(lean_object* v_cls_2647_, lean_object* v_msg_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_){
_start:
{
lean_object* v_ref_2654_; lean_object* v___y_2655_; uint8_t v___y_2656_; lean_object* v___x_2657_; lean_object* v_traceState_2658_; lean_object* v_env_2659_; lean_object* v_nextMacroScope_2660_; lean_object* v_ngen_2661_; lean_object* v_auxDeclNGen_2662_; lean_object* v_cache_2663_; lean_object* v_recordedDeps_2664_; lean_object* v_messages_2665_; lean_object* v_infoState_2666_; lean_object* v_snapshotTasks_2667_; lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2695_; 
v_ref_2654_ = lean_ctor_get(v___y_2651_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0_spec__1(v_msg_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_);
v___y_2655_ = _res.v0;
v___y_2656_ = _res.v1;
}
v___x_2657_ = lean_st_ref_take(v___y_2652_);
v_traceState_2658_ = lean_ctor_get(v___x_2657_, 4);
v_env_2659_ = lean_ctor_get(v___x_2657_, 0);
v_nextMacroScope_2660_ = lean_ctor_get(v___x_2657_, 1);
v_ngen_2661_ = lean_ctor_get(v___x_2657_, 2);
v_auxDeclNGen_2662_ = lean_ctor_get(v___x_2657_, 3);
v_cache_2663_ = lean_ctor_get(v___x_2657_, 5);
v_recordedDeps_2664_ = lean_ctor_get(v___x_2657_, 6);
v_messages_2665_ = lean_ctor_get(v___x_2657_, 7);
v_infoState_2666_ = lean_ctor_get(v___x_2657_, 8);
v_snapshotTasks_2667_ = lean_ctor_get(v___x_2657_, 9);
v_isSharedCheck_2695_ = !lean_is_exclusive(v___x_2657_);
if (v_isSharedCheck_2695_ == 0)
{
v___x_2669_ = v___x_2657_;
v_isShared_2670_ = v_isSharedCheck_2695_;
goto v_resetjp_2668_;
}
else
{
lean_inc(v_snapshotTasks_2667_);
lean_inc(v_infoState_2666_);
lean_inc(v_messages_2665_);
lean_inc(v_recordedDeps_2664_);
lean_inc(v_cache_2663_);
lean_inc(v_traceState_2658_);
lean_inc(v_auxDeclNGen_2662_);
lean_inc(v_ngen_2661_);
lean_inc(v_nextMacroScope_2660_);
lean_inc(v_env_2659_);
lean_dec(v___x_2657_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2695_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
uint64_t v_tid_2671_; lean_object* v_traces_2672_; lean_object* v___x_2674_; uint8_t v_isShared_2675_; uint8_t v_isSharedCheck_2694_; 
v_tid_2671_ = lean_ctor_get_uint64(v_traceState_2658_, sizeof(void*)*1);
v_traces_2672_ = lean_ctor_get(v_traceState_2658_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v_traceState_2658_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2674_ = v_traceState_2658_;
v_isShared_2675_ = v_isSharedCheck_2694_;
goto v_resetjp_2673_;
}
else
{
lean_inc(v_traces_2672_);
lean_dec(v_traceState_2658_);
v___x_2674_ = lean_box(0);
v_isShared_2675_ = v_isSharedCheck_2694_;
goto v_resetjp_2673_;
}
v_resetjp_2673_:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; double v___x_2678_; uint8_t v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2687_; 
v___x_2676_ = lean_box(0);
v___x_2677_ = lean_box(0);
v___x_2678_ = lean_float_of_bits(0ULL);
v___x_2679_ = 0;
v___x_2680_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__22));
v___x_2681_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2681_, 0, v_cls_2647_);
lean_ctor_set(v___x_2681_, 1, v___x_2677_);
lean_ctor_set(v___x_2681_, 2, v___x_2680_);
lean_ctor_set_float(v___x_2681_, sizeof(void*)*3, v___x_2678_);
lean_ctor_set_float(v___x_2681_, sizeof(void*)*3 + 8, v___x_2678_);
lean_ctor_set_uint8(v___x_2681_, sizeof(void*)*3 + 16, v___x_2679_);
v___x_2682_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg___closed__0));
v___x_2683_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2683_, 0, v___x_2681_);
lean_ctor_set(v___x_2683_, 1, v___y_2655_);
lean_ctor_set(v___x_2683_, 2, v___x_2682_);
lean_inc(v_ref_2654_);
v___x_2684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2684_, 0, v_ref_2654_);
lean_ctor_set(v___x_2684_, 1, v___x_2683_);
v___x_2685_ = l_Lean_PersistentArray_push___redArg(v_traces_2672_, v___x_2684_);
if (v_isShared_2675_ == 0)
{
lean_ctor_set(v___x_2674_, 0, v___x_2685_);
v___x_2687_ = v___x_2674_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___x_2685_);
lean_ctor_set_uint64(v_reuseFailAlloc_2693_, sizeof(void*)*1, v_tid_2671_);
v___x_2687_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
lean_object* v___x_2689_; 
if (v_isShared_2670_ == 0)
{
lean_ctor_set(v___x_2669_, 4, v___x_2687_);
v___x_2689_ = v___x_2669_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v_env_2659_);
lean_ctor_set(v_reuseFailAlloc_2692_, 1, v_nextMacroScope_2660_);
lean_ctor_set(v_reuseFailAlloc_2692_, 2, v_ngen_2661_);
lean_ctor_set(v_reuseFailAlloc_2692_, 3, v_auxDeclNGen_2662_);
lean_ctor_set(v_reuseFailAlloc_2692_, 4, v___x_2687_);
lean_ctor_set(v_reuseFailAlloc_2692_, 5, v_cache_2663_);
lean_ctor_set(v_reuseFailAlloc_2692_, 6, v_recordedDeps_2664_);
lean_ctor_set(v_reuseFailAlloc_2692_, 7, v_messages_2665_);
lean_ctor_set(v_reuseFailAlloc_2692_, 8, v_infoState_2666_);
lean_ctor_set(v_reuseFailAlloc_2692_, 9, v_snapshotTasks_2667_);
v___x_2689_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
lean_object* v___x_2690_; uint8_t v_tag_2691_; 
v___x_2690_ = lean_st_ref_put(v___y_2652_, v___x_2689_);
v_tag_2691_ = 0;
struct lean_results_1 _res = {v___x_2676_, v_tag_2691_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg___boxed(lean_object* v_cls_2696_, lean_object* v_msg_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_){
_start:
{
lean_object* v_res_2703_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(v_cls_2696_, v_msg_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_);
v_res_2703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2703_, 0, _res.v0);
}
lean_dec(v___y_2701_);
lean_dec_ref(v___y_2700_);
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___lam__0(lean_object* v_addEntryFn_2704_, lean_object* v_entry_2705_, lean_object* v_s_2706_){
_start:
{
lean_object* v_importedEntries_2707_; lean_object* v_state_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2716_; 
v_importedEntries_2707_ = lean_ctor_get(v_s_2706_, 0);
v_state_2708_ = lean_ctor_get(v_s_2706_, 1);
v_isSharedCheck_2716_ = !lean_is_exclusive(v_s_2706_);
if (v_isSharedCheck_2716_ == 0)
{
v___x_2710_ = v_s_2706_;
v_isShared_2711_ = v_isSharedCheck_2716_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_state_2708_);
lean_inc(v_importedEntries_2707_);
lean_dec(v_s_2706_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2716_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v_state_2712_; lean_object* v___x_2714_; 
v_state_2712_ = lean_apply_2(v_addEntryFn_2704_, v_state_2708_, v_entry_2705_);
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 1, v_state_2712_);
v___x_2714_ = v___x_2710_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v_importedEntries_2707_);
lean_ctor_set(v_reuseFailAlloc_2715_, 1, v_state_2712_);
v___x_2714_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
return v___x_2714_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg(lean_object* v_keys_2717_, lean_object* v_k_2718_, uint8_t v_miss_2719_, size_t v_i_2720_){
_start:
{
size_t v___x_2721_; uint8_t v___x_2722_; 
v___x_2721_ = lean_array_size(v_keys_2717_);
v___x_2722_ = lean_usize_dec_lt(v_i_2720_, v___x_2721_);
if (v___x_2722_ == 0)
{
return v_miss_2719_;
}
else
{
lean_object* v_key_2723_; uint8_t v___x_2724_; 
v_key_2723_ = lean_array_uget_borrowed(v_keys_2717_, v_i_2720_);
v___x_2724_ = l_Lean_instBEqExtraModUse_beq(v_k_2718_, v_key_2723_);
if (v___x_2724_ == 0)
{
size_t v___x_2725_; size_t v___x_2726_; 
v___x_2725_ = ((size_t)1ULL);
v___x_2726_ = lean_usize_add(v_i_2720_, v___x_2725_);
v_i_2720_ = v___x_2726_;
goto _start;
}
else
{
return v___x_2724_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg___boxed(lean_object* v_keys_2728_, lean_object* v_k_2729_, lean_object* v_miss_2730_, lean_object* v_i_2731_){
_start:
{
uint8_t v_miss_boxed_2732_; size_t v_i_boxed_2733_; uint8_t v_res_2734_; lean_object* v_r_2735_; 
v_miss_boxed_2732_ = lean_unbox(v_miss_2730_);
v_i_boxed_2733_ = lean_unbox_usize(v_i_2731_);
lean_dec(v_i_2731_);
v_res_2734_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg(v_keys_2728_, v_k_2729_, v_miss_boxed_2732_, v_i_boxed_2733_);
lean_dec_ref(v_k_2729_);
lean_dec_ref(v_keys_2728_);
v_r_2735_ = lean_box(v_res_2734_);
return v_r_2735_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg(lean_object* v_x_2736_, size_t v_x_2737_, lean_object* v_x_2738_){
_start:
{
if (lean_ptr_tag(v_x_2736_) == 0)
{
lean_object* v_es_2739_; lean_object* v___x_2740_; size_t v___x_2741_; size_t v___x_2742_; lean_object* v_j_2743_; lean_object* v___x_2744_; 
v_es_2739_ = lean_ctor_get(v_x_2736_, 0);
v___x_2740_ = lean_box(2);
v___x_2741_ = ((size_t)31ULL);
v___x_2742_ = lean_usize_land(v_x_2737_, v___x_2741_);
v_j_2743_ = lean_usize_to_nat(v___x_2742_);
v___x_2744_ = lean_array_get_borrowed(v___x_2740_, v_es_2739_, v_j_2743_);
lean_dec(v_j_2743_);
switch(lean_obj_tag(v___x_2744_))
{
case 0:
{
lean_object* v_key_2745_; uint8_t v___x_2746_; 
v_key_2745_ = lean_ctor_get(v___x_2744_, 0);
v___x_2746_ = l_Lean_instBEqExtraModUse_beq(v_x_2738_, v_key_2745_);
return v___x_2746_;
}
case 1:
{
lean_object* v_node_2747_; size_t v___x_2748_; size_t v___x_2749_; 
v_node_2747_ = lean_ctor_get(v___x_2744_, 0);
v___x_2748_ = ((size_t)5ULL);
v___x_2749_ = lean_usize_shift_right(v_x_2737_, v___x_2748_);
v_x_2736_ = v_node_2747_;
v_x_2737_ = v___x_2749_;
goto _start;
}
case 2:
{
uint8_t v___x_2751_; 
v___x_2751_ = 0;
return v___x_2751_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2752_; uint8_t v___x_2753_; size_t v_i_2754_; uint8_t v___x_2755_; 
v_ks_2752_ = lean_ctor_get(v_x_2736_, 0);
v___x_2753_ = 0;
v_i_2754_ = ((size_t)0ULL);
v___x_2755_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg(v_ks_2752_, v_x_2738_, v___x_2753_, v_i_2754_);
return v___x_2755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg___boxed(lean_object* v_x_2756_, lean_object* v_x_2757_, lean_object* v_x_2758_){
_start:
{
size_t v_x_86827__boxed_2759_; uint8_t v_res_2760_; lean_object* v_r_2761_; 
v_x_86827__boxed_2759_ = lean_unbox_usize(v_x_2757_);
lean_dec(v_x_2757_);
v_res_2760_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg(v_x_2756_, v_x_86827__boxed_2759_, v_x_2758_);
lean_dec_ref(v_x_2758_);
lean_dec_ref(v_x_2756_);
v_r_2761_ = lean_box(v_res_2760_);
return v_r_2761_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg(lean_object* v_x_2762_, lean_object* v_x_2763_){
_start:
{
uint64_t v___x_2764_; size_t v___x_2765_; uint8_t v___x_2766_; 
v___x_2764_ = l_Lean_instHashableExtraModUse_hash(v_x_2763_);
v___x_2765_ = lean_uint64_to_usize(v___x_2764_);
v___x_2766_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg(v_x_2762_, v___x_2765_, v_x_2763_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg___boxed(lean_object* v_x_2767_, lean_object* v_x_2768_){
_start:
{
uint8_t v_res_2769_; lean_object* v_r_2770_; 
v_res_2769_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg(v_x_2767_, v_x_2768_);
lean_dec_ref(v_x_2768_);
lean_dec_ref(v_x_2767_);
v_r_2770_ = lean_box(v_res_2769_);
return v_r_2770_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0(void){
_start:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; 
v___x_2771_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg___closed__0);
v___x_2772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2771_);
return v___x_2772_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__1(void){
_start:
{
lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2773_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0);
v___x_2774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2773_);
lean_ctor_set(v___x_2774_, 1, v___x_2773_);
return v___x_2774_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2(void){
_start:
{
lean_object* v___x_2775_; 
v___x_2775_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27___redArg();
return v___x_2775_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__3(void){
_start:
{
lean_object* v___x_2776_; lean_object* v___x_2777_; 
v___x_2776_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0);
v___x_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2777_, 0, v___x_2776_);
lean_ctor_set(v___x_2777_, 1, v___x_2776_);
return v___x_2777_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__4(void){
_start:
{
lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; 
v___x_2778_ = lean_unsigned_to_nat(0u);
v___x_2779_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0);
v___x_2780_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
lean_ctor_set(v___x_2780_, 2, v___x_2778_);
return v___x_2780_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5(void){
_start:
{
lean_object* v___x_2781_; 
v___x_2781_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24___redArg();
return v___x_2781_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__6(void){
_start:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; 
v___x_2782_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5);
v___x_2783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2782_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
return v___x_2783_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__7(void){
_start:
{
lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2784_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5);
v___x_2785_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__6);
v___x_2786_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__4);
v___x_2787_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__3);
v___x_2788_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__0);
v___x_2789_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2);
v___x_2790_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2789_);
lean_ctor_set(v___x_2790_, 1, v___x_2788_);
lean_ctor_set(v___x_2790_, 2, v___x_2787_);
lean_ctor_set(v___x_2790_, 3, v___x_2788_);
lean_ctor_set(v___x_2790_, 4, v___x_2788_);
lean_ctor_set(v___x_2790_, 5, v___x_2788_);
lean_ctor_set(v___x_2790_, 6, v___x_2786_);
lean_ctor_set(v___x_2790_, 7, v___x_2785_);
lean_ctor_set(v___x_2790_, 8, v___x_2784_);
return v___x_2790_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__8(void){
_start:
{
lean_object* v___x_2791_; 
v___x_2791_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_2791_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__9(void){
_start:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2792_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__8);
v___x_2793_ = lean_thunk_pure(v___x_2792_);
return v___x_2793_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__10(void){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v___x_2794_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__9);
v___x_2795_ = lean_box(0);
v___x_2796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
lean_ctor_set(v___x_2796_, 1, v___x_2794_);
return v___x_2796_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__11(void){
_start:
{
lean_object* v___x_2797_; lean_object* v___x_2798_; 
v___x_2797_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__10);
v___x_2798_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2797_);
return v___x_2798_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__15(void){
_start:
{
lean_object* v___x_2803_; lean_object* v___x_2804_; 
v___x_2803_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__14));
v___x_2804_ = l_Lean_stringToMessageData(v___x_2803_);
return v___x_2804_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__17(void){
_start:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; 
v___x_2806_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__16));
v___x_2807_ = l_Lean_stringToMessageData(v___x_2806_);
return v___x_2807_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__18(void){
_start:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2808_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__22));
v___x_2809_ = l_Lean_stringToMessageData(v___x_2808_);
return v___x_2809_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__21(void){
_start:
{
lean_object* v_cls_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; 
v_cls_2813_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__13));
v___x_2814_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__20));
v___x_2815_ = l_Lean_Name_append(v___x_2814_, v_cls_2813_);
return v___x_2815_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__23(void){
_start:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2817_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__22));
v___x_2818_ = l_Lean_stringToMessageData(v___x_2817_);
return v___x_2818_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__25(void){
_start:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__24));
v___x_2821_ = l_Lean_stringToMessageData(v___x_2820_);
return v___x_2821_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18(lean_object* v_mod_2826_, uint8_t v_isMeta_2827_, lean_object* v_hint_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_){
_start:
{
lean_object* v___y_2838_; lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___x_2869_; lean_object* v_env_2870_; uint8_t v_isExporting_2871_; lean_object* v_entry_2872_; lean_object* v___x_2873_; lean_object* v_env_2874_; lean_object* v___x_2875_; lean_object* v_toEnvExtension_2876_; lean_object* v_addEntryFn_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; uint8_t v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v_state_2883_; lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_2969_; 
v___x_2869_ = lean_st_ref_get(v___y_2835_);
v_env_2870_ = lean_ctor_get(v___x_2869_, 0);
lean_inc_ref(v_env_2870_);
lean_dec(v___x_2869_);
v_isExporting_2871_ = lean_ctor_get_uint8(v_env_2870_, sizeof(void*)*13);
lean_dec_ref(v_env_2870_);
lean_inc(v_mod_2826_);
v_entry_2872_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_2872_, 0, v_mod_2826_);
lean_ctor_set_uint8(v_entry_2872_, sizeof(void*)*1, v_isExporting_2871_);
lean_ctor_set_uint8(v_entry_2872_, sizeof(void*)*1 + 1, v_isMeta_2827_);
v___x_2873_ = lean_st_ref_get(v___y_2835_);
v_env_2874_ = lean_ctor_get(v___x_2873_, 0);
lean_inc_ref(v_env_2874_);
lean_dec(v___x_2873_);
v___x_2875_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_2876_ = lean_ctor_get(v___x_2875_, 0);
v_addEntryFn_2877_ = lean_ctor_get(v___x_2875_, 3);
v___x_2878_ = lean_box(1);
v___x_2879_ = lean_box(0);
v___x_2880_ = 0;
v___x_2881_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__11);
v___x_2882_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2881_, v_toEnvExtension_2876_, v_env_2874_, v___x_2878_, v___x_2879_, v___x_2880_);
lean_dec_ref(v_env_2874_);
v_state_2883_ = lean_ctor_get(v___x_2882_, 1);
v_isSharedCheck_2969_ = !lean_is_exclusive(v___x_2882_);
if (v_isSharedCheck_2969_ == 0)
{
lean_object* v_unused_2970_; 
v_unused_2970_ = lean_ctor_get(v___x_2882_, 0);
lean_dec(v_unused_2970_);
v___x_2885_ = v___x_2882_;
v_isShared_2886_ = v_isSharedCheck_2969_;
goto v_resetjp_2884_;
}
else
{
lean_inc(v_state_2883_);
lean_dec(v___x_2882_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_2969_;
goto v_resetjp_2884_;
}
v___jp_2837_:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v_mctx_2853_; lean_object* v_zetaDeltaFVarIds_2854_; lean_object* v_postponed_2855_; lean_object* v_diag_2856_; lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2867_; 
v___x_2849_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__1);
v___x_2850_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2850_, 0, v___y_2848_);
lean_ctor_set(v___x_2850_, 1, v___y_2847_);
lean_ctor_set(v___x_2850_, 2, v___y_2844_);
lean_ctor_set(v___x_2850_, 3, v___y_2843_);
lean_ctor_set(v___x_2850_, 4, v___y_2842_);
lean_ctor_set(v___x_2850_, 5, v___x_2849_);
lean_ctor_set(v___x_2850_, 6, v___y_2845_);
lean_ctor_set(v___x_2850_, 7, v___y_2846_);
lean_ctor_set(v___x_2850_, 8, v___y_2841_);
lean_ctor_set(v___x_2850_, 9, v___y_2839_);
v___x_2851_ = lean_st_ref_put(v___y_2840_, v___x_2850_);
v___x_2852_ = lean_st_ref_take(v___y_2838_);
v_mctx_2853_ = lean_ctor_get(v___x_2852_, 0);
v_zetaDeltaFVarIds_2854_ = lean_ctor_get(v___x_2852_, 2);
v_postponed_2855_ = lean_ctor_get(v___x_2852_, 3);
v_diag_2856_ = lean_ctor_get(v___x_2852_, 4);
v_isSharedCheck_2867_ = !lean_is_exclusive(v___x_2852_);
if (v_isSharedCheck_2867_ == 0)
{
lean_object* v_unused_2868_; 
v_unused_2868_ = lean_ctor_get(v___x_2852_, 1);
lean_dec(v_unused_2868_);
v___x_2858_ = v___x_2852_;
v_isShared_2859_ = v_isSharedCheck_2867_;
goto v_resetjp_2857_;
}
else
{
lean_inc(v_diag_2856_);
lean_inc(v_postponed_2855_);
lean_inc(v_zetaDeltaFVarIds_2854_);
lean_inc(v_mctx_2853_);
lean_dec(v___x_2852_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2867_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2863_; 
v___x_2860_ = lean_box(0);
v___x_2861_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__7);
if (v_isShared_2859_ == 0)
{
lean_ctor_set(v___x_2858_, 1, v___x_2861_);
v___x_2863_ = v___x_2858_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v_mctx_2853_);
lean_ctor_set(v_reuseFailAlloc_2866_, 1, v___x_2861_);
lean_ctor_set(v_reuseFailAlloc_2866_, 2, v_zetaDeltaFVarIds_2854_);
lean_ctor_set(v_reuseFailAlloc_2866_, 3, v_postponed_2855_);
lean_ctor_set(v_reuseFailAlloc_2866_, 4, v_diag_2856_);
v___x_2863_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
lean_object* v___x_2864_; uint8_t v_tag_2865_; 
v___x_2864_ = lean_st_ref_put(v___y_2838_, v___x_2863_);
v_tag_2865_ = 0;
struct lean_results_1 _res = {v___x_2860_, v_tag_2865_};
return _res;
}
}
}
v_resetjp_2884_:
{
lean_object* v_snd_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2967_; 
v_snd_2887_ = lean_ctor_get(v_state_2883_, 1);
v_isSharedCheck_2967_ = !lean_is_exclusive(v_state_2883_);
if (v_isSharedCheck_2967_ == 0)
{
lean_object* v_unused_2968_; 
v_unused_2968_ = lean_ctor_get(v_state_2883_, 0);
lean_dec(v_unused_2968_);
v___x_2889_ = v_state_2883_;
v_isShared_2890_ = v_isSharedCheck_2967_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_snd_2887_);
lean_dec(v_state_2883_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2967_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2891_ = lean_thunk_get_own(v_snd_2887_);
lean_dec(v_snd_2887_);
v___x_2892_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg(v___x_2891_, v_entry_2872_);
lean_dec(v___x_2891_);
if (v___x_2892_ == 0)
{
lean_object* v_toCold_2893_; lean_object* v_options_2894_; lean_object* v_inheritedTraceOptions_2895_; uint8_t v_hasTrace_2896_; lean_object* v___f_2897_; uint8_t v___x_2898_; lean_object* v___y_2900_; lean_object* v___y_2901_; 
v_toCold_2893_ = lean_ctor_get(v___y_2834_, 0);
v_options_2894_ = lean_ctor_get(v_toCold_2893_, 2);
v_inheritedTraceOptions_2895_ = lean_ctor_get(v_toCold_2893_, 11);
v_hasTrace_2896_ = lean_ctor_get_uint8(v_options_2894_, sizeof(void*)*1);
lean_inc(v_addEntryFn_2877_);
v___f_2897_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___lam__0), 3, 2);
lean_closure_set(v___f_2897_, 0, v_addEntryFn_2877_);
lean_closure_set(v___f_2897_, 1, v_entry_2872_);
v___x_2898_ = 1;
if (v_hasTrace_2896_ == 0)
{
lean_del_object(v___x_2889_);
lean_del_object(v___x_2885_);
lean_dec(v_hint_2828_);
lean_dec(v_mod_2826_);
v___y_2900_ = v___y_2833_;
v___y_2901_ = v___y_2835_;
goto v___jp_2899_;
}
else
{
lean_object* v_cls_2927_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___x_2952_; uint8_t v___x_2953_; 
v_cls_2927_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__13));
v___x_2952_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__21, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__21_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__21);
v___x_2953_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2895_, v_options_2894_, v___x_2952_);
if (v___x_2953_ == 0)
{
lean_del_object(v___x_2889_);
lean_del_object(v___x_2885_);
lean_dec(v_hint_2828_);
lean_dec(v_mod_2826_);
v___y_2900_ = v___y_2833_;
v___y_2901_ = v___y_2835_;
goto v___jp_2899_;
}
else
{
lean_object* v___x_2954_; lean_object* v___y_2956_; 
v___x_2954_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__23, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__23_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__23);
if (v_isExporting_2871_ == 0)
{
lean_object* v___x_2963_; 
v___x_2963_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__28));
v___y_2956_ = v___x_2963_;
goto v___jp_2955_;
}
else
{
lean_object* v___x_2964_; 
v___x_2964_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__29));
v___y_2956_ = v___x_2964_;
goto v___jp_2955_;
}
v___jp_2955_:
{
lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
lean_inc_ref(v___y_2956_);
v___x_2957_ = l_Lean_stringToMessageData(v___y_2956_);
v___x_2958_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2954_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__25, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__25_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__25);
v___x_2960_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set(v___x_2960_, 1, v___x_2959_);
if (v_isMeta_2827_ == 0)
{
lean_object* v___x_2961_; 
v___x_2961_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__26));
v___y_2937_ = v___x_2960_;
v___y_2938_ = v___x_2961_;
goto v___jp_2936_;
}
else
{
lean_object* v___x_2962_; 
v___x_2962_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__27));
v___y_2937_ = v___x_2960_;
v___y_2938_ = v___x_2962_;
goto v___jp_2936_;
}
}
}
v___jp_2928_:
{
lean_object* v___x_2932_; 
if (v_isShared_2890_ == 0)
{
lean_ctor_set_tag(v___x_2889_, 8);
lean_ctor_set(v___x_2889_, 1, v___y_2930_);
lean_ctor_set(v___x_2889_, 0, v___y_2929_);
v___x_2932_ = v___x_2889_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v___y_2929_);
lean_ctor_set(v_reuseFailAlloc_2935_, 1, v___y_2930_);
v___x_2932_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
lean_object* v___y_2933_; uint8_t v___y_2934_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(v_cls_2927_, v___x_2932_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_);
v___y_2933_ = _res.v0;
v___y_2934_ = _res.v1;
}
if (v___y_2934_ == 0)
{
lean_dec(v___y_2933_);
v___y_2900_ = v___y_2833_;
v___y_2901_ = v___y_2835_;
goto v___jp_2899_;
}
else
{
lean_dec_ref(v___f_2897_);
struct lean_results_1 _res = {v___y_2933_, v___y_2934_};
return _res;
}
}
}
v___jp_2936_:
{
lean_object* v___x_2939_; lean_object* v___x_2941_; 
lean_inc_ref(v___y_2938_);
v___x_2939_ = l_Lean_stringToMessageData(v___y_2938_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set_tag(v___x_2885_, 8);
lean_ctor_set(v___x_2885_, 1, v___x_2939_);
lean_ctor_set(v___x_2885_, 0, v___y_2937_);
v___x_2941_ = v___x_2885_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v___y_2937_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v___x_2939_);
v___x_2941_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; uint8_t v___x_2946_; 
v___x_2942_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__15);
v___x_2943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2941_);
lean_ctor_set(v___x_2943_, 1, v___x_2942_);
v___x_2944_ = l_Lean_MessageData_ofName(v_mod_2826_);
v___x_2945_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2943_);
lean_ctor_set(v___x_2945_, 1, v___x_2944_);
v___x_2946_ = l_Lean_Name_isAnonymous(v_hint_2828_);
if (v___x_2946_ == 0)
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2947_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__17);
v___x_2948_ = l_Lean_MessageData_ofName(v_hint_2828_);
v___x_2949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2947_);
lean_ctor_set(v___x_2949_, 1, v___x_2948_);
v___y_2929_ = v___x_2945_;
v___y_2930_ = v___x_2949_;
goto v___jp_2928_;
}
else
{
lean_object* v___x_2950_; 
lean_dec(v_hint_2828_);
v___x_2950_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__18, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__18_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__18);
v___y_2929_ = v___x_2945_;
v___y_2930_ = v___x_2950_;
goto v___jp_2928_;
}
}
}
}
v___jp_2899_:
{
lean_object* v___x_2902_; uint8_t v_logWrites_2903_; 
v___x_2902_ = lean_st_ref_take(v___y_2901_);
v_logWrites_2903_ = lean_ctor_get_uint8(v_toEnvExtension_2876_, sizeof(void*)*6);
if (v_logWrites_2903_ == 0)
{
lean_object* v_env_2904_; lean_object* v_nextMacroScope_2905_; lean_object* v_ngen_2906_; lean_object* v_auxDeclNGen_2907_; lean_object* v_traceState_2908_; lean_object* v_recordedDeps_2909_; lean_object* v_messages_2910_; lean_object* v_infoState_2911_; lean_object* v_snapshotTasks_2912_; lean_object* v_asyncMode_2913_; lean_object* v___x_2914_; 
v_env_2904_ = lean_ctor_get(v___x_2902_, 0);
lean_inc_ref(v_env_2904_);
v_nextMacroScope_2905_ = lean_ctor_get(v___x_2902_, 1);
lean_inc(v_nextMacroScope_2905_);
v_ngen_2906_ = lean_ctor_get(v___x_2902_, 2);
lean_inc_ref(v_ngen_2906_);
v_auxDeclNGen_2907_ = lean_ctor_get(v___x_2902_, 3);
lean_inc_ref(v_auxDeclNGen_2907_);
v_traceState_2908_ = lean_ctor_get(v___x_2902_, 4);
lean_inc_ref(v_traceState_2908_);
v_recordedDeps_2909_ = lean_ctor_get(v___x_2902_, 6);
lean_inc_ref(v_recordedDeps_2909_);
v_messages_2910_ = lean_ctor_get(v___x_2902_, 7);
lean_inc_ref(v_messages_2910_);
v_infoState_2911_ = lean_ctor_get(v___x_2902_, 8);
lean_inc_ref(v_infoState_2911_);
v_snapshotTasks_2912_ = lean_ctor_get(v___x_2902_, 9);
lean_inc_ref(v_snapshotTasks_2912_);
lean_dec(v___x_2902_);
v_asyncMode_2913_ = lean_ctor_get(v_toEnvExtension_2876_, 2);
lean_inc_ref(v_toEnvExtension_2876_);
v___x_2914_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2876_, v_env_2904_, v___f_2897_, v_asyncMode_2913_, v___x_2879_, v___x_2898_);
v___y_2838_ = v___y_2900_;
v___y_2839_ = v_snapshotTasks_2912_;
v___y_2840_ = v___y_2901_;
v___y_2841_ = v_infoState_2911_;
v___y_2842_ = v_traceState_2908_;
v___y_2843_ = v_auxDeclNGen_2907_;
v___y_2844_ = v_ngen_2906_;
v___y_2845_ = v_recordedDeps_2909_;
v___y_2846_ = v_messages_2910_;
v___y_2847_ = v_nextMacroScope_2905_;
v___y_2848_ = v___x_2914_;
goto v___jp_2837_;
}
else
{
lean_object* v_env_2915_; lean_object* v_nextMacroScope_2916_; lean_object* v_ngen_2917_; lean_object* v_auxDeclNGen_2918_; lean_object* v_traceState_2919_; lean_object* v_recordedDeps_2920_; lean_object* v_messages_2921_; lean_object* v_infoState_2922_; lean_object* v_snapshotTasks_2923_; lean_object* v_asyncMode_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
v_env_2915_ = lean_ctor_get(v___x_2902_, 0);
lean_inc_ref(v_env_2915_);
v_nextMacroScope_2916_ = lean_ctor_get(v___x_2902_, 1);
lean_inc(v_nextMacroScope_2916_);
v_ngen_2917_ = lean_ctor_get(v___x_2902_, 2);
lean_inc_ref(v_ngen_2917_);
v_auxDeclNGen_2918_ = lean_ctor_get(v___x_2902_, 3);
lean_inc_ref(v_auxDeclNGen_2918_);
v_traceState_2919_ = lean_ctor_get(v___x_2902_, 4);
lean_inc_ref(v_traceState_2919_);
v_recordedDeps_2920_ = lean_ctor_get(v___x_2902_, 6);
lean_inc_ref(v_recordedDeps_2920_);
v_messages_2921_ = lean_ctor_get(v___x_2902_, 7);
lean_inc_ref(v_messages_2921_);
v_infoState_2922_ = lean_ctor_get(v___x_2902_, 8);
lean_inc_ref(v_infoState_2922_);
v_snapshotTasks_2923_ = lean_ctor_get(v___x_2902_, 9);
lean_inc_ref(v_snapshotTasks_2923_);
lean_dec(v___x_2902_);
v_asyncMode_2924_ = lean_ctor_get(v_toEnvExtension_2876_, 2);
lean_inc_ref_n(v_toEnvExtension_2876_, 2);
v___x_2925_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2876_, v_env_2915_);
lean_dec_ref(v_env_2915_);
v___x_2926_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2876_, v___x_2925_, v___f_2897_, v_asyncMode_2924_, v___x_2879_, v___x_2898_);
v___y_2838_ = v___y_2900_;
v___y_2839_ = v_snapshotTasks_2923_;
v___y_2840_ = v___y_2901_;
v___y_2841_ = v_infoState_2922_;
v___y_2842_ = v_traceState_2919_;
v___y_2843_ = v_auxDeclNGen_2918_;
v___y_2844_ = v_ngen_2917_;
v___y_2845_ = v_recordedDeps_2920_;
v___y_2846_ = v_messages_2921_;
v___y_2847_ = v_nextMacroScope_2916_;
v___y_2848_ = v___x_2926_;
goto v___jp_2837_;
}
}
}
else
{
lean_object* v___x_2965_; uint8_t v_tag_2966_; 
lean_del_object(v___x_2889_);
lean_del_object(v___x_2885_);
lean_dec_ref_known(v_entry_2872_, 1);
lean_dec(v_hint_2828_);
lean_dec(v_mod_2826_);
v___x_2965_ = lean_box(0);
v_tag_2966_ = 0;
struct lean_results_1 _res = {v___x_2965_, v_tag_2966_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___boxed(lean_object* v_mod_2971_, lean_object* v_isMeta_2972_, lean_object* v_hint_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_){
_start:
{
uint8_t v_isMeta_boxed_2982_; lean_object* v_res_2983_; 
v_isMeta_boxed_2982_ = lean_unbox(v_isMeta_2972_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18(v_mod_2971_, v_isMeta_boxed_2982_, v_hint_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_);
v_res_2983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2983_, 0, _res.v0);
}
lean_dec(v___y_2980_);
lean_dec_ref(v___y_2979_);
lean_dec(v___y_2978_);
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec_ref(v___y_2974_);
return v_res_2983_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__19(lean_object* v___x_2984_, lean_object* v_declName_2985_, lean_object* v_as_2986_, size_t v_sz_2987_, size_t v_i_2988_, lean_object* v_b_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_){
_start:
{
uint8_t v___x_2998_; 
v___x_2998_ = lean_usize_dec_lt(v_i_2988_, v_sz_2987_);
if (v___x_2998_ == 0)
{
uint8_t v_tag_2999_; 
lean_dec(v_declName_2985_);
v_tag_2999_ = 0;
struct lean_results_1 _res = {v_b_2989_, v_tag_2999_};
return _res;
}
else
{
lean_object* v___x_3000_; lean_object* v_modules_3001_; lean_object* v___x_3002_; lean_object* v_a_3003_; lean_object* v___x_3004_; lean_object* v_toImport_3005_; lean_object* v_module_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; lean_object* v___y_3009_; uint8_t v___y_3010_; 
v___x_3000_ = l_Lean_Environment_header(v___x_2984_);
v_modules_3001_ = lean_ctor_get(v___x_3000_, 3);
lean_inc_ref(v_modules_3001_);
lean_dec_ref(v___x_3000_);
v___x_3002_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_3003_ = lean_array_uget_borrowed(v_as_2986_, v_i_2988_);
v___x_3004_ = lean_array_get(v___x_3002_, v_modules_3001_, v_a_3003_);
lean_dec_ref(v_modules_3001_);
v_toImport_3005_ = lean_ctor_get(v___x_3004_, 0);
lean_inc_ref(v_toImport_3005_);
lean_dec(v___x_3004_);
v_module_3006_ = lean_ctor_get(v_toImport_3005_, 0);
lean_inc(v_module_3006_);
lean_dec_ref(v_toImport_3005_);
v___x_3007_ = lean_box(0);
v___x_3008_ = 0;
lean_inc(v_declName_2985_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18(v_module_3006_, v___x_3008_, v_declName_2985_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, v___y_2995_, v___y_2996_);
v___y_3009_ = _res.v0;
v___y_3010_ = _res.v1;
}
if (v___y_3010_ == 0)
{
size_t v___x_3011_; size_t v___x_3012_; 
lean_dec(v___y_3009_);
v___x_3011_ = ((size_t)1ULL);
v___x_3012_ = lean_usize_add(v_i_2988_, v___x_3011_);
v_i_2988_ = v___x_3012_;
v_b_2989_ = v___x_3007_;
goto _start;
}
else
{
lean_dec(v_declName_2985_);
struct lean_results_1 _res = {v___y_3009_, v___y_3010_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__19___boxed(lean_object* v___x_3015_, lean_object* v_declName_3016_, lean_object* v_as_3017_, lean_object* v_sz_3018_, lean_object* v_i_3019_, lean_object* v_b_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_){
_start:
{
size_t v_sz_boxed_3029_; size_t v_i_boxed_3030_; lean_object* v_res_3031_; 
v_sz_boxed_3029_ = lean_unbox_usize(v_sz_3018_);
lean_dec(v_sz_3018_);
v_i_boxed_3030_ = lean_unbox_usize(v_i_3019_);
lean_dec(v_i_3019_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__19(v___x_3015_, v_declName_3016_, v_as_3017_, v_sz_boxed_3029_, v_i_boxed_3030_, v_b_3020_, v___y_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_);
v_res_3031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3031_, 0, _res.v0);
}
lean_dec(v___y_3027_);
lean_dec_ref(v___y_3026_);
lean_dec(v___y_3025_);
lean_dec_ref(v___y_3024_);
lean_dec(v___y_3023_);
lean_dec_ref(v___y_3022_);
lean_dec_ref(v___y_3021_);
lean_dec_ref(v_as_3017_);
lean_dec_ref(v___x_3015_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg(lean_object* v_a_3032_, lean_object* v_x_3033_){
_start:
{
if (!lean_is_scalar(v_x_3033_))
{
lean_object* v_key_3035_; lean_object* v_value_3036_; lean_object* v_tail_3037_; uint8_t v___x_3038_; 
v_key_3035_ = lean_ctor_get(v_x_3033_, 0);
v_value_3036_ = lean_ctor_get(v_x_3033_, 1);
v_tail_3037_ = lean_ctor_get(v_x_3033_, 2);
v___x_3038_ = lean_name_eq(v_key_3035_, v_a_3032_);
if (v___x_3038_ == 0)
{
v_x_3033_ = v_tail_3037_;
goto _start;
}
else
{
lean_object* v___x_3040_; 
lean_inc(v_value_3036_);
v___x_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3040_, 0, v_value_3036_);
return v___x_3040_;
}
}
else
{
lean_object* v___x_3034_; 
v___x_3034_ = lean_box(0);
return v___x_3034_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg___boxed(lean_object* v_a_3041_, lean_object* v_x_3042_){
_start:
{
lean_object* v_res_3043_; 
v_res_3043_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg(v_a_3041_, v_x_3042_);
lean_dec(v_x_3042_);
lean_dec(v_a_3041_);
return v_res_3043_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg(lean_object* v_m_3044_, lean_object* v_a_3045_){
_start:
{
lean_object* v_buckets_3046_; lean_object* v___x_3047_; uint64_t v___y_3049_; 
v_buckets_3046_ = lean_ctor_get(v_m_3044_, 1);
v___x_3047_ = lean_array_get_size(v_buckets_3046_);
if (lean_obj_tag(v_a_3045_) == 0)
{
uint64_t v___x_3063_; 
v___x_3063_ = 1723ULL;
v___y_3049_ = v___x_3063_;
goto v___jp_3048_;
}
else
{
uint64_t v_hash_3064_; 
v_hash_3064_ = lean_ctor_get_uint64(v_a_3045_, sizeof(void*)*2);
v___y_3049_ = v_hash_3064_;
goto v___jp_3048_;
}
v___jp_3048_:
{
uint64_t v___x_3050_; uint64_t v___x_3051_; uint64_t v_fold_3052_; uint64_t v___x_3053_; uint64_t v___x_3054_; uint64_t v___x_3055_; size_t v___x_3056_; size_t v___x_3057_; size_t v___x_3058_; size_t v___x_3059_; size_t v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; 
v___x_3050_ = 32ULL;
v___x_3051_ = lean_uint64_shift_right(v___y_3049_, v___x_3050_);
v_fold_3052_ = lean_uint64_xor(v___y_3049_, v___x_3051_);
v___x_3053_ = 16ULL;
v___x_3054_ = lean_uint64_shift_right(v_fold_3052_, v___x_3053_);
v___x_3055_ = lean_uint64_xor(v_fold_3052_, v___x_3054_);
v___x_3056_ = lean_uint64_to_usize(v___x_3055_);
v___x_3057_ = lean_usize_of_nat(v___x_3047_);
v___x_3058_ = ((size_t)1ULL);
v___x_3059_ = lean_usize_sub(v___x_3057_, v___x_3058_);
v___x_3060_ = lean_usize_land(v___x_3056_, v___x_3059_);
v___x_3061_ = lean_array_uget_borrowed(v_buckets_3046_, v___x_3060_);
v___x_3062_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg(v_a_3045_, v___x_3061_);
return v___x_3062_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg___boxed(lean_object* v_m_3065_, lean_object* v_a_3066_){
_start:
{
lean_object* v_res_3067_; 
v_res_3067_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg(v_m_3065_, v_a_3066_);
lean_dec(v_a_3066_);
lean_dec_ref(v_m_3065_);
return v_res_3067_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__0(void){
_start:
{
lean_object* v___x_3068_; 
v___x_3068_ = l_Std_HashMap_instInhabited___redArg();
return v___x_3068_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__1(void){
_start:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3069_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__0);
v___x_3070_ = lean_thunk_pure(v___x_3069_);
return v___x_3070_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__2(void){
_start:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3071_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__1);
v___x_3072_ = lean_box(0);
v___x_3073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3073_, 0, v___x_3072_);
lean_ctor_set(v___x_3073_, 1, v___x_3071_);
return v___x_3073_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__3(void){
_start:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; 
v___x_3074_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__2);
v___x_3075_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3074_);
return v___x_3075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14(lean_object* v_declName_3078_, uint8_t v_isMeta_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_){
_start:
{
lean_object* v___x_3088_; lean_object* v_env_3092_; lean_object* v___y_3094_; lean_object* v___x_3101_; 
v___x_3088_ = lean_st_ref_get(v___y_3086_);
v_env_3092_ = lean_ctor_get(v___x_3088_, 0);
lean_inc_ref(v_env_3092_);
lean_dec(v___x_3088_);
v___x_3101_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3092_, v_declName_3078_);
if (!lean_is_scalar(v___x_3101_))
{
lean_object* v_val_3102_; lean_object* v___x_3103_; lean_object* v_modules_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; 
v_val_3102_ = lean_ctor_get(v___x_3101_, 0);
lean_inc(v_val_3102_);
lean_dec_ref_known(v___x_3101_, 1);
v___x_3103_ = l_Lean_Environment_header(v_env_3092_);
v_modules_3104_ = lean_ctor_get(v___x_3103_, 3);
lean_inc_ref(v_modules_3104_);
lean_dec_ref(v___x_3103_);
v___x_3105_ = lean_array_get_size(v_modules_3104_);
v___x_3106_ = lean_nat_dec_lt(v_val_3102_, v___x_3105_);
if (v___x_3106_ == 0)
{
lean_dec_ref(v_modules_3104_);
lean_dec(v_val_3102_);
lean_dec_ref(v_env_3092_);
lean_dec(v_declName_3078_);
goto v___jp_3089_;
}
else
{
lean_object* v___x_3107_; lean_object* v___x_3108_; uint8_t v___y_3110_; 
v___x_3107_ = lean_array_fget(v_modules_3104_, v_val_3102_);
lean_dec(v_val_3102_);
lean_dec_ref(v_modules_3104_);
v___x_3108_ = lean_st_ref_get(v___y_3086_);
if (v_isMeta_3079_ == 0)
{
lean_dec(v___x_3108_);
v___y_3110_ = v_isMeta_3079_;
goto v___jp_3109_;
}
else
{
lean_object* v_env_3128_; lean_object* v___x_3129_; uint8_t v___x_3130_; 
v_env_3128_ = lean_ctor_get(v___x_3108_, 0);
lean_inc_ref(v_env_3128_);
lean_dec(v___x_3108_);
v___x_3129_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3128_, v_declName_3078_);
lean_inc(v_declName_3078_);
v___x_3130_ = l_Lean_isMarkedMeta(v_env_3128_, v_declName_3078_, v___x_3129_);
lean_dec(v___x_3129_);
lean_dec_ref(v_env_3128_);
if (v___x_3130_ == 0)
{
v___y_3110_ = v_isMeta_3079_;
goto v___jp_3109_;
}
else
{
uint8_t v___x_3131_; 
v___x_3131_ = 0;
v___y_3110_ = v___x_3131_;
goto v___jp_3109_;
}
}
v___jp_3109_:
{
lean_object* v_toImport_3111_; lean_object* v_module_3112_; lean_object* v___y_3113_; uint8_t v___y_3114_; 
v_toImport_3111_ = lean_ctor_get(v___x_3107_, 0);
lean_inc_ref(v_toImport_3111_);
lean_dec(v___x_3107_);
v_module_3112_ = lean_ctor_get(v_toImport_3111_, 0);
lean_inc(v_module_3112_);
lean_dec_ref(v_toImport_3111_);
lean_inc(v_declName_3078_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18(v_module_3112_, v___y_3110_, v_declName_3078_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_);
v___y_3113_ = _res.v0;
v___y_3114_ = _res.v1;
}
if (v___y_3114_ == 0)
{
lean_object* v___x_3115_; lean_object* v_toEnvExtension_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; uint8_t v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v_state_3122_; lean_object* v_snd_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; 
lean_dec(v___y_3113_);
v___x_3115_ = l_Lean_indirectModUseExt;
v_toEnvExtension_3116_ = lean_ctor_get(v___x_3115_, 0);
v___x_3117_ = lean_box(1);
v___x_3118_ = lean_box(0);
v___x_3119_ = 0;
v___x_3120_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__3);
v___x_3121_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3120_, v_toEnvExtension_3116_, v_env_3092_, v___x_3117_, v___x_3118_, v___x_3119_);
v_state_3122_ = lean_ctor_get(v___x_3121_, 1);
lean_inc(v_state_3122_);
lean_dec(v___x_3121_);
v_snd_3123_ = lean_ctor_get(v_state_3122_, 1);
lean_inc(v_snd_3123_);
lean_dec(v_state_3122_);
v___x_3124_ = lean_thunk_get_own(v_snd_3123_);
lean_dec(v_snd_3123_);
v___x_3125_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg(v___x_3124_, v_declName_3078_);
lean_dec(v___x_3124_);
if (!lean_is_scalar(v___x_3125_))
{
lean_object* v_val_3127_; 
v_val_3127_ = lean_ctor_get(v___x_3125_, 0);
lean_inc(v_val_3127_);
lean_dec_ref_known(v___x_3125_, 1);
v___y_3094_ = v_val_3127_;
goto v___jp_3093_;
}
else
{
lean_object* v___x_3126_; 
v___x_3126_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___closed__4));
v___y_3094_ = v___x_3126_;
goto v___jp_3093_;
}
}
else
{
lean_dec_ref(v_env_3092_);
lean_dec(v_declName_3078_);
struct lean_results_1 _res = {v___y_3113_, v___y_3114_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_3092_);
lean_dec(v_declName_3078_);
goto v___jp_3089_;
}
v___jp_3089_:
{
lean_object* v___x_3090_; uint8_t v_tag_3091_; 
v___x_3090_ = lean_box(0);
v_tag_3091_ = 0;
struct lean_results_1 _res = {v___x_3090_, v_tag_3091_};
return _res;
}
v___jp_3093_:
{
lean_object* v___x_3095_; size_t v_sz_3096_; size_t v___x_3097_; lean_object* v___y_3098_; uint8_t v___y_3099_; 
v___x_3095_ = lean_box(0);
v_sz_3096_ = lean_array_size(v___y_3094_);
v___x_3097_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__19(v_env_3092_, v_declName_3078_, v___y_3094_, v_sz_3096_, v___x_3097_, v___x_3095_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_);
v___y_3098_ = _res.v0;
v___y_3099_ = _res.v1;
}
lean_dec_ref(v___y_3094_);
lean_dec_ref(v_env_3092_);
if (v___y_3099_ == 0)
{
uint8_t v_tag_3100_; 
lean_dec(v___y_3098_);
v_tag_3100_ = 0;
struct lean_results_1 _res = {v___x_3095_, v_tag_3100_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3098_, v___y_3099_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14___boxed(lean_object* v_declName_3132_, lean_object* v_isMeta_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_){
_start:
{
uint8_t v_isMeta_boxed_3142_; lean_object* v_res_3143_; 
v_isMeta_boxed_3142_ = lean_unbox(v_isMeta_3133_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14(v_declName_3132_, v_isMeta_boxed_3142_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
v_res_3143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3143_, 0, _res.v0);
}
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
lean_dec_ref(v___y_3134_);
return v_res_3143_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg(lean_object* v_as_x27_3144_, lean_object* v_b_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_){
_start:
{
if (!lean_is_scalar(v_as_x27_3144_))
{
lean_object* v_head_3155_; lean_object* v_tail_3156_; lean_object* v___x_3157_; uint8_t v___x_3158_; lean_object* v___y_3159_; uint8_t v___y_3160_; 
v_head_3155_ = lean_ctor_get(v_as_x27_3144_, 0);
v_tail_3156_ = lean_ctor_get(v_as_x27_3144_, 1);
v___x_3157_ = lean_box(0);
v___x_3158_ = 1;
lean_inc(v_head_3155_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14(v_head_3155_, v___x_3158_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_);
v___y_3159_ = _res.v0;
v___y_3160_ = _res.v1;
}
if (v___y_3160_ == 0)
{
lean_dec(v___y_3159_);
v_as_x27_3144_ = v_tail_3156_;
v_b_3145_ = v___x_3157_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3159_, v___y_3160_};
return _res;
}
}
else
{
uint8_t v_tag_3154_; 
v_tag_3154_ = 0;
struct lean_results_1 _res = {v_b_3145_, v_tag_3154_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg___boxed(lean_object* v_as_x27_3163_, lean_object* v_b_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_){
_start:
{
lean_object* v_res_3173_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg(v_as_x27_3163_, v_b_3164_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_);
v_res_3173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3173_, 0, _res.v0);
}
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec(v___y_3167_);
lean_dec_ref(v___y_3166_);
lean_dec_ref(v___y_3165_);
lean_dec(v_as_x27_3163_);
return v_res_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__5(lean_object* v_env_3174_, lean_object* v_currNamespace_3175_, lean_object* v_openDecls_3176_, lean_object* v_n_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_){
_start:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3180_ = l_Lean_ResolveName_resolveNamespace(v_env_3174_, v_currNamespace_3175_, v_openDecls_3176_, v_n_3177_);
v___x_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
lean_ctor_set(v___x_3181_, 1, v___y_3179_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__5___boxed(lean_object* v_env_3182_, lean_object* v_currNamespace_3183_, lean_object* v_openDecls_3184_, lean_object* v_n_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_){
_start:
{
lean_object* v_res_3188_; 
v_res_3188_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__5(v_env_3182_, v_currNamespace_3183_, v_openDecls_3184_, v_n_3185_, v___y_3186_, v___y_3187_);
lean_dec_ref(v___y_3186_);
lean_dec_ref(v_env_3182_);
return v_res_3188_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__16(lean_object* v_as_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_){
_start:
{
if (!lean_is_scalar(v_as_3189_))
{
lean_object* v_toCold_3200_; lean_object* v_options_3201_; uint8_t v_hasTrace_3202_; 
v_toCold_3200_ = lean_ctor_get(v___y_3195_, 0);
v_options_3201_ = lean_ctor_get(v_toCold_3200_, 2);
v_hasTrace_3202_ = lean_ctor_get_uint8(v_options_3201_, sizeof(void*)*1);
if (v_hasTrace_3202_ == 0)
{
lean_object* v_tail_3203_; 
v_tail_3203_ = lean_ctor_get(v_as_3189_, 1);
lean_inc(v_tail_3203_);
lean_dec_ref_known(v_as_3189_, 2);
v_as_3189_ = v_tail_3203_;
goto _start;
}
else
{
lean_object* v_head_3206_; lean_object* v_tail_3207_; lean_object* v_fst_3208_; lean_object* v_snd_3209_; lean_object* v_inheritedTraceOptions_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; uint8_t v___x_3213_; 
v_head_3206_ = lean_ctor_get(v_as_3189_, 0);
lean_inc(v_head_3206_);
v_tail_3207_ = lean_ctor_get(v_as_3189_, 1);
lean_inc(v_tail_3207_);
lean_dec_ref_known(v_as_3189_, 2);
v_fst_3208_ = lean_ctor_get(v_head_3206_, 0);
lean_inc_n(v_fst_3208_, 2);
v_snd_3209_ = lean_ctor_get(v_head_3206_, 1);
lean_inc(v_snd_3209_);
lean_dec(v_head_3206_);
v_inheritedTraceOptions_3210_ = lean_ctor_get(v_toCold_3200_, 11);
v___x_3211_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__20));
v___x_3212_ = l_Lean_Name_append(v___x_3211_, v_fst_3208_);
v___x_3213_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3210_, v_options_3201_, v___x_3212_);
lean_dec(v___x_3212_);
if (v___x_3213_ == 0)
{
lean_dec(v_snd_3209_);
lean_dec(v_fst_3208_);
v_as_3189_ = v_tail_3207_;
goto _start;
}
else
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___y_3218_; uint8_t v___y_3219_; 
v___x_3216_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3216_, 0, v_snd_3209_);
v___x_3217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3217_, 0, v___x_3216_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(v_fst_3208_, v___x_3217_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_);
v___y_3218_ = _res.v0;
v___y_3219_ = _res.v1;
}
if (v___y_3219_ == 0)
{
lean_dec(v___y_3218_);
v_as_3189_ = v_tail_3207_;
goto _start;
}
else
{
lean_dec(v_tail_3207_);
struct lean_results_1 _res = {v___y_3218_, v___y_3219_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3198_; uint8_t v_tag_3199_; 
v___x_3198_ = lean_box(0);
v_tag_3199_ = 0;
struct lean_results_1 _res = {v___x_3198_, v_tag_3199_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__16___boxed(lean_object* v_as_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_){
_start:
{
lean_object* v_res_3231_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__16(v_as_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
v_res_3231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3231_, 0, _res.v0);
}
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
lean_dec(v___y_3225_);
lean_dec_ref(v___y_3224_);
lean_dec_ref(v___y_3223_);
return v_res_3231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__3(lean_object* v_currNamespace_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v___x_3235_; 
v___x_3235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3235_, 0, v_currNamespace_3232_);
lean_ctor_set(v___x_3235_, 1, v___y_3234_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__3___boxed(lean_object* v_currNamespace_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_){
_start:
{
lean_object* v_res_3239_; 
v_res_3239_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__3(v_currNamespace_3236_, v___y_3237_, v___y_3238_);
lean_dec_ref(v___y_3237_);
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg(lean_object* v_x_3240_, lean_object* v___y_3241_){
_start:
{
if (lean_ptr_tag(v_x_3240_) == 0)
{
lean_object* v_a_3242_; lean_object* v___x_3243_; 
v_a_3242_ = lean_ctor_get(v_x_3240_, 0);
lean_inc(v_a_3242_);
v___x_3243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3243_, 0, v_a_3242_);
lean_ctor_set(v___x_3243_, 1, v___y_3241_);
return v___x_3243_;
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3245_; 
v_a_3244_ = lean_ctor_get(v_x_3240_, 0);
lean_inc(v_a_3244_);
v___x_3245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3245_, 0, v_a_3244_);
lean_ctor_set(v___x_3245_, 1, v___y_3241_);
return v___x_3245_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg___boxed(lean_object* v_x_3246_, lean_object* v___y_3247_){
_start:
{
lean_object* v_res_3248_; 
v_res_3248_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg(v_x_3246_, v___y_3247_);
lean_dec_ref(v_x_3246_);
return v_res_3248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__2(lean_object* v_env_3249_, lean_object* v_stx_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_3249_, v_stx_3250_, v___y_3251_, v___y_3252_);
if (lean_ptr_tag(v___x_3253_) == 0)
{
lean_object* v_a_3254_; 
v_a_3254_ = lean_ctor_get(v___x_3253_, 0);
lean_inc(v_a_3254_);
if (!lean_is_scalar(v_a_3254_))
{
lean_object* v_val_3265_; lean_object* v___x_3267_; uint8_t v_isShared_3268_; uint8_t v_isSharedCheck_3293_; 
v_val_3265_ = lean_ctor_get(v_a_3254_, 0);
v_isSharedCheck_3293_ = !lean_is_exclusive(v_a_3254_);
if (v_isSharedCheck_3293_ == 0)
{
v___x_3267_ = v_a_3254_;
v_isShared_3268_ = v_isSharedCheck_3293_;
goto v_resetjp_3266_;
}
else
{
lean_inc(v_val_3265_);
lean_dec(v_a_3254_);
v___x_3267_ = lean_box(0);
v_isShared_3268_ = v_isSharedCheck_3293_;
goto v_resetjp_3266_;
}
v_resetjp_3266_:
{
lean_object* v_snd_3269_; 
v_snd_3269_ = lean_ctor_get(v_val_3265_, 1);
lean_inc(v_snd_3269_);
lean_dec(v_val_3265_);
if (lean_obj_tag(v_snd_3269_) == 0)
{
lean_object* v_a_3270_; lean_object* v_a_3271_; lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3279_; 
lean_del_object(v___x_3267_);
v_a_3270_ = lean_ctor_get(v___x_3253_, 1);
lean_inc(v_a_3270_);
lean_dec_ref_known(v___x_3253_, 2);
v_a_3271_ = lean_ctor_get(v_snd_3269_, 0);
v_isSharedCheck_3279_ = !lean_is_exclusive(v_snd_3269_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3273_ = v_snd_3269_;
v_isShared_3274_ = v_isSharedCheck_3279_;
goto v_resetjp_3272_;
}
else
{
lean_inc(v_a_3271_);
lean_dec(v_snd_3269_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3279_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3276_; 
if (v_isShared_3274_ == 0)
{
v___x_3276_ = v___x_3273_;
goto v_reusejp_3275_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_a_3271_);
v___x_3276_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3275_;
}
v_reusejp_3275_:
{
lean_object* v___x_3277_; 
v___x_3277_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg(v___x_3276_, v_a_3270_);
lean_dec_ref(v___x_3276_);
return v___x_3277_;
}
}
}
else
{
lean_object* v_a_3280_; lean_object* v_a_3281_; lean_object* v___x_3283_; uint8_t v_isShared_3284_; uint8_t v_isSharedCheck_3292_; 
v_a_3280_ = lean_ctor_get(v___x_3253_, 1);
lean_inc(v_a_3280_);
lean_dec_ref_known(v___x_3253_, 2);
v_a_3281_ = lean_ctor_get(v_snd_3269_, 0);
v_isSharedCheck_3292_ = !lean_is_exclusive(v_snd_3269_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3283_ = v_snd_3269_;
v_isShared_3284_ = v_isSharedCheck_3292_;
goto v_resetjp_3282_;
}
else
{
lean_inc(v_a_3281_);
lean_dec(v_snd_3269_);
v___x_3283_ = lean_box(0);
v_isShared_3284_ = v_isSharedCheck_3292_;
goto v_resetjp_3282_;
}
v_resetjp_3282_:
{
lean_object* v___x_3286_; 
if (v_isShared_3268_ == 0)
{
lean_ctor_set(v___x_3267_, 0, v_a_3281_);
v___x_3286_ = v___x_3267_;
goto v_reusejp_3285_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v_a_3281_);
v___x_3286_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3285_;
}
v_reusejp_3285_:
{
lean_object* v___x_3288_; 
if (v_isShared_3284_ == 0)
{
lean_ctor_set(v___x_3283_, 0, v___x_3286_);
v___x_3288_ = v___x_3283_;
goto v_reusejp_3287_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v___x_3286_);
v___x_3288_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3287_;
}
v_reusejp_3287_:
{
lean_object* v___x_3289_; 
v___x_3289_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg(v___x_3288_, v_a_3280_);
lean_dec_ref(v___x_3288_);
return v___x_3289_;
}
}
}
}
}
}
else
{
lean_object* v_a_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3263_; 
v_a_3255_ = lean_ctor_get(v___x_3253_, 1);
v_isSharedCheck_3263_ = !lean_is_exclusive(v___x_3253_);
if (v_isSharedCheck_3263_ == 0)
{
lean_object* v_unused_3264_; 
v_unused_3264_ = lean_ctor_get(v___x_3253_, 0);
lean_dec(v_unused_3264_);
v___x_3257_ = v___x_3253_;
v_isShared_3258_ = v_isSharedCheck_3263_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_a_3255_);
lean_dec(v___x_3253_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3263_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3259_; lean_object* v___x_3261_; 
v___x_3259_ = lean_box(0);
if (v_isShared_3258_ == 0)
{
lean_ctor_set(v___x_3257_, 0, v___x_3259_);
v___x_3261_ = v___x_3257_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v___x_3259_);
lean_ctor_set(v_reuseFailAlloc_3262_, 1, v_a_3255_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
}
}
else
{
lean_object* v_a_3294_; lean_object* v_a_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3302_; 
v_a_3294_ = lean_ctor_get(v___x_3253_, 0);
v_a_3295_ = lean_ctor_get(v___x_3253_, 1);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___x_3253_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3297_ = v___x_3253_;
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_a_3295_);
lean_inc(v_a_3294_);
lean_dec(v___x_3253_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_a_3294_);
lean_ctor_set(v_reuseFailAlloc_3301_, 1, v_a_3295_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__2___boxed(lean_object* v_env_3303_, lean_object* v_stx_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_){
_start:
{
lean_object* v_res_3307_; 
v_res_3307_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__2(v_env_3303_, v_stx_3304_, v___y_3305_, v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec_ref(v_env_3303_);
return v_res_3307_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0(lean_object* v_env_3308_, lean_object* v_nm_3309_){
_start:
{
uint8_t v___x_3310_; uint8_t v___x_3311_; 
v___x_3310_ = 1;
v___x_3311_ = l_Lean_Environment_contains(v_env_3308_, v_nm_3309_, v___x_3310_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0___boxed(lean_object* v_env_3312_, lean_object* v_nm_3313_){
_start:
{
uint8_t v_res_3314_; lean_object* v_r_3315_; 
v_res_3314_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0(v_env_3312_, v_nm_3313_);
lean_dec(v_nm_3313_);
lean_dec_ref(v_env_3312_);
v_r_3315_ = lean_box(v_res_3314_);
return v_r_3315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__1(lean_object* v_env_3316_, lean_object* v_declName_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_){
_start:
{
uint8_t v___x_3320_; lean_object* v_env_3321_; uint8_t v___x_3322_; 
v___x_3320_ = 0;
v_env_3321_ = l_Lean_Environment_setExporting(v_env_3316_, v___x_3320_);
v___x_3322_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0(v_env_3321_, v_declName_3317_);
if (v___x_3322_ == 0)
{
lean_object* v___x_3323_; uint8_t v___x_3324_; 
lean_inc(v_declName_3317_);
v___x_3323_ = l_Lean_mkPrivateName(v_env_3321_, v_declName_3317_);
v___x_3324_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0(v_env_3321_, v___x_3323_);
lean_dec(v___x_3323_);
if (v___x_3324_ == 0)
{
lean_object* v___x_3325_; 
v___x_3325_ = l_Lean_privateToUserName_x3f(v_declName_3317_);
if (!lean_is_scalar(v___x_3325_))
{
lean_object* v_val_3328_; uint8_t v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; 
v_val_3328_ = lean_ctor_get(v___x_3325_, 0);
lean_inc(v_val_3328_);
lean_dec_ref_known(v___x_3325_, 1);
v___x_3329_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__0(v_env_3321_, v_val_3328_);
lean_dec(v_val_3328_);
lean_dec_ref(v_env_3321_);
v___x_3330_ = lean_box(v___x_3329_);
v___x_3331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3331_, 0, v___x_3330_);
lean_ctor_set(v___x_3331_, 1, v___y_3319_);
return v___x_3331_;
}
else
{
lean_object* v___x_3326_; lean_object* v___x_3327_; 
lean_dec_ref(v_env_3321_);
v___x_3326_ = lean_box(v___x_3324_);
v___x_3327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3327_, 0, v___x_3326_);
lean_ctor_set(v___x_3327_, 1, v___y_3319_);
return v___x_3327_;
}
}
else
{
lean_object* v___x_3332_; lean_object* v___x_3333_; 
lean_dec_ref(v_env_3321_);
lean_dec(v_declName_3317_);
v___x_3332_ = lean_box(v___x_3324_);
v___x_3333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3333_, 0, v___x_3332_);
lean_ctor_set(v___x_3333_, 1, v___y_3319_);
return v___x_3333_;
}
}
else
{
lean_object* v___x_3334_; lean_object* v___x_3335_; 
lean_dec_ref(v_env_3321_);
lean_dec(v_declName_3317_);
v___x_3334_ = lean_box(v___x_3322_);
v___x_3335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3335_, 0, v___x_3334_);
lean_ctor_set(v___x_3335_, 1, v___y_3319_);
return v___x_3335_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__1___boxed(lean_object* v_env_3336_, lean_object* v_declName_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_){
_start:
{
lean_object* v_res_3340_; 
v_res_3340_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__1(v_env_3336_, v_declName_3337_, v___y_3338_, v___y_3339_);
lean_dec_ref(v___y_3338_);
return v_res_3340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__4(lean_object* v_env_3341_, lean_object* v___x_3342_, lean_object* v_currNamespace_3343_, lean_object* v_openDecls_3344_, lean_object* v_n_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_){
_start:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; 
v___x_3348_ = l_Lean_ResolveName_resolveGlobalName(v_env_3341_, v___x_3342_, v_currNamespace_3343_, v_openDecls_3344_, v_n_3345_);
v___x_3349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3348_);
lean_ctor_set(v___x_3349_, 1, v___y_3347_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__4___boxed(lean_object* v_env_3350_, lean_object* v___x_3351_, lean_object* v_currNamespace_3352_, lean_object* v_openDecls_3353_, lean_object* v_n_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
lean_object* v_res_3357_; 
v_res_3357_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__4(v_env_3350_, v___x_3351_, v_currNamespace_3352_, v_openDecls_3353_, v_n_3354_, v___y_3355_, v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec_ref(v___x_3351_);
lean_dec_ref(v_env_3350_);
return v_res_3357_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__3(void){
_start:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; 
v___x_3363_ = l_Lean_maxRecDepthErrorMessage;
v___x_3364_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3364_, 0, v___x_3363_);
return v___x_3364_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__4(void){
_start:
{
lean_object* v___x_3365_; lean_object* v___x_3366_; 
v___x_3365_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__3);
v___x_3366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3366_, 0, v___x_3365_);
return v___x_3366_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__5(void){
_start:
{
lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3367_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__4);
v___x_3368_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__2));
v___x_3369_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3369_, 0, v___x_3368_);
lean_ctor_set(v___x_3369_, 1, v___x_3367_);
return v___x_3369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg(lean_object* v_ref_3370_){
_start:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; uint8_t v_tag_3374_; 
v___x_3372_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___closed__5);
v___x_3373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3373_, 0, v_ref_3370_);
lean_ctor_set(v___x_3373_, 1, v___x_3372_);
v_tag_3374_ = 1;
struct lean_results_1 _res = {v___x_3373_, v_tag_3374_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg___boxed(lean_object* v_ref_3375_, lean_object* v___y_3376_){
_start:
{
lean_object* v_res_3377_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg(v_ref_3375_);
v_res_3377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3377_, 0, _res.v0);
}
return v_res_3377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg(lean_object* v_x_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_){
_start:
{
lean_object* v___x_3388_; lean_object* v_toCold_3389_; lean_object* v_env_3390_; lean_object* v_currRecDepth_3391_; lean_object* v_ref_3392_; lean_object* v_maxRecDepth_3393_; lean_object* v_currNamespace_3394_; lean_object* v_openDecls_3395_; lean_object* v_quotContext_3396_; lean_object* v_currMacroScope_3397_; lean_object* v___f_3398_; lean_object* v___f_3399_; lean_object* v___x_3400_; lean_object* v___f_3401_; lean_object* v___f_3402_; lean_object* v___f_3403_; lean_object* v_methods_3404_; lean_object* v___x_3405_; lean_object* v_nextMacroScope_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; 
v___x_3388_ = lean_st_ref_get(v___y_3386_);
v_toCold_3389_ = lean_ctor_get(v___y_3385_, 0);
v_env_3390_ = lean_ctor_get(v___x_3388_, 0);
lean_inc_ref_n(v_env_3390_, 4);
lean_dec(v___x_3388_);
v_currRecDepth_3391_ = lean_ctor_get(v___y_3385_, 1);
v_ref_3392_ = lean_ctor_get(v___y_3385_, 2);
v_maxRecDepth_3393_ = lean_ctor_get(v_toCold_3389_, 3);
v_currNamespace_3394_ = lean_ctor_get(v_toCold_3389_, 4);
v_openDecls_3395_ = lean_ctor_get(v_toCold_3389_, 5);
v_quotContext_3396_ = lean_ctor_get(v_toCold_3389_, 8);
v_currMacroScope_3397_ = lean_ctor_get(v_toCold_3389_, 9);
v___f_3398_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_3398_, 0, v_env_3390_);
v___f_3399_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_3399_, 0, v_env_3390_);
v___x_3400_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3385_);
lean_inc_n(v_currNamespace_3394_, 3);
v___f_3401_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_3401_, 0, v_currNamespace_3394_);
lean_inc_n(v_openDecls_3395_, 2);
v___f_3402_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_3402_, 0, v_env_3390_);
lean_closure_set(v___f_3402_, 1, v___x_3400_);
lean_closure_set(v___f_3402_, 2, v_currNamespace_3394_);
lean_closure_set(v___f_3402_, 3, v_openDecls_3395_);
v___f_3403_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_3403_, 0, v_env_3390_);
lean_closure_set(v___f_3403_, 1, v_currNamespace_3394_);
lean_closure_set(v___f_3403_, 2, v_openDecls_3395_);
v_methods_3404_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_3404_, 0, v___f_3399_);
lean_ctor_set(v_methods_3404_, 1, v___f_3401_);
lean_ctor_set(v_methods_3404_, 2, v___f_3398_);
lean_ctor_set(v_methods_3404_, 3, v___f_3403_);
lean_ctor_set(v_methods_3404_, 4, v___f_3402_);
v___x_3405_ = lean_st_ref_get(v___y_3386_);
v_nextMacroScope_3406_ = lean_ctor_get(v___x_3405_, 1);
lean_inc(v_nextMacroScope_3406_);
lean_dec(v___x_3405_);
lean_inc(v_ref_3392_);
lean_inc(v_maxRecDepth_3393_);
lean_inc(v_currRecDepth_3391_);
lean_inc(v_currMacroScope_3397_);
lean_inc(v_quotContext_3396_);
v___x_3407_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3407_, 0, v_methods_3404_);
lean_ctor_set(v___x_3407_, 1, v_quotContext_3396_);
lean_ctor_set(v___x_3407_, 2, v_currMacroScope_3397_);
lean_ctor_set(v___x_3407_, 3, v_currRecDepth_3391_);
lean_ctor_set(v___x_3407_, 4, v_maxRecDepth_3393_);
lean_ctor_set(v___x_3407_, 5, v_ref_3392_);
v___x_3408_ = lean_box(0);
v___x_3409_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3409_, 0, v_nextMacroScope_3406_);
lean_ctor_set(v___x_3409_, 1, v___x_3408_);
lean_ctor_set(v___x_3409_, 2, v___x_3408_);
v___x_3410_ = lean_apply_2(v_x_3379_, v___x_3407_, v___x_3409_);
if (lean_ptr_tag(v___x_3410_) == 0)
{
lean_object* v_a_3411_; lean_object* v_a_3412_; lean_object* v_macroScope_3413_; lean_object* v_traceMsgs_3414_; lean_object* v_expandedMacroDecls_3415_; lean_object* v___x_3416_; lean_object* v___y_3417_; uint8_t v___y_3418_; 
v_a_3411_ = lean_ctor_get(v___x_3410_, 1);
lean_inc(v_a_3411_);
v_a_3412_ = lean_ctor_get(v___x_3410_, 0);
lean_inc(v_a_3412_);
lean_dec_ref_known(v___x_3410_, 2);
v_macroScope_3413_ = lean_ctor_get(v_a_3411_, 0);
lean_inc(v_macroScope_3413_);
v_traceMsgs_3414_ = lean_ctor_get(v_a_3411_, 1);
lean_inc(v_traceMsgs_3414_);
v_expandedMacroDecls_3415_ = lean_ctor_get(v_a_3411_, 2);
lean_inc(v_expandedMacroDecls_3415_);
lean_dec(v_a_3411_);
v___x_3416_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg(v_expandedMacroDecls_3415_, v___x_3416_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_);
v___y_3417_ = _res.v0;
v___y_3418_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_3415_);
if (v___y_3418_ == 0)
{
lean_object* v___x_3419_; lean_object* v_env_3420_; lean_object* v_ngen_3421_; lean_object* v_auxDeclNGen_3422_; lean_object* v_traceState_3423_; lean_object* v_cache_3424_; lean_object* v_recordedDeps_3425_; lean_object* v_messages_3426_; lean_object* v_infoState_3427_; lean_object* v_snapshotTasks_3428_; lean_object* v___x_3430_; uint8_t v_isShared_3431_; uint8_t v_isSharedCheck_3441_; 
lean_dec(v___y_3417_);
v___x_3419_ = lean_st_ref_take(v___y_3386_);
v_env_3420_ = lean_ctor_get(v___x_3419_, 0);
v_ngen_3421_ = lean_ctor_get(v___x_3419_, 2);
v_auxDeclNGen_3422_ = lean_ctor_get(v___x_3419_, 3);
v_traceState_3423_ = lean_ctor_get(v___x_3419_, 4);
v_cache_3424_ = lean_ctor_get(v___x_3419_, 5);
v_recordedDeps_3425_ = lean_ctor_get(v___x_3419_, 6);
v_messages_3426_ = lean_ctor_get(v___x_3419_, 7);
v_infoState_3427_ = lean_ctor_get(v___x_3419_, 8);
v_snapshotTasks_3428_ = lean_ctor_get(v___x_3419_, 9);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3419_);
if (v_isSharedCheck_3441_ == 0)
{
lean_object* v_unused_3442_; 
v_unused_3442_ = lean_ctor_get(v___x_3419_, 1);
lean_dec(v_unused_3442_);
v___x_3430_ = v___x_3419_;
v_isShared_3431_ = v_isSharedCheck_3441_;
goto v_resetjp_3429_;
}
else
{
lean_inc(v_snapshotTasks_3428_);
lean_inc(v_infoState_3427_);
lean_inc(v_messages_3426_);
lean_inc(v_recordedDeps_3425_);
lean_inc(v_cache_3424_);
lean_inc(v_traceState_3423_);
lean_inc(v_auxDeclNGen_3422_);
lean_inc(v_ngen_3421_);
lean_inc(v_env_3420_);
lean_dec(v___x_3419_);
v___x_3430_ = lean_box(0);
v_isShared_3431_ = v_isSharedCheck_3441_;
goto v_resetjp_3429_;
}
v_resetjp_3429_:
{
lean_object* v___x_3433_; 
if (v_isShared_3431_ == 0)
{
lean_ctor_set(v___x_3430_, 1, v_macroScope_3413_);
v___x_3433_ = v___x_3430_;
goto v_reusejp_3432_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v_env_3420_);
lean_ctor_set(v_reuseFailAlloc_3440_, 1, v_macroScope_3413_);
lean_ctor_set(v_reuseFailAlloc_3440_, 2, v_ngen_3421_);
lean_ctor_set(v_reuseFailAlloc_3440_, 3, v_auxDeclNGen_3422_);
lean_ctor_set(v_reuseFailAlloc_3440_, 4, v_traceState_3423_);
lean_ctor_set(v_reuseFailAlloc_3440_, 5, v_cache_3424_);
lean_ctor_set(v_reuseFailAlloc_3440_, 6, v_recordedDeps_3425_);
lean_ctor_set(v_reuseFailAlloc_3440_, 7, v_messages_3426_);
lean_ctor_set(v_reuseFailAlloc_3440_, 8, v_infoState_3427_);
lean_ctor_set(v_reuseFailAlloc_3440_, 9, v_snapshotTasks_3428_);
v___x_3433_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3432_;
}
v_reusejp_3432_:
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___y_3436_; uint8_t v___y_3437_; 
v___x_3434_ = lean_st_ref_put(v___y_3386_, v___x_3433_);
v___x_3435_ = l_List_reverse___redArg(v_traceMsgs_3414_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__16(v___x_3435_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_);
v___y_3436_ = _res.v0;
v___y_3437_ = _res.v1;
}
if (v___y_3437_ == 0)
{
uint8_t v_tag_3438_; 
lean_dec(v___y_3436_);
v_tag_3438_ = 0;
struct lean_results_1 _res = {v_a_3412_, v_tag_3438_};
return _res;
}
else
{
uint8_t v_tag_3439_; 
lean_dec(v_a_3412_);
v_tag_3439_ = 1;
struct lean_results_1 _res = {v___y_3436_, v_tag_3439_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3443_; 
lean_dec(v_traceMsgs_3414_);
lean_dec(v_macroScope_3413_);
lean_dec(v_a_3412_);
v_tag_3443_ = 1;
struct lean_results_1 _res = {v___y_3417_, v_tag_3443_};
return _res;
}
}
else
{
lean_object* v_a_3444_; 
v_a_3444_ = lean_ctor_get(v___x_3410_, 0);
lean_inc(v_a_3444_);
lean_dec_ref_known(v___x_3410_, 2);
if (!lean_is_scalar(v_a_3444_))
{
lean_object* v_a_3445_; lean_object* v_a_3446_; lean_object* v___x_3447_; uint8_t v___x_3448_; 
v_a_3445_ = lean_ctor_get(v_a_3444_, 0);
lean_inc(v_a_3445_);
v_a_3446_ = lean_ctor_get(v_a_3444_, 1);
lean_inc_ref(v_a_3446_);
lean_dec_ref_known(v_a_3444_, 2);
v___x_3447_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___closed__0));
v___x_3448_ = lean_string_dec_eq(v_a_3446_, v___x_3447_);
if (v___x_3448_ == 0)
{
lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___y_3451_; uint8_t v___y_3452_; 
v___x_3449_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3449_, 0, v_a_3446_);
v___x_3450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3450_, 0, v___x_3449_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(v_a_3445_, v___x_3450_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_);
v___y_3451_ = _res.v0;
v___y_3452_ = _res.v1;
}
lean_dec(v_a_3445_);
struct lean_results_1 _res = {v___y_3451_, v___y_3452_};
return _res;
}
else
{
lean_dec_ref(v_a_3446_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg(v_a_3445_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg___boxed(lean_object* v_x_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_){
_start:
{
lean_object* v_res_3466_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg(v_x_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_);
v_res_3466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3466_, 0, _res.v0);
}
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3463_);
lean_dec(v___y_3462_);
lean_dec_ref(v___y_3461_);
lean_dec(v___y_3460_);
lean_dec_ref(v___y_3459_);
lean_dec_ref(v___y_3458_);
return v_res_3466_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___lam__0(lean_object* v___x_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_){
_start:
{
lean_object* v_toCold_3471_; lean_object* v_quotContext_3472_; lean_object* v_currMacroScope_3473_; lean_object* v___x_3474_; uint8_t v_tag_3475_; 
v_toCold_3471_ = lean_ctor_get(v___y_3468_, 0);
lean_inc_ref(v_toCold_3471_);
lean_dec_ref(v___y_3468_);
v_quotContext_3472_ = lean_ctor_get(v_toCold_3471_, 8);
lean_inc(v_quotContext_3472_);
v_currMacroScope_3473_ = lean_ctor_get(v_toCold_3471_, 9);
lean_inc(v_currMacroScope_3473_);
lean_dec_ref(v_toCold_3471_);
v___x_3474_ = l_Lean_addMacroScope(v_quotContext_3472_, v___x_3467_, v_currMacroScope_3473_);
v_tag_3475_ = 0;
struct lean_results_1 _res = {v___x_3474_, v_tag_3475_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___lam__0___boxed(lean_object* v___x_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
lean_object* v_res_3480_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___lam__0(v___x_3476_, v___y_3477_, v___y_3478_);
v_res_3480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3480_, 0, _res.v0);
}
lean_dec(v___y_3478_);
return v_res_3480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg(lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v___f_3489_; 
v___f_3489_ = ((lean_object*)(l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___closed__2));
return l_Lean_Core_withFreshMacroScope___redArg(v___f_3489_, v___y_3486_, v___y_3487_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg___boxed(lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
lean_object* v_res_3495_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg(v___y_3492_, v___y_3493_);
v_res_3495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3495_, 0, _res.v0);
}
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
return v_res_3495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7(lean_object* v_ref_3496_, uint8_t v_canonical_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_){
_start:
{
lean_object* v___y_3506_; uint8_t v___y_3507_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg(v___y_3503_, v___y_3504_);
v___y_3506_ = _res.v0;
v___y_3507_ = _res.v1;
}
if (v___y_3507_ == 0)
{
lean_object* v___x_3508_; uint8_t v_tag_3509_; 
v___x_3508_ = l_Lean_mkIdentFrom(v_ref_3496_, v___y_3506_, v_canonical_3497_);
v_tag_3509_ = 0;
struct lean_results_1 _res = {v___x_3508_, v_tag_3509_};
return _res;
}
else
{
uint8_t v_tag_3510_; 
v_tag_3510_ = 1;
struct lean_results_1 _res = {v___y_3506_, v_tag_3510_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7___boxed(lean_object* v_ref_3511_, lean_object* v_canonical_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_){
_start:
{
uint8_t v_canonical_boxed_3521_; lean_object* v_res_3522_; 
v_canonical_boxed_3521_ = lean_unbox(v_canonical_3512_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7(v_ref_3511_, v_canonical_boxed_3521_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_);
v_res_3522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3522_, 0, _res.v0);
}
lean_dec(v___y_3519_);
lean_dec_ref(v___y_3518_);
lean_dec(v___y_3517_);
lean_dec_ref(v___y_3516_);
lean_dec(v___y_3515_);
lean_dec_ref(v___y_3514_);
lean_dec_ref(v___y_3513_);
lean_dec(v_ref_3511_);
return v_res_3522_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__1(void){
_start:
{
lean_object* v___x_3524_; lean_object* v___x_3525_; 
v___x_3524_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___closed__0));
v___x_3525_ = l_Lean_stringToMessageData(v___x_3524_);
return v___x_3525_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__4(void){
_start:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3531_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___closed__3));
v___x_3532_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__20));
v___x_3533_ = l_Lean_Name_append(v___x_3532_, v___x_3531_);
return v___x_3533_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__6(void){
_start:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3535_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___closed__5));
v___x_3536_ = l_Lean_stringToMessageData(v___x_3535_);
return v___x_3536_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__8(void){
_start:
{
lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3538_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___closed__7));
v___x_3539_ = l_Lean_stringToMessageData(v___x_3538_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetOrReassign___boxed(lean_object* v_config_3546_, lean_object* v_letOrReassign_3547_, lean_object* v_decl_3548_, lean_object* v_tk_3549_, lean_object* v_dec_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_){
_start:
{
lean_object* v_res_3559_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetOrReassign(v_config_3546_, v_letOrReassign_3547_, v_decl_3548_, v_tk_3549_, v_dec_3550_, v_a_3551_, v_a_3552_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_);
v_res_3559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3559_, 0, _res.v0);
}
lean_dec(v_a_3557_);
lean_dec_ref(v_a_3556_);
lean_dec(v_a_3555_);
lean_dec_ref(v_a_3554_);
lean_dec(v_a_3553_);
lean_dec_ref(v_a_3552_);
lean_dec_ref(v_a_3551_);
return v_res_3559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetOrReassign(lean_object* v_config_3560_, lean_object* v_letOrReassign_3561_, lean_object* v_decl_3562_, lean_object* v_tk_3563_, lean_object* v_dec_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_){
_start:
{
lean_object* v___y_3573_; uint8_t v___y_3574_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo(v_config_3560_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_);
v___y_3573_ = _res.v0;
v___y_3574_ = _res.v1;
}
if (v___y_3574_ == 0)
{
lean_object* v___y_3575_; uint8_t v___y_3576_; 
lean_dec(v___y_3573_);
lean_inc(v_decl_3562_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_getLetDeclVars(v_decl_3562_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_);
v___y_3575_ = _res.v0;
v___y_3576_ = _res.v1;
}
if (v___y_3576_ == 0)
{
lean_object* v___y_3577_; uint8_t v___y_3578_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_LetOrReassign_checkMutVars(v_letOrReassign_3561_, v___y_3575_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_);
v___y_3577_ = _res.v0;
v___y_3578_ = _res.v1;
}
if (v___y_3578_ == 0)
{
lean_object* v___y_3579_; uint8_t v___y_3580_; 
lean_dec(v___y_3577_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_DoElemCont_ensureUnitAt(v_dec_3564_, v_tk_3563_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_);
v___y_3579_ = _res.v0;
v___y_3580_ = _res.v1;
}
if (v___y_3580_ == 0)
{
lean_object* v___y_3582_; lean_object* v___y_3583_; lean_object* v___y_3584_; lean_object* v___y_3585_; uint8_t v___y_3586_; uint8_t v___y_3587_; lean_object* v___y_3588_; lean_object* v___y_3589_; lean_object* v___y_3590_; lean_object* v_rhs_3591_; lean_object* v___y_3592_; lean_object* v___y_3593_; lean_object* v___y_3594_; lean_object* v___y_3595_; lean_object* v___y_3596_; lean_object* v___y_3597_; lean_object* v___y_3598_; lean_object* v___y_3611_; lean_object* v___y_3612_; uint8_t v___y_3613_; uint8_t v___y_3614_; lean_object* v___y_3615_; lean_object* v___y_3616_; lean_object* v___y_3617_; lean_object* v___y_3618_; lean_object* v___y_3619_; lean_object* v___y_3620_; lean_object* v___y_3621_; uint8_t v___y_3622_; lean_object* v___y_3623_; lean_object* v_xType_x3f_3624_; lean_object* v___y_3625_; lean_object* v___y_3626_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; uint8_t v___y_3680_; uint8_t v___y_3681_; lean_object* v___y_3682_; lean_object* v___y_3683_; lean_object* v___y_3684_; lean_object* v___y_3685_; uint8_t v___y_3686_; uint8_t v___y_3687_; lean_object* v___y_3688_; lean_object* v___y_3689_; lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3695_; lean_object* v___y_3696_; lean_object* v___y_3697_; uint8_t v___y_3698_; lean_object* v___y_3747_; uint8_t v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; uint8_t v___y_3752_; uint8_t v___y_3753_; uint8_t v___y_3754_; lean_object* v_id_3755_; lean_object* v___y_3756_; lean_object* v___y_3757_; lean_object* v___y_3758_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v_decl_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3848_; uint8_t v___y_3849_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_isErased___redArg(v_letOrReassign_3561_, v___y_3575_, v_a_3565_);
v___y_3848_ = _res.v0;
v___y_3849_ = _res.v1;
}
if (v___y_3849_ == 0)
{
lean_object* v___y_3850_; uint8_t v___y_3851_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment(v_letOrReassign_3561_, v_decl_3562_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_);
v___y_3850_ = _res.v0;
v___y_3851_ = _res.v1;
}
if (v___y_3851_ == 0)
{
uint8_t v___x_3852_; 
v___x_3852_ = lean_unbox(v___y_3848_);
lean_dec(v___y_3848_);
if (v___x_3852_ == 0)
{
v_decl_3774_ = v___y_3850_;
v___y_3775_ = v_a_3565_;
v___y_3776_ = v_a_3566_;
v___y_3777_ = v_a_3567_;
v___y_3778_ = v_a_3568_;
v___y_3779_ = v_a_3569_;
v___y_3780_ = v_a_3570_;
v___y_3781_ = v_a_3571_;
goto v___jp_3773_;
}
else
{
lean_object* v___y_3853_; uint8_t v___y_3854_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl(v___y_3850_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_);
v___y_3853_ = _res.v0;
v___y_3854_ = _res.v1;
}
if (v___y_3854_ == 0)
{
v_decl_3774_ = v___y_3853_;
v___y_3775_ = v_a_3565_;
v___y_3776_ = v_a_3566_;
v___y_3777_ = v_a_3567_;
v___y_3778_ = v_a_3568_;
v___y_3779_ = v_a_3569_;
v___y_3780_ = v_a_3570_;
v___y_3781_ = v_a_3571_;
goto v___jp_3773_;
}
else
{
uint8_t v_tag_3855_; 
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_tk_3563_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3855_ = 1;
struct lean_results_1 _res = {v___y_3853_, v_tag_3855_};
return _res;
}
}
}
else
{
uint8_t v_tag_3856_; 
lean_dec(v___y_3848_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_tk_3563_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3856_ = 1;
struct lean_results_1 _res = {v___y_3850_, v_tag_3856_};
return _res;
}
}
else
{
uint8_t v_tag_3857_; 
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_tk_3563_);
lean_dec(v_decl_3562_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3857_ = 1;
struct lean_results_1 _res = {v___y_3848_, v_tag_3857_};
return _res;
}
v___jp_3581_:
{
lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___f_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3599_ = lean_box(v___y_3587_);
v___x_3600_ = lean_box(v___y_3586_);
lean_inc_ref(v___y_3589_);
lean_inc_ref(v___y_3583_);
lean_inc_ref(v___y_3582_);
v___f_3601_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___boxed), 19, 10);
lean_closure_set(v___f_3601_, 0, v_rhs_3591_);
lean_closure_set(v___f_3601_, 1, v___x_3599_);
lean_closure_set(v___f_3601_, 2, v_config_3560_);
lean_closure_set(v___f_3601_, 3, v___y_3588_);
lean_closure_set(v___f_3601_, 4, v___x_3600_);
lean_closure_set(v___f_3601_, 5, v___y_3582_);
lean_closure_set(v___f_3601_, 6, v___y_3583_);
lean_closure_set(v___f_3601_, 7, v___y_3589_);
lean_closure_set(v___f_3601_, 8, v___y_3585_);
lean_closure_set(v___f_3601_, 9, v___y_3584_);
v___x_3602_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_3602_, 0, v___y_3579_);
v___x_3603_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabWithReassignments___boxed), 11, 3);
lean_closure_set(v___x_3603_, 0, v_letOrReassign_3561_);
lean_closure_set(v___x_3603_, 1, v___y_3575_);
lean_closure_set(v___x_3603_, 2, v___x_3602_);
v___x_3604_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___closed__1, &l_Lean_Elab_Do_elabDoLetOrReassign___closed__1_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__1);
v___x_3605_ = l_Lean_MessageData_ofSyntax(v___y_3590_);
v___x_3606_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3606_, 0, v___x_3604_);
lean_ctor_set(v___x_3606_, 1, v___x_3605_);
v___x_3607_ = lean_box(0);
return l_Lean_Elab_Do_doElabToSyntax___redArg(v___x_3606_, v___x_3603_, v___f_3601_, v___x_3607_, v___y_3592_, v___y_3593_, v___y_3594_, v___y_3595_, v___y_3596_, v___y_3597_, v___y_3598_);
}
v___jp_3610_:
{
lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3632_ = lean_unsigned_to_nat(4u);
v___x_3633_ = l_Lean_Syntax_getArg(v___y_3621_, v___x_3632_);
lean_dec(v___y_3621_);
if (!lean_is_scalar(v_xType_x3f_3624_))
{
lean_object* v_toCold_3634_; lean_object* v_val_3635_; lean_object* v___x_3637_; uint8_t v_isShared_3638_; uint8_t v_isSharedCheck_3678_; 
v_toCold_3634_ = lean_ctor_get(v___y_3630_, 0);
v_val_3635_ = lean_ctor_get(v_xType_x3f_3624_, 0);
v_isSharedCheck_3678_ = !lean_is_exclusive(v_xType_x3f_3624_);
if (v_isSharedCheck_3678_ == 0)
{
v___x_3637_ = v_xType_x3f_3624_;
v_isShared_3638_ = v_isSharedCheck_3678_;
goto v_resetjp_3636_;
}
else
{
lean_inc(v_val_3635_);
lean_dec(v_xType_x3f_3624_);
v___x_3637_ = lean_box(0);
v_isShared_3638_ = v_isSharedCheck_3678_;
goto v_resetjp_3636_;
}
v_resetjp_3636_:
{
lean_object* v_ref_3639_; lean_object* v_quotContext_3640_; lean_object* v_currMacroScope_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3657_; 
v_ref_3639_ = lean_ctor_get(v___y_3630_, 2);
v_quotContext_3640_ = lean_ctor_get(v_toCold_3634_, 8);
v_currMacroScope_3641_ = lean_ctor_get(v_toCold_3634_, 9);
v___x_3642_ = l_Lean_SourceInfo_fromRef(v_ref_3639_, v___y_3622_);
v___x_3643_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__15));
lean_inc_ref_n(v___y_3623_, 2);
lean_inc_ref_n(v___y_3620_, 2);
lean_inc_ref_n(v___y_3619_, 3);
v___x_3644_ = l_Lean_Name_mkStr4(v___y_3619_, v___y_3620_, v___y_3623_, v___x_3643_);
v___x_3645_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__17));
v___x_3646_ = l_Lean_Name_mkStr4(v___y_3619_, v___y_3620_, v___y_3623_, v___x_3645_);
v___x_3647_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__19));
lean_inc(v___x_3642_);
v___x_3648_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3648_, 0, v___x_3642_);
lean_ctor_set(v___x_3648_, 1, v___x_3647_);
v___x_3649_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__21));
v___x_3650_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__23);
v___x_3651_ = lean_box(0);
lean_inc(v_currMacroScope_3641_);
lean_inc(v_quotContext_3640_);
v___x_3652_ = l_Lean_addMacroScope(v_quotContext_3640_, v___x_3651_, v_currMacroScope_3641_);
v___x_3653_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__24));
v___x_3654_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__25));
v___x_3655_ = l_Lean_Name_mkStr3(v___y_3619_, v___x_3653_, v___x_3654_);
if (v_isShared_3638_ == 0)
{
lean_ctor_set_tag(v___x_3637_, 0);
lean_ctor_set(v___x_3637_, 0, v___x_3655_);
v___x_3657_ = v___x_3637_;
goto v_reusejp_3656_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v___x_3655_);
v___x_3657_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3656_;
}
v_reusejp_3656_:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; 
v___x_3658_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__28));
lean_inc_ref_n(v___y_3619_, 2);
v___x_3659_ = l_Lean_Name_mkStr2(v___y_3619_, v___x_3658_);
v___x_3660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3660_, 0, v___x_3659_);
lean_inc_ref(v___y_3623_);
lean_inc_ref(v___y_3620_);
v___x_3661_ = l_Lean_Name_mkStr3(v___y_3619_, v___y_3620_, v___y_3623_);
v___x_3662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3662_, 0, v___x_3661_);
v___x_3663_ = lean_box(0);
v___x_3664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3664_, 0, v___x_3662_);
lean_ctor_set(v___x_3664_, 1, v___x_3663_);
v___x_3665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3660_);
lean_ctor_set(v___x_3665_, 1, v___x_3664_);
v___x_3666_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3666_, 0, v___x_3657_);
lean_ctor_set(v___x_3666_, 1, v___x_3665_);
lean_inc_n(v___x_3642_, 6);
v___x_3667_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3667_, 0, v___x_3642_);
lean_ctor_set(v___x_3667_, 1, v___x_3650_);
lean_ctor_set(v___x_3667_, 2, v___x_3652_);
lean_ctor_set(v___x_3667_, 3, v___x_3666_);
v___x_3668_ = l_Lean_Syntax_node1(v___x_3642_, v___x_3649_, v___x_3667_);
v___x_3669_ = l_Lean_Syntax_node2(v___x_3642_, v___x_3646_, v___x_3648_, v___x_3668_);
v___x_3670_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_3671_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3671_, 0, v___x_3642_);
lean_ctor_set(v___x_3671_, 1, v___x_3670_);
v___x_3672_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_3673_ = l_Lean_Syntax_node1(v___x_3642_, v___x_3672_, v_val_3635_);
v___x_3674_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__37));
v___x_3675_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3675_, 0, v___x_3642_);
lean_ctor_set(v___x_3675_, 1, v___x_3674_);
v___x_3676_ = l_Lean_Syntax_node5(v___x_3642_, v___x_3644_, v___x_3669_, v___x_3633_, v___x_3671_, v___x_3673_, v___x_3675_);
lean_inc(v___y_3616_);
v___y_3582_ = v___y_3611_;
v___y_3583_ = v___y_3612_;
v___y_3584_ = v___y_3616_;
v___y_3585_ = v___y_3615_;
v___y_3586_ = v___y_3614_;
v___y_3587_ = v___y_3613_;
v___y_3588_ = v___y_3617_;
v___y_3589_ = v___y_3618_;
v___y_3590_ = v___y_3616_;
v_rhs_3591_ = v___x_3676_;
v___y_3592_ = v___y_3625_;
v___y_3593_ = v___y_3626_;
v___y_3594_ = v___y_3627_;
v___y_3595_ = v___y_3628_;
v___y_3596_ = v___y_3629_;
v___y_3597_ = v___y_3630_;
v___y_3598_ = v___y_3631_;
goto v___jp_3581_;
}
}
}
else
{
lean_inc(v___y_3616_);
v___y_3582_ = v___y_3611_;
v___y_3583_ = v___y_3612_;
v___y_3584_ = v___y_3616_;
v___y_3585_ = v___y_3615_;
v___y_3586_ = v___y_3614_;
v___y_3587_ = v___y_3613_;
v___y_3588_ = v___y_3617_;
v___y_3589_ = v___y_3618_;
v___y_3590_ = v___y_3616_;
v_rhs_3591_ = v___x_3633_;
v___y_3592_ = v___y_3625_;
v___y_3593_ = v___y_3626_;
v___y_3594_ = v___y_3627_;
v___y_3595_ = v___y_3628_;
v___y_3596_ = v___y_3629_;
v___y_3597_ = v___y_3630_;
v___y_3598_ = v___y_3631_;
goto v___jp_3581_;
}
}
v___jp_3679_:
{
lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___f_3702_; lean_object* v___y_3703_; uint8_t v___y_3704_; 
v___x_3699_ = lean_box(v___y_3681_);
v___x_3700_ = lean_box(v___y_3687_);
v___x_3701_ = lean_box(v___y_3698_);
v___f_3702_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___boxed), 14, 6);
lean_closure_set(v___f_3702_, 0, v___y_3685_);
lean_closure_set(v___f_3702_, 1, v___y_3684_);
lean_closure_set(v___f_3702_, 2, v___x_3699_);
lean_closure_set(v___f_3702_, 3, v___x_3700_);
lean_closure_set(v___f_3702_, 4, v___y_3683_);
lean_closure_set(v___f_3702_, 5, v___x_3701_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabBindersEx___redArg(v___y_3693_, v___f_3702_, v___y_3692_, v___y_3694_, v___y_3690_, v___y_3696_, v___y_3689_, v___y_3697_);
v___y_3703_ = _res.v0;
v___y_3704_ = _res.v1;
}
if (v___y_3704_ == 0)
{
lean_object* v_toCold_3705_; lean_object* v_options_3706_; lean_object* v_fst_3707_; lean_object* v_snd_3708_; lean_object* v___x_3710_; uint8_t v_isShared_3711_; uint8_t v_isSharedCheck_3744_; 
v_toCold_3705_ = lean_ctor_get(v___y_3689_, 0);
v_options_3706_ = lean_ctor_get(v_toCold_3705_, 2);
v_fst_3707_ = lean_ctor_get(v___y_3703_, 0);
v_snd_3708_ = lean_ctor_get(v___y_3703_, 1);
v_isSharedCheck_3744_ = !lean_is_exclusive(v___y_3703_);
if (v_isSharedCheck_3744_ == 0)
{
v___x_3710_ = v___y_3703_;
v_isShared_3711_ = v_isSharedCheck_3744_;
goto v_resetjp_3709_;
}
else
{
lean_inc(v_snd_3708_);
lean_inc(v_fst_3707_);
lean_dec(v___y_3703_);
v___x_3710_ = lean_box(0);
v_isShared_3711_ = v_isSharedCheck_3744_;
goto v_resetjp_3709_;
}
v_resetjp_3709_:
{
lean_object* v_inheritedTraceOptions_3712_; uint8_t v_hasTrace_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___f_3718_; lean_object* v___x_3719_; uint8_t v___x_3720_; 
v_inheritedTraceOptions_3712_ = lean_ctor_get(v_toCold_3705_, 11);
v_hasTrace_3713_ = lean_ctor_get_uint8(v_options_3706_, sizeof(void*)*1);
v___x_3714_ = lean_box(v___y_3686_);
v___x_3715_ = lean_box(v___y_3680_);
v___x_3716_ = lean_box(v___y_3698_);
v___x_3717_ = lean_box(v___y_3681_);
lean_inc(v_snd_3708_);
v___f_3718_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__3___boxed), 19, 10);
lean_closure_set(v___f_3718_, 0, v___y_3682_);
lean_closure_set(v___f_3718_, 1, v___y_3688_);
lean_closure_set(v___f_3718_, 2, v___y_3579_);
lean_closure_set(v___f_3718_, 3, v_letOrReassign_3561_);
lean_closure_set(v___f_3718_, 4, v___y_3575_);
lean_closure_set(v___f_3718_, 5, v___x_3714_);
lean_closure_set(v___f_3718_, 6, v___x_3715_);
lean_closure_set(v___f_3718_, 7, v_snd_3708_);
lean_closure_set(v___f_3718_, 8, v___x_3716_);
lean_closure_set(v___f_3718_, 9, v___x_3717_);
v___x_3719_ = l_Lean_Syntax_getId(v___y_3695_);
lean_dec(v___y_3695_);
v___x_3720_ = l_Lean_LocalDeclKind_ofBinderName(v___x_3719_);
if (v_hasTrace_3713_ == 0)
{
lean_del_object(v___x_3710_);
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(v___x_3719_, v_fst_3707_, v_snd_3708_, v___f_3718_, v___y_3698_, v___x_3720_, v___y_3691_, v___y_3692_, v___y_3694_, v___y_3690_, v___y_3696_, v___y_3689_, v___y_3697_);
}
else
{
lean_object* v___x_3723_; lean_object* v___x_3724_; uint8_t v___x_3725_; 
v___x_3723_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___closed__3));
v___x_3724_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___closed__4, &l_Lean_Elab_Do_elabDoLetOrReassign___closed__4_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__4);
v___x_3725_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3712_, v_options_3706_, v___x_3724_);
if (v___x_3725_ == 0)
{
lean_del_object(v___x_3710_);
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(v___x_3719_, v_fst_3707_, v_snd_3708_, v___f_3718_, v___y_3698_, v___x_3720_, v___y_3691_, v___y_3692_, v___y_3694_, v___y_3690_, v___y_3696_, v___y_3689_, v___y_3697_);
}
else
{
lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3731_; 
lean_inc(v___x_3719_);
v___x_3728_ = l_Lean_MessageData_ofName(v___x_3719_);
v___x_3729_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___closed__6, &l_Lean_Elab_Do_elabDoLetOrReassign___closed__6_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__6);
if (v_isShared_3711_ == 0)
{
lean_ctor_set_tag(v___x_3710_, 8);
lean_ctor_set(v___x_3710_, 1, v___x_3729_);
lean_ctor_set(v___x_3710_, 0, v___x_3728_);
v___x_3731_ = v___x_3710_;
goto v_reusejp_3730_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v___x_3728_);
lean_ctor_set(v_reuseFailAlloc_3743_, 1, v___x_3729_);
v___x_3731_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3730_;
}
v_reusejp_3730_:
{
lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; 
lean_inc(v_fst_3707_);
v___x_3732_ = l_Lean_MessageData_ofExpr(v_fst_3707_);
v___x_3733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3733_, 0, v___x_3731_);
lean_ctor_set(v___x_3733_, 1, v___x_3732_);
v___x_3734_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetOrReassign___closed__8, &l_Lean_Elab_Do_elabDoLetOrReassign___closed__8_once, _init_l_Lean_Elab_Do_elabDoLetOrReassign___closed__8);
v___x_3735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3735_, 0, v___x_3733_);
lean_ctor_set(v___x_3735_, 1, v___x_3734_);
lean_inc(v_snd_3708_);
v___x_3736_ = l_Lean_MessageData_ofExpr(v_snd_3708_);
v___x_3737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3737_, 0, v___x_3735_);
lean_ctor_set(v___x_3737_, 1, v___x_3736_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(v___x_3723_, v___x_3737_, v___y_3690_, v___y_3696_, v___y_3689_, v___y_3697_);
v___y_3738_ = _res.v0;
v___y_3739_ = _res.v1;
}
if (v___y_3739_ == 0)
{
lean_dec(v___y_3738_);
return l_Lean_Meta_withLetDecl___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__5___redArg(v___x_3719_, v_fst_3707_, v_snd_3708_, v___f_3718_, v___y_3698_, v___x_3720_, v___y_3691_, v___y_3692_, v___y_3694_, v___y_3690_, v___y_3696_, v___y_3689_, v___y_3697_);
}
else
{
uint8_t v_tag_3742_; 
lean_dec(v___x_3719_);
lean_dec_ref(v___f_3718_);
lean_dec(v_snd_3708_);
lean_dec(v_fst_3707_);
v_tag_3742_ = 1;
struct lean_results_1 _res = {v___y_3738_, v_tag_3742_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3745_; 
lean_dec(v___y_3695_);
lean_dec(v___y_3688_);
lean_dec(v___y_3682_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
v_tag_3745_ = 1;
struct lean_results_1 _res = {v___y_3703_, v_tag_3745_};
return _res;
}
}
v___jp_3746_:
{
uint8_t v_nondep_3763_; 
v_nondep_3763_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1);
if (v_nondep_3763_ == 0)
{
if (lean_obj_tag(v_letOrReassign_3561_) == 1)
{
uint8_t v_usedOnly_3764_; uint8_t v_zeta_3765_; lean_object* v_eq_x3f_3766_; 
v_usedOnly_3764_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1 + 1);
v_zeta_3765_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1 + 2);
v_eq_x3f_3766_ = lean_ctor_get(v_config_3560_, 0);
lean_inc(v_eq_x3f_3766_);
lean_dec_ref(v_config_3560_);
lean_inc(v_id_3755_);
v___y_3680_ = v_usedOnly_3764_;
v___y_3681_ = v___y_3748_;
v___y_3682_ = v_id_3755_;
v___y_3683_ = v___y_3751_;
v___y_3684_ = v___y_3750_;
v___y_3685_ = v___y_3749_;
v___y_3686_ = v_zeta_3765_;
v___y_3687_ = v___y_3752_;
v___y_3688_ = v_eq_x3f_3766_;
v___y_3689_ = v___y_3761_;
v___y_3690_ = v___y_3759_;
v___y_3691_ = v___y_3756_;
v___y_3692_ = v___y_3757_;
v___y_3693_ = v___y_3747_;
v___y_3694_ = v___y_3758_;
v___y_3695_ = v_id_3755_;
v___y_3696_ = v___y_3760_;
v___y_3697_ = v___y_3762_;
v___y_3698_ = v___y_3753_;
goto v___jp_3679_;
}
else
{
uint8_t v_usedOnly_3767_; uint8_t v_zeta_3768_; lean_object* v_eq_x3f_3769_; 
v_usedOnly_3767_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1 + 1);
v_zeta_3768_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1 + 2);
v_eq_x3f_3769_ = lean_ctor_get(v_config_3560_, 0);
lean_inc(v_eq_x3f_3769_);
lean_dec_ref(v_config_3560_);
lean_inc(v_id_3755_);
v___y_3680_ = v_usedOnly_3767_;
v___y_3681_ = v___y_3748_;
v___y_3682_ = v_id_3755_;
v___y_3683_ = v___y_3751_;
v___y_3684_ = v___y_3750_;
v___y_3685_ = v___y_3749_;
v___y_3686_ = v_zeta_3768_;
v___y_3687_ = v___y_3752_;
v___y_3688_ = v_eq_x3f_3769_;
v___y_3689_ = v___y_3761_;
v___y_3690_ = v___y_3759_;
v___y_3691_ = v___y_3756_;
v___y_3692_ = v___y_3757_;
v___y_3693_ = v___y_3747_;
v___y_3694_ = v___y_3758_;
v___y_3695_ = v_id_3755_;
v___y_3696_ = v___y_3760_;
v___y_3697_ = v___y_3762_;
v___y_3698_ = v___y_3754_;
goto v___jp_3679_;
}
}
else
{
uint8_t v_usedOnly_3770_; uint8_t v_zeta_3771_; lean_object* v_eq_x3f_3772_; 
v_usedOnly_3770_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1 + 1);
v_zeta_3771_ = lean_ctor_get_uint8(v_config_3560_, sizeof(void*)*1 + 2);
v_eq_x3f_3772_ = lean_ctor_get(v_config_3560_, 0);
lean_inc(v_eq_x3f_3772_);
lean_dec_ref(v_config_3560_);
lean_inc(v_id_3755_);
v___y_3680_ = v_usedOnly_3770_;
v___y_3681_ = v___y_3748_;
v___y_3682_ = v_id_3755_;
v___y_3683_ = v___y_3751_;
v___y_3684_ = v___y_3750_;
v___y_3685_ = v___y_3749_;
v___y_3686_ = v_zeta_3771_;
v___y_3687_ = v___y_3752_;
v___y_3688_ = v_eq_x3f_3772_;
v___y_3689_ = v___y_3761_;
v___y_3690_ = v___y_3759_;
v___y_3691_ = v___y_3756_;
v___y_3692_ = v___y_3757_;
v___y_3693_ = v___y_3747_;
v___y_3694_ = v___y_3758_;
v___y_3695_ = v_id_3755_;
v___y_3696_ = v___y_3760_;
v___y_3697_ = v___y_3762_;
v___y_3698_ = v___y_3753_;
goto v___jp_3679_;
}
}
v___jp_3773_:
{
lean_object* v_doBlockResultType_3782_; lean_object* v___y_3783_; uint8_t v___y_3784_; 
v_doBlockResultType_3782_ = lean_ctor_get(v___y_3775_, 3);
lean_inc_ref(v_doBlockResultType_3782_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_3782_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
v___y_3783_ = _res.v0;
v___y_3784_ = _res.v1;
}
if (v___y_3784_ == 0)
{
lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; uint8_t v___x_3789_; 
v___x_3785_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0));
v___x_3786_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1));
v___x_3787_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2));
v___x_3788_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
lean_inc(v_decl_3774_);
v___x_3789_ = l_Lean_Syntax_isOfKind(v_decl_3774_, v___x_3788_);
if (v___x_3789_ == 0)
{
lean_dec(v___y_3783_);
lean_dec(v_decl_3774_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_tk_3563_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; uint8_t v___x_3795_; 
v___x_3792_ = lean_unsigned_to_nat(0u);
v___x_3793_ = l_Lean_Syntax_getArg(v_decl_3774_, v___x_3792_);
lean_dec(v_decl_3774_);
v___x_3794_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___closed__10));
lean_inc(v___x_3793_);
v___x_3795_ = l_Lean_Syntax_isOfKind(v___x_3793_, v___x_3794_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; uint8_t v___x_3797_; 
lean_dec(v_tk_3563_);
v___x_3796_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10));
lean_inc(v___x_3793_);
v___x_3797_ = l_Lean_Syntax_isOfKind(v___x_3793_, v___x_3796_);
if (v___x_3797_ == 0)
{
lean_object* v___x_3798_; uint8_t v___x_3799_; 
lean_dec(v___y_3783_);
v___x_3798_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
lean_inc(v___x_3793_);
v___x_3799_ = l_Lean_Syntax_isOfKind(v___x_3793_, v___x_3798_);
if (v___x_3799_ == 0)
{
lean_dec(v___x_3793_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___y_3802_; uint8_t v___y_3803_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_checkLetIdDeclParenBinder(v___x_3793_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
v___y_3802_ = _res.v0;
v___y_3803_ = _res.v1;
}
if (v___y_3803_ == 0)
{
lean_object* v___x_3804_; lean_object* v_id_3805_; lean_object* v_binders_3806_; lean_object* v_type_3807_; lean_object* v_value_3808_; uint8_t v___x_3809_; 
lean_dec(v___y_3802_);
v___x_3804_ = l_Lean_Elab_Term_mkLetIdDeclView(v___x_3793_);
lean_dec(v___x_3793_);
v_id_3805_ = lean_ctor_get(v___x_3804_, 0);
lean_inc(v_id_3805_);
v_binders_3806_ = lean_ctor_get(v___x_3804_, 1);
lean_inc_ref(v_binders_3806_);
v_type_3807_ = lean_ctor_get(v___x_3804_, 2);
lean_inc(v_type_3807_);
v_value_3808_ = lean_ctor_get(v___x_3804_, 3);
lean_inc(v_value_3808_);
lean_dec_ref(v___x_3804_);
v___x_3809_ = l_Lean_Syntax_isIdent(v_id_3805_);
if (v___x_3809_ == 0)
{
lean_object* v___y_3810_; uint8_t v___y_3811_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7(v_id_3805_, v___x_3789_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
v___y_3810_ = _res.v0;
v___y_3811_ = _res.v1;
}
lean_dec(v_id_3805_);
if (v___y_3811_ == 0)
{
v___y_3747_ = v_binders_3806_;
v___y_3748_ = v___x_3789_;
v___y_3749_ = v_type_3807_;
v___y_3750_ = v_value_3808_;
v___y_3751_ = v___x_3792_;
v___y_3752_ = v___x_3797_;
v___y_3753_ = v___x_3789_;
v___y_3754_ = v___x_3797_;
v_id_3755_ = v___y_3810_;
v___y_3756_ = v___y_3775_;
v___y_3757_ = v___y_3776_;
v___y_3758_ = v___y_3777_;
v___y_3759_ = v___y_3778_;
v___y_3760_ = v___y_3779_;
v___y_3761_ = v___y_3780_;
v___y_3762_ = v___y_3781_;
goto v___jp_3746_;
}
else
{
uint8_t v_tag_3812_; 
lean_dec(v_value_3808_);
lean_dec(v_type_3807_);
lean_dec_ref(v_binders_3806_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3812_ = 1;
struct lean_results_1 _res = {v___y_3810_, v_tag_3812_};
return _res;
}
}
else
{
v___y_3747_ = v_binders_3806_;
v___y_3748_ = v___x_3789_;
v___y_3749_ = v_type_3807_;
v___y_3750_ = v_value_3808_;
v___y_3751_ = v___x_3792_;
v___y_3752_ = v___x_3797_;
v___y_3753_ = v___x_3789_;
v___y_3754_ = v___x_3797_;
v_id_3755_ = v_id_3805_;
v___y_3756_ = v___y_3775_;
v___y_3757_ = v___y_3776_;
v___y_3758_ = v___y_3777_;
v___y_3759_ = v___y_3778_;
v___y_3760_ = v___y_3779_;
v___y_3761_ = v___y_3780_;
v___y_3762_ = v___y_3781_;
goto v___jp_3746_;
}
}
else
{
uint8_t v_tag_3813_; 
lean_dec(v___x_3793_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3813_ = 1;
struct lean_results_1 _res = {v___y_3802_, v_tag_3813_};
return _res;
}
}
}
else
{
lean_object* v___x_3814_; lean_object* v___x_3815_; uint8_t v___x_3816_; 
v___x_3814_ = lean_unsigned_to_nat(1u);
v___x_3815_ = l_Lean_Syntax_getArg(v___x_3793_, v___x_3814_);
v___x_3816_ = l_Lean_Syntax_matchesNull(v___x_3815_, v___x_3792_);
if (v___x_3816_ == 0)
{
lean_dec(v___x_3793_);
lean_dec(v___y_3783_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_3819_; lean_object* v___f_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; uint8_t v___x_3824_; 
v___x_3819_ = lean_box(v___x_3795_);
v___f_3820_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__4___boxed), 10, 1);
lean_closure_set(v___f_3820_, 0, v___x_3819_);
v___x_3821_ = l_Lean_Syntax_getArg(v___x_3793_, v___x_3792_);
v___x_3822_ = lean_unsigned_to_nat(2u);
v___x_3823_ = l_Lean_Syntax_getArg(v___x_3793_, v___x_3822_);
v___x_3824_ = l_Lean_Syntax_isNone(v___x_3823_);
if (v___x_3824_ == 0)
{
uint8_t v___x_3825_; 
lean_inc(v___x_3823_);
v___x_3825_ = l_Lean_Syntax_matchesNull(v___x_3823_, v___x_3814_);
if (v___x_3825_ == 0)
{
lean_dec(v___x_3823_);
lean_dec(v___x_3821_);
lean_dec_ref(v___f_3820_);
lean_dec(v___x_3793_);
lean_dec(v___y_3783_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_3828_; lean_object* v___x_3829_; uint8_t v___x_3830_; 
v___x_3828_ = l_Lean_Syntax_getArg(v___x_3823_, v___x_3792_);
lean_dec(v___x_3823_);
v___x_3829_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_3828_);
v___x_3830_ = l_Lean_Syntax_isOfKind(v___x_3828_, v___x_3829_);
if (v___x_3830_ == 0)
{
lean_dec(v___x_3828_);
lean_dec(v___x_3821_);
lean_dec_ref(v___f_3820_);
lean_dec(v___x_3793_);
lean_dec(v___y_3783_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_3833_; lean_object* v___x_3834_; 
v___x_3833_ = l_Lean_Syntax_getArg(v___x_3828_, v___x_3814_);
lean_dec(v___x_3828_);
v___x_3834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3834_, 0, v___x_3833_);
v___y_3611_ = v___x_3785_;
v___y_3612_ = v___x_3786_;
v___y_3613_ = v___x_3795_;
v___y_3614_ = v___x_3789_;
v___y_3615_ = v___f_3820_;
v___y_3616_ = v___x_3821_;
v___y_3617_ = v___y_3783_;
v___y_3618_ = v___x_3787_;
v___y_3619_ = v___x_3785_;
v___y_3620_ = v___x_3786_;
v___y_3621_ = v___x_3793_;
v___y_3622_ = v___x_3795_;
v___y_3623_ = v___x_3787_;
v_xType_x3f_3624_ = v___x_3834_;
v___y_3625_ = v___y_3775_;
v___y_3626_ = v___y_3776_;
v___y_3627_ = v___y_3777_;
v___y_3628_ = v___y_3778_;
v___y_3629_ = v___y_3779_;
v___y_3630_ = v___y_3780_;
v___y_3631_ = v___y_3781_;
goto v___jp_3610_;
}
}
}
else
{
lean_object* v___x_3835_; 
lean_dec(v___x_3823_);
v___x_3835_ = lean_box(0);
v___y_3611_ = v___x_3785_;
v___y_3612_ = v___x_3786_;
v___y_3613_ = v___x_3795_;
v___y_3614_ = v___x_3789_;
v___y_3615_ = v___f_3820_;
v___y_3616_ = v___x_3821_;
v___y_3617_ = v___y_3783_;
v___y_3618_ = v___x_3787_;
v___y_3619_ = v___x_3785_;
v___y_3620_ = v___x_3786_;
v___y_3621_ = v___x_3793_;
v___y_3622_ = v___x_3795_;
v___y_3623_ = v___x_3787_;
v_xType_x3f_3624_ = v___x_3835_;
v___y_3625_ = v___y_3775_;
v___y_3626_ = v___y_3776_;
v___y_3627_ = v___y_3777_;
v___y_3628_ = v___y_3778_;
v___y_3629_ = v___y_3779_;
v___y_3630_ = v___y_3780_;
v___y_3631_ = v___y_3781_;
goto v___jp_3610_;
}
}
}
}
else
{
lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___y_3838_; uint8_t v___y_3839_; 
lean_dec(v___y_3783_);
lean_dec(v___y_3575_);
v___x_3836_ = lean_box(v___x_3789_);
lean_inc(v___x_3793_);
v___x_3837_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_expandLetEqnsDecl___boxed), 4, 2);
lean_closure_set(v___x_3837_, 0, v___x_3793_);
lean_closure_set(v___x_3837_, 1, v___x_3836_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg(v___x_3837_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
v___y_3838_ = _res.v0;
v___y_3839_ = _res.v1;
}
if (v___y_3839_ == 0)
{
lean_object* v_ref_3840_; uint8_t v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; 
v_ref_3840_ = lean_ctor_get(v___y_3780_, 2);
v___x_3841_ = 0;
v___x_3842_ = l_Lean_SourceInfo_fromRef(v_ref_3840_, v___x_3841_);
v___x_3843_ = l_Lean_Syntax_node1(v___x_3842_, v___x_3788_, v___y_3838_);
lean_inc(v___x_3843_);
v___x_3844_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetOrReassign___boxed), 13, 5);
lean_closure_set(v___x_3844_, 0, v_config_3560_);
lean_closure_set(v___x_3844_, 1, v_letOrReassign_3561_);
lean_closure_set(v___x_3844_, 2, v___x_3843_);
lean_closure_set(v___x_3844_, 3, v_tk_3563_);
lean_closure_set(v___x_3844_, 4, v___y_3579_);
return l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg(v___x_3793_, v___x_3843_, v___x_3844_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
}
else
{
uint8_t v_tag_3847_; 
lean_dec(v___x_3793_);
lean_dec(v___y_3579_);
lean_dec(v_tk_3563_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3847_ = 1;
struct lean_results_1 _res = {v___y_3838_, v_tag_3847_};
return _res;
}
}
}
}
else
{
lean_dec(v_decl_3774_);
lean_dec(v___y_3579_);
lean_dec(v___y_3575_);
lean_dec(v_tk_3563_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
struct lean_results_1 _res = {v___y_3783_, v___y_3784_};
return _res;
}
}
}
else
{
uint8_t v_tag_3858_; 
lean_dec(v___y_3575_);
lean_dec(v_tk_3563_);
lean_dec(v_decl_3562_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3858_ = 1;
struct lean_results_1 _res = {v___y_3579_, v_tag_3858_};
return _res;
}
}
else
{
uint8_t v_tag_3859_; 
lean_dec(v___y_3575_);
lean_dec_ref(v_dec_3564_);
lean_dec(v_tk_3563_);
lean_dec(v_decl_3562_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3859_ = 1;
struct lean_results_1 _res = {v___y_3577_, v_tag_3859_};
return _res;
}
}
else
{
uint8_t v_tag_3860_; 
lean_dec_ref(v_dec_3564_);
lean_dec(v_tk_3563_);
lean_dec(v_decl_3562_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3860_ = 1;
struct lean_results_1 _res = {v___y_3575_, v_tag_3860_};
return _res;
}
}
else
{
uint8_t v_tag_3861_; 
lean_dec_ref(v_dec_3564_);
lean_dec(v_tk_3563_);
lean_dec(v_decl_3562_);
lean_dec(v_letOrReassign_3561_);
lean_dec_ref(v_config_3560_);
v_tag_3861_ = 1;
struct lean_results_1 _res = {v___y_3573_, v_tag_3861_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0(lean_object* v_00_u03b2_3862_, lean_object* v_x_3863_, lean_object* v_x_3864_, lean_object* v_x_3865_){
_start:
{
lean_object* v___x_3866_; 
v___x_3866_ = l_Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0___redArg(v_x_3863_, v_x_3864_, v_x_3865_);
return v___x_3866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6(lean_object* v_cls_3867_, lean_object* v_msg_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___redArg(v_cls_3867_, v_msg_3868_, v___y_3872_, v___y_3873_, v___y_3874_, v___y_3875_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6___boxed(lean_object* v_cls_3879_, lean_object* v_msg_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_){
_start:
{
lean_object* v_res_3889_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__6(v_cls_3879_, v_msg_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_);
v_res_3889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3889_, 0, _res.v0);
}
lean_dec(v___y_3887_);
lean_dec_ref(v___y_3886_);
lean_dec(v___y_3885_);
lean_dec_ref(v___y_3884_);
lean_dec(v___y_3883_);
lean_dec_ref(v___y_3882_);
lean_dec_ref(v___y_3881_);
return v_res_3889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8(lean_object* v___y_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_){
_start:
{
return l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___redArg(v___y_3895_, v___y_3896_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8___boxed(lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_){
_start:
{
lean_object* v_res_3908_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__7_spec__8(v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
v_res_3908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3908_, 0, _res.v0);
}
lean_dec(v___y_3906_);
lean_dec_ref(v___y_3905_);
lean_dec(v___y_3904_);
lean_dec_ref(v___y_3903_);
lean_dec(v___y_3902_);
lean_dec_ref(v___y_3901_);
lean_dec_ref(v___y_3900_);
return v_res_3908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8(lean_object* v_00_u03b1_3909_, lean_object* v_beforeStx_3910_, lean_object* v_afterStx_3911_, lean_object* v_x_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_){
_start:
{
return l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___redArg(v_beforeStx_3910_, v_afterStx_3911_, v_x_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8___boxed(lean_object* v_00_u03b1_3923_, lean_object* v_beforeStx_3924_, lean_object* v_afterStx_3925_, lean_object* v_x_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_){
_start:
{
lean_object* v_res_3935_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8(v_00_u03b1_3923_, v_beforeStx_3924_, v_afterStx_3925_, v_x_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v_res_3935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3935_, 0, _res.v0);
}
lean_dec(v___y_3933_);
lean_dec_ref(v___y_3932_);
lean_dec(v___y_3931_);
lean_dec_ref(v___y_3930_);
lean_dec(v___y_3929_);
lean_dec_ref(v___y_3928_);
lean_dec_ref(v___y_3927_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13(lean_object* v_00_u03b1_3936_, lean_object* v_x_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_){
_start:
{
lean_object* v___x_3940_; 
v___x_3940_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___redArg(v_x_3937_, v___y_3939_);
return v___x_3940_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13___boxed(lean_object* v_00_u03b1_3941_, lean_object* v_x_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_){
_start:
{
lean_object* v_res_3945_; 
v_res_3945_ = l_liftExcept___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__13(v_00_u03b1_3941_, v_x_3942_, v___y_3943_, v___y_3944_);
lean_dec_ref(v___y_3943_);
lean_dec_ref(v_x_3942_);
return v_res_3945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17(lean_object* v_00_u03b1_3946_, lean_object* v_ref_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___redArg(v_ref_3947_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17___boxed(lean_object* v_00_u03b1_3958_, lean_object* v_ref_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_){
_start:
{
lean_object* v_res_3968_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__17(v_00_u03b1_3958_, v_ref_3959_, v___y_3960_, v___y_3961_, v___y_3962_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_);
v_res_3968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3968_, 0, _res.v0);
}
lean_dec(v___y_3966_);
lean_dec_ref(v___y_3965_);
lean_dec(v___y_3964_);
lean_dec_ref(v___y_3963_);
lean_dec(v___y_3962_);
lean_dec_ref(v___y_3961_);
lean_dec_ref(v___y_3960_);
return v_res_3968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9(lean_object* v_00_u03b1_3969_, lean_object* v_x_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___redArg(v_x_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9___boxed(lean_object* v_00_u03b1_3981_, lean_object* v_x_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_){
_start:
{
lean_object* v_res_3991_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9(v_00_u03b1_3981_, v_x_3982_, v___y_3983_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_);
v_res_3991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3991_, 0, _res.v0);
}
lean_dec(v___y_3989_);
lean_dec_ref(v___y_3988_);
lean_dec(v___y_3987_);
lean_dec_ref(v___y_3986_);
lean_dec(v___y_3985_);
lean_dec_ref(v___y_3984_);
lean_dec_ref(v___y_3983_);
return v_res_3991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0(lean_object* v_00_u03b2_3992_, lean_object* v_x_3993_, size_t v_x_3994_, size_t v_x_3995_, lean_object* v_x_3996_, lean_object* v_x_3997_){
_start:
{
lean_object* v___x_3998_; 
v___x_3998_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___redArg(v_x_3993_, v_x_3994_, v_x_3995_, v_x_3996_, v_x_3997_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3999_, lean_object* v_x_4000_, lean_object* v_x_4001_, lean_object* v_x_4002_, lean_object* v_x_4003_, lean_object* v_x_4004_){
_start:
{
size_t v_x_89012__boxed_4005_; size_t v_x_89013__boxed_4006_; lean_object* v_res_4007_; 
v_x_89012__boxed_4005_ = lean_unbox_usize(v_x_4001_);
lean_dec(v_x_4001_);
v_x_89013__boxed_4006_ = lean_unbox_usize(v_x_4002_);
lean_dec(v_x_4002_);
v_res_4007_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0(v_00_u03b2_3999_, v_x_4000_, v_x_89012__boxed_4005_, v_x_89013__boxed_4006_, v_x_4003_, v_x_4004_);
return v_res_4007_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11(lean_object* v_00_u03b1_4008_, lean_object* v_stx_4009_, lean_object* v_output_4010_, lean_object* v_x_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_){
_start:
{
return l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___redArg(v_stx_4009_, v_output_4010_, v_x_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11___boxed(lean_object* v_00_u03b1_4021_, lean_object* v_stx_4022_, lean_object* v_output_4023_, lean_object* v_x_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_){
_start:
{
lean_object* v_res_4032_; 
{
struct lean_results_1 _res = l_Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11(v_00_u03b1_4021_, v_stx_4022_, v_output_4023_, v_x_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_);
v_res_4032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4032_, 0, _res.v0);
}
lean_dec(v___y_4030_);
lean_dec_ref(v___y_4029_);
lean_dec(v___y_4028_);
lean_dec_ref(v___y_4027_);
lean_dec(v___y_4026_);
lean_dec_ref(v___y_4025_);
return v_res_4032_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15(lean_object* v_as_4033_, lean_object* v_as_x27_4034_, lean_object* v_b_4035_, lean_object* v_a_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___redArg(v_as_x27_4034_, v_b_4035_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15___boxed(lean_object* v_as_4047_, lean_object* v_as_x27_4048_, lean_object* v_b_4049_, lean_object* v_a_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_){
_start:
{
lean_object* v_res_4059_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__15(v_as_4047_, v_as_x27_4048_, v_b_4049_, v_a_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_);
v_res_4059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4059_, 0, _res.v0);
}
lean_dec(v___y_4057_);
lean_dec_ref(v___y_4056_);
lean_dec(v___y_4055_);
lean_dec_ref(v___y_4054_);
lean_dec(v___y_4053_);
lean_dec_ref(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v_as_x27_4048_);
lean_dec(v_as_4047_);
return v_res_4059_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4(lean_object* v_00_u03b2_4060_, lean_object* v_n_4061_, lean_object* v_k_4062_, lean_object* v_v_4063_){
_start:
{
lean_object* v___x_4064_; 
v___x_4064_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4___redArg(v_n_4061_, v_k_4062_, v_v_4063_);
return v___x_4064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_4065_, size_t v_depth_4066_, lean_object* v_keys_4067_, lean_object* v_vals_4068_, lean_object* v_heq_4069_, lean_object* v_i_4070_, lean_object* v_entries_4071_){
_start:
{
lean_object* v___x_4072_; 
v___x_4072_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___redArg(v_depth_4066_, v_keys_4067_, v_vals_4068_, v_i_4070_, v_entries_4071_);
return v___x_4072_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5___boxed(lean_object* v_00_u03b2_4073_, lean_object* v_depth_4074_, lean_object* v_keys_4075_, lean_object* v_vals_4076_, lean_object* v_heq_4077_, lean_object* v_i_4078_, lean_object* v_entries_4079_){
_start:
{
size_t v_depth_boxed_4080_; lean_object* v_res_4081_; 
v_depth_boxed_4080_ = lean_unbox_usize(v_depth_4074_);
lean_dec(v_depth_4074_);
v_res_4081_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__5(v_00_u03b2_4073_, v_depth_boxed_4080_, v_keys_4075_, v_vals_4076_, v_heq_4077_, v_i_4078_, v_entries_4079_);
lean_dec_ref(v_vals_4076_);
lean_dec_ref(v_keys_4075_);
return v_res_4081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19(lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_){
_start:
{
return l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___redArg(v___y_4087_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19___boxed(lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_){
_start:
{
lean_object* v_res_4098_; 
{
struct lean_results_1 _res = l_Lean_Elab_getResetInfoTrees___at___00Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14_spec__19(v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_);
v_res_4098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4098_, 0, _res.v0);
}
lean_dec(v___y_4096_);
lean_dec_ref(v___y_4095_);
lean_dec(v___y_4094_);
lean_dec_ref(v___y_4093_);
lean_dec(v___y_4092_);
lean_dec_ref(v___y_4091_);
return v_res_4098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14(lean_object* v_00_u03b1_4099_, lean_object* v_x_4100_, lean_object* v_mkInfoTree_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_){
_start:
{
return l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___redArg(v_x_4100_, v_mkInfoTree_4101_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_, v___y_4106_, v___y_4107_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14___boxed(lean_object* v_00_u03b1_4111_, lean_object* v_x_4112_, lean_object* v_mkInfoTree_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_){
_start:
{
lean_object* v_res_4121_; 
{
struct lean_results_1 _res = l_Lean_Elab_withInfoTreeContext___at___00Lean_Elab_withMacroExpansionInfo___at___00Lean_Elab_Term_withMacroExpansion___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__8_spec__11_spec__14(v_00_u03b1_4111_, v_x_4112_, v_mkInfoTree_4113_, v___y_4114_, v___y_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_);
v_res_4121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4121_, 0, _res.v0);
}
lean_dec(v___y_4119_);
lean_dec_ref(v___y_4118_);
lean_dec(v___y_4117_);
lean_dec_ref(v___y_4116_);
lean_dec(v___y_4115_);
lean_dec_ref(v___y_4114_);
return v_res_4121_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__24(lean_object* v_00_u03b2_4122_){
_start:
{
lean_object* v___x_4123_; 
v___x_4123_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__5);
return v___x_4123_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20(lean_object* v_00_u03b2_4124_, lean_object* v_m_4125_, lean_object* v_a_4126_){
_start:
{
lean_object* v___x_4127_; 
v___x_4127_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___redArg(v_m_4125_, v_a_4126_);
return v___x_4127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20___boxed(lean_object* v_00_u03b2_4128_, lean_object* v_m_4129_, lean_object* v_a_4130_){
_start:
{
lean_object* v_res_4131_; 
v_res_4131_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20(v_00_u03b2_4128_, v_m_4129_, v_a_4130_);
lean_dec(v_a_4130_);
lean_dec_ref(v_m_4129_);
return v_res_4131_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4_spec__15(lean_object* v_00_u03b2_4132_, lean_object* v_x_4133_, lean_object* v_x_4134_, lean_object* v_x_4135_, lean_object* v_x_4136_){
_start:
{
lean_object* v___x_4137_; 
v___x_4137_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__0_spec__0_spec__4_spec__15___redArg(v_x_4133_, v_x_4134_, v_x_4135_, v_x_4136_);
return v___x_4137_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22(lean_object* v_00_u03b2_4138_, lean_object* v_x_4139_, lean_object* v_x_4140_){
_start:
{
uint8_t v___x_4141_; 
v___x_4141_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___redArg(v_x_4139_, v_x_4140_);
return v___x_4141_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22___boxed(lean_object* v_00_u03b2_4142_, lean_object* v_x_4143_, lean_object* v_x_4144_){
_start:
{
uint8_t v_res_4145_; lean_object* v_r_4146_; 
v_res_4145_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22(v_00_u03b2_4142_, v_x_4143_, v_x_4144_);
lean_dec_ref(v_x_4144_);
lean_dec_ref(v_x_4143_);
v_r_4146_ = lean_box(v_res_4145_);
return v_r_4146_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23_spec__27(lean_object* v_00_u03b2_4147_){
_start:
{
lean_object* v___x_4148_; 
v___x_4148_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2);
return v___x_4148_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23___redArg(){
_start:
{
lean_object* v___x_4150_; 
v___x_4150_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2);
return v___x_4150_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23___redArg___boxed(lean_object* v___dummy_4151_){
_start:
{
lean_object* v_res_4152_; 
v_res_4152_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23___redArg();
return v_res_4152_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__23(lean_object* v_00_u03b2_4153_){
_start:
{
lean_object* v___x_4154_; 
v___x_4154_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18___closed__2);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27(lean_object* v_00_u03b2_4155_, lean_object* v_a_4156_, lean_object* v_x_4157_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___redArg(v_a_4156_, v_x_4157_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27___boxed(lean_object* v_00_u03b2_4159_, lean_object* v_a_4160_, lean_object* v_x_4161_){
_start:
{
lean_object* v_res_4162_; 
v_res_4162_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__20_spec__27(v_00_u03b2_4159_, v_a_4160_, v_x_4161_);
lean_dec(v_x_4161_);
lean_dec(v_a_4160_);
return v_res_4162_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25(lean_object* v_00_u03b2_4163_, lean_object* v_x_4164_, size_t v_x_4165_, lean_object* v_x_4166_){
_start:
{
uint8_t v___x_4167_; 
v___x_4167_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___redArg(v_x_4164_, v_x_4165_, v_x_4166_);
return v___x_4167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25___boxed(lean_object* v_00_u03b2_4168_, lean_object* v_x_4169_, lean_object* v_x_4170_, lean_object* v_x_4171_){
_start:
{
size_t v_x_89184__boxed_4172_; uint8_t v_res_4173_; lean_object* v_r_4174_; 
v_x_89184__boxed_4172_ = lean_unbox_usize(v_x_4170_);
lean_dec(v_x_4170_);
v_res_4173_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25(v_00_u03b2_4168_, v_x_4169_, v_x_89184__boxed_4172_, v_x_4171_);
lean_dec_ref(v_x_4171_);
lean_dec_ref(v_x_4169_);
v_r_4174_ = lean_box(v_res_4173_);
return v_r_4174_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29(lean_object* v_00_u03b2_4175_, lean_object* v_keys_4176_, lean_object* v_vals_4177_, lean_object* v_heq_4178_, lean_object* v_k_4179_, uint8_t v_miss_4180_, size_t v_i_4181_){
_start:
{
uint8_t v___x_4182_; 
v___x_4182_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___redArg(v_keys_4176_, v_k_4179_, v_miss_4180_, v_i_4181_);
return v___x_4182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29___boxed(lean_object* v_00_u03b2_4183_, lean_object* v_keys_4184_, lean_object* v_vals_4185_, lean_object* v_heq_4186_, lean_object* v_k_4187_, lean_object* v_miss_4188_, lean_object* v_i_4189_){
_start:
{
uint8_t v_miss_boxed_4190_; size_t v_i_boxed_4191_; uint8_t v_res_4192_; lean_object* v_r_4193_; 
v_miss_boxed_4190_ = lean_unbox(v_miss_4188_);
v_i_boxed_4191_ = lean_unbox_usize(v_i_4189_);
lean_dec(v_i_4189_);
v_res_4192_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_elabDoLetOrReassign_spec__9_spec__14_spec__18_spec__22_spec__25_spec__29(v_00_u03b2_4183_, v_keys_4184_, v_vals_4185_, v_heq_4186_, v_k_4187_, v_miss_boxed_4190_, v_i_boxed_4191_);
lean_dec_ref(v_k_4187_);
lean_dec_ref(v_vals_4185_);
lean_dec_ref(v_keys_4184_);
v_r_4193_ = lean_box(v_res_4192_);
return v_r_4193_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__1(void){
_start:
{
lean_object* v___x_4195_; lean_object* v___x_4196_; 
v___x_4195_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__0));
v___x_4196_ = l_Lean_stringToMessageData(v___x_4195_);
return v___x_4196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut(lean_object* v_letConfigStx_4197_, lean_object* v_mutTk_x3f_4198_, lean_object* v_initConfig_4199_, lean_object* v_a_4200_, lean_object* v_a_4201_, lean_object* v_a_4202_, lean_object* v_a_4203_, lean_object* v_a_4204_, lean_object* v_a_4205_, lean_object* v_a_4206_){
_start:
{
if (!lean_is_scalar(v_mutTk_x3f_4198_))
{
lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; uint8_t v___x_4214_; 
v___x_4210_ = lean_unsigned_to_nat(0u);
v___x_4211_ = l_Lean_Syntax_getArg(v_letConfigStx_4197_, v___x_4210_);
v___x_4212_ = l_Lean_Syntax_getArgs(v___x_4211_);
lean_dec(v___x_4211_);
v___x_4213_ = lean_array_get_size(v___x_4212_);
lean_dec_ref(v___x_4212_);
v___x_4214_ = lean_nat_dec_eq(v___x_4213_, v___x_4210_);
if (v___x_4214_ == 0)
{
lean_object* v___x_4215_; lean_object* v___y_4216_; uint8_t v___y_4217_; uint8_t v_tag_4218_; 
lean_dec_ref(v_initConfig_4199_);
v___x_4215_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__1, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__1_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___closed__1);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(v_letConfigStx_4197_, v___x_4215_, v_a_4200_, v_a_4201_, v_a_4202_, v_a_4203_, v_a_4204_, v_a_4205_, v_a_4206_);
v___y_4216_ = _res.v0;
v___y_4217_ = _res.v1;
}
lean_dec(v_letConfigStx_4197_);
v_tag_4218_ = 1;
struct lean_results_1 _res = {v___y_4216_, v_tag_4218_};
return _res;
}
else
{
return l_Lean_Elab_Term_mkLetConfig(v_letConfigStx_4197_, v_initConfig_4199_, v_a_4201_, v_a_4202_, v_a_4203_, v_a_4204_, v_a_4205_, v_a_4206_);
}
}
else
{
return l_Lean_Elab_Term_mkLetConfig(v_letConfigStx_4197_, v_initConfig_4199_, v_a_4201_, v_a_4202_, v_a_4203_, v_a_4204_, v_a_4205_, v_a_4206_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut___boxed(lean_object* v_letConfigStx_4221_, lean_object* v_mutTk_x3f_4222_, lean_object* v_initConfig_4223_, lean_object* v_a_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_, lean_object* v_a_4228_, lean_object* v_a_4229_, lean_object* v_a_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v_res_4232_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut(v_letConfigStx_4221_, v_mutTk_x3f_4222_, v_initConfig_4223_, v_a_4224_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_, v_a_4229_, v_a_4230_);
v_res_4232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4232_, 0, _res.v0);
}
lean_dec(v_a_4230_);
lean_dec_ref(v_a_4229_);
lean_dec(v_a_4228_);
lean_dec_ref(v_a_4227_);
lean_dec(v_a_4226_);
lean_dec_ref(v_a_4225_);
lean_dec_ref(v_a_4224_);
lean_dec(v_mutTk_x3f_4222_);
return v_res_4232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLet(lean_object* v_stx_4248_, lean_object* v_dec_4249_, lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_, lean_object* v_a_4256_){
_start:
{
lean_object* v___x_4258_; uint8_t v___x_4259_; 
v___x_4258_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__1));
lean_inc(v_stx_4248_);
v___x_4259_ = l_Lean_Syntax_isOfKind(v_stx_4248_, v___x_4258_);
if (v___x_4259_ == 0)
{
lean_dec_ref(v_dec_4249_);
lean_dec(v_stx_4248_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4262_; lean_object* v_tk_4263_; lean_object* v_mutTk_x3f_4265_; lean_object* v___y_4266_; lean_object* v___y_4267_; lean_object* v___y_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4271_; lean_object* v___y_4272_; lean_object* v___x_4293_; lean_object* v___x_4294_; uint8_t v___x_4295_; 
v___x_4262_ = lean_unsigned_to_nat(0u);
v_tk_4263_ = l_Lean_Syntax_getArg(v_stx_4248_, v___x_4262_);
v___x_4293_ = lean_unsigned_to_nat(1u);
v___x_4294_ = l_Lean_Syntax_getArg(v_stx_4248_, v___x_4293_);
v___x_4295_ = l_Lean_Syntax_isNone(v___x_4294_);
if (v___x_4295_ == 0)
{
uint8_t v___x_4296_; 
lean_inc(v___x_4294_);
v___x_4296_ = l_Lean_Syntax_matchesNull(v___x_4294_, v___x_4293_);
if (v___x_4296_ == 0)
{
lean_dec(v___x_4294_);
lean_dec(v_tk_4263_);
lean_dec_ref(v_dec_4249_);
lean_dec(v_stx_4248_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_mutTk_x3f_4299_; lean_object* v___x_4300_; 
v_mutTk_x3f_4299_ = l_Lean_Syntax_getArg(v___x_4294_, v___x_4262_);
lean_dec(v___x_4294_);
v___x_4300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4300_, 0, v_mutTk_x3f_4299_);
v_mutTk_x3f_4265_ = v___x_4300_;
v___y_4266_ = v_a_4250_;
v___y_4267_ = v_a_4251_;
v___y_4268_ = v_a_4252_;
v___y_4269_ = v_a_4253_;
v___y_4270_ = v_a_4254_;
v___y_4271_ = v_a_4255_;
v___y_4272_ = v_a_4256_;
goto v___jp_4264_;
}
}
else
{
lean_object* v___x_4301_; 
lean_dec(v___x_4294_);
v___x_4301_ = lean_box(0);
v_mutTk_x3f_4265_ = v___x_4301_;
v___y_4266_ = v_a_4250_;
v___y_4267_ = v_a_4251_;
v___y_4268_ = v_a_4252_;
v___y_4269_ = v_a_4253_;
v___y_4270_ = v_a_4254_;
v___y_4271_ = v_a_4255_;
v___y_4272_ = v_a_4256_;
goto v___jp_4264_;
}
v___jp_4264_:
{
lean_object* v___x_4273_; lean_object* v_config_4274_; lean_object* v___x_4275_; uint8_t v___x_4276_; 
v___x_4273_ = lean_unsigned_to_nat(2u);
v_config_4274_ = l_Lean_Syntax_getArg(v_stx_4248_, v___x_4273_);
v___x_4275_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
lean_inc(v_config_4274_);
v___x_4276_ = l_Lean_Syntax_isOfKind(v_config_4274_, v___x_4275_);
if (v___x_4276_ == 0)
{
lean_dec(v_config_4274_);
lean_dec(v_mutTk_x3f_4265_);
lean_dec(v_tk_4263_);
lean_dec_ref(v_dec_4249_);
lean_dec(v_stx_4248_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4279_; lean_object* v_decl_4280_; lean_object* v___x_4281_; uint8_t v___x_4282_; 
v___x_4279_ = lean_unsigned_to_nat(3u);
v_decl_4280_ = l_Lean_Syntax_getArg(v_stx_4248_, v___x_4279_);
lean_dec(v_stx_4248_);
v___x_4281_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
lean_inc(v_decl_4280_);
v___x_4282_ = l_Lean_Syntax_isOfKind(v_decl_4280_, v___x_4281_);
if (v___x_4282_ == 0)
{
lean_dec(v_decl_4280_);
lean_dec(v_config_4274_);
lean_dec(v_mutTk_x3f_4265_);
lean_dec(v_tk_4263_);
lean_dec_ref(v_dec_4249_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
uint8_t v___x_4285_; lean_object* v___x_4286_; lean_object* v___y_4287_; uint8_t v___y_4288_; 
v___x_4285_ = 0;
v___x_4286_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__4));
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut(v_config_4274_, v_mutTk_x3f_4265_, v___x_4286_, v___y_4266_, v___y_4267_, v___y_4268_, v___y_4269_, v___y_4270_, v___y_4271_, v___y_4272_);
v___y_4287_ = _res.v0;
v___y_4288_ = _res.v1;
}
if (v___y_4288_ == 0)
{
lean_object* v___x_4289_; 
v___x_4289_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4289_, 0, v_mutTk_x3f_4265_);
lean_ctor_set_uint8(v___x_4289_, sizeof(void*)*1, v___x_4285_);
return l_Lean_Elab_Do_elabDoLetOrReassign(v___y_4287_, v___x_4289_, v_decl_4280_, v_tk_4263_, v_dec_4249_, v___y_4266_, v___y_4267_, v___y_4268_, v___y_4269_, v___y_4270_, v___y_4271_, v___y_4272_);
}
else
{
uint8_t v_tag_4292_; 
lean_dec(v_decl_4280_);
lean_dec(v_mutTk_x3f_4265_);
lean_dec(v_tk_4263_);
lean_dec_ref(v_dec_4249_);
v_tag_4292_ = 1;
struct lean_results_1 _res = {v___y_4287_, v_tag_4292_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLet___boxed(lean_object* v_stx_4302_, lean_object* v_dec_4303_, lean_object* v_a_4304_, lean_object* v_a_4305_, lean_object* v_a_4306_, lean_object* v_a_4307_, lean_object* v_a_4308_, lean_object* v_a_4309_, lean_object* v_a_4310_, lean_object* v_a_4311_){
_start:
{
lean_object* v_res_4312_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLet(v_stx_4302_, v_dec_4303_, v_a_4304_, v_a_4305_, v_a_4306_, v_a_4307_, v_a_4308_, v_a_4309_, v_a_4310_);
v_res_4312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4312_, 0, _res.v0);
}
lean_dec(v_a_4310_);
lean_dec_ref(v_a_4309_);
lean_dec(v_a_4308_);
lean_dec_ref(v_a_4307_);
lean_dec(v_a_4306_);
lean_dec_ref(v_a_4305_);
lean_dec_ref(v_a_4304_);
return v_res_4312_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1(){
_start:
{
lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; 
v___x_4320_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_4321_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__1));
v___x_4322_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___closed__1));
v___x_4323_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLet___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4320_, v___x_4321_, v___x_4322_, v___x_4323_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___boxed(lean_object* v_a_4326_){
_start:
{
lean_object* v_res_4327_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1();
v_res_4327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4327_, 0, _res.v0);
}
return v_res_4327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoErased(lean_object* v_stx_4342_, lean_object* v_dec_4343_, lean_object* v_a_4344_, lean_object* v_a_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_, lean_object* v_a_4349_, lean_object* v_a_4350_){
_start:
{
lean_object* v___x_4352_; uint8_t v___x_4353_; 
v___x_4352_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__1));
lean_inc(v_stx_4342_);
v___x_4353_ = l_Lean_Syntax_isOfKind(v_stx_4342_, v___x_4352_);
if (v___x_4353_ == 0)
{
lean_dec_ref(v_dec_4343_);
lean_dec(v_stx_4342_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4356_; lean_object* v_tk_4357_; lean_object* v___y_4359_; lean_object* v___y_4360_; lean_object* v___y_4361_; lean_object* v___y_4362_; lean_object* v___y_4363_; lean_object* v___y_4364_; lean_object* v___y_4365_; lean_object* v___y_4366_; lean_object* v___y_4367_; lean_object* v___y_4368_; lean_object* v___y_4369_; lean_object* v___y_4370_; lean_object* v___y_4371_; uint8_t v___y_4372_; lean_object* v___y_4373_; lean_object* v___y_4374_; lean_object* v___y_4375_; lean_object* v___y_4376_; lean_object* v___y_4389_; lean_object* v___y_4390_; lean_object* v___y_4391_; lean_object* v___y_4392_; lean_object* v_t_x3f_4393_; lean_object* v___y_4394_; lean_object* v___y_4395_; lean_object* v___y_4396_; lean_object* v___y_4397_; lean_object* v___y_4398_; lean_object* v___y_4399_; lean_object* v___y_4400_; lean_object* v___x_4419_; lean_object* v_mutTk_x3f_4421_; lean_object* v___y_4422_; lean_object* v___y_4423_; lean_object* v___y_4424_; lean_object* v___y_4425_; lean_object* v___y_4426_; lean_object* v___y_4427_; lean_object* v___y_4428_; lean_object* v___x_4462_; uint8_t v___x_4463_; 
v___x_4356_ = lean_unsigned_to_nat(0u);
v_tk_4357_ = l_Lean_Syntax_getArg(v_stx_4342_, v___x_4356_);
v___x_4419_ = lean_unsigned_to_nat(1u);
v___x_4462_ = l_Lean_Syntax_getArg(v_stx_4342_, v___x_4419_);
v___x_4463_ = l_Lean_Syntax_isNone(v___x_4462_);
if (v___x_4463_ == 0)
{
uint8_t v___x_4464_; 
lean_inc(v___x_4462_);
v___x_4464_ = l_Lean_Syntax_matchesNull(v___x_4462_, v___x_4419_);
if (v___x_4464_ == 0)
{
lean_dec(v___x_4462_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
lean_dec(v_stx_4342_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_mutTk_x3f_4467_; lean_object* v___x_4468_; 
v_mutTk_x3f_4467_ = l_Lean_Syntax_getArg(v___x_4462_, v___x_4356_);
lean_dec(v___x_4462_);
v___x_4468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4468_, 0, v_mutTk_x3f_4467_);
v_mutTk_x3f_4421_ = v___x_4468_;
v___y_4422_ = v_a_4344_;
v___y_4423_ = v_a_4345_;
v___y_4424_ = v_a_4346_;
v___y_4425_ = v_a_4347_;
v___y_4426_ = v_a_4348_;
v___y_4427_ = v_a_4349_;
v___y_4428_ = v_a_4350_;
goto v___jp_4420_;
}
}
else
{
lean_object* v___x_4469_; 
lean_dec(v___x_4462_);
v___x_4469_ = lean_box(0);
v_mutTk_x3f_4421_ = v___x_4469_;
v___y_4422_ = v_a_4344_;
v___y_4423_ = v_a_4345_;
v___y_4424_ = v_a_4346_;
v___y_4425_ = v_a_4347_;
v___y_4426_ = v_a_4348_;
v___y_4427_ = v_a_4349_;
v___y_4428_ = v_a_4350_;
goto v___jp_4420_;
}
v___jp_4358_:
{
lean_object* v___x_4377_; lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; 
lean_inc_ref(v___y_4370_);
v___x_4377_ = l_Array_append___redArg(v___y_4370_, v___y_4376_);
lean_dec_ref(v___y_4376_);
lean_inc(v___y_4368_);
lean_inc_n(v___y_4367_, 3);
v___x_4378_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4378_, 0, v___y_4367_);
lean_ctor_set(v___x_4378_, 1, v___y_4368_);
lean_ctor_set(v___x_4378_, 2, v___x_4377_);
v___x_4379_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_4380_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4380_, 0, v___y_4367_);
lean_ctor_set(v___x_4380_, 1, v___x_4379_);
lean_inc(v___y_4363_);
v___x_4381_ = l_Lean_Syntax_node5(v___y_4367_, v___y_4363_, v___y_4373_, v___y_4359_, v___x_4378_, v___x_4380_, v___y_4375_);
lean_inc(v___y_4371_);
v___x_4382_ = l_Lean_Syntax_node1(v___y_4367_, v___y_4371_, v___x_4381_);
v___x_4383_ = lean_box(0);
v___x_4384_ = lean_alloc_ctor(0, 1, 5);
lean_ctor_set(v___x_4384_, 0, v___x_4383_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*1, v___y_4372_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*1 + 1, v___y_4372_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*1 + 2, v___y_4372_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*1 + 3, v___y_4372_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*1 + 4, v___y_4372_);
v___x_4385_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4385_, 0, v___y_4360_);
lean_ctor_set_uint8(v___x_4385_, sizeof(void*)*1, v___x_4353_);
return l_Lean_Elab_Do_elabDoLetOrReassign(v___x_4384_, v___x_4385_, v___x_4382_, v_tk_4357_, v_dec_4343_, v___y_4361_, v___y_4369_, v___y_4366_, v___y_4374_, v___y_4365_, v___y_4362_, v___y_4364_);
}
v___jp_4388_:
{
lean_object* v_ref_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; uint8_t v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; 
v_ref_4401_ = lean_ctor_get(v___y_4399_, 2);
v___x_4402_ = lean_unsigned_to_nat(4u);
v___x_4403_ = l_Lean_Syntax_getArg(v___y_4391_, v___x_4402_);
lean_dec(v___y_4391_);
v___x_4404_ = 0;
v___x_4405_ = l_Lean_SourceInfo_fromRef(v_ref_4401_, v___x_4404_);
v___x_4406_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
v___x_4407_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
lean_inc(v___y_4392_);
lean_inc_n(v___x_4405_, 2);
v___x_4408_ = l_Lean_Syntax_node1(v___x_4405_, v___y_4392_, v___y_4389_);
v___x_4409_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_4410_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_4411_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4411_, 0, v___x_4405_);
lean_ctor_set(v___x_4411_, 1, v___x_4409_);
lean_ctor_set(v___x_4411_, 2, v___x_4410_);
if (lean_obj_tag(v_t_x3f_4393_) == 1)
{
lean_object* v_val_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; 
v_val_4412_ = lean_ctor_get(v_t_x3f_4393_, 0);
lean_inc(v_val_4412_);
lean_dec_ref_known(v_t_x3f_4393_, 1);
v___x_4413_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
v___x_4414_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
lean_inc_n(v___x_4405_, 2);
v___x_4415_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4415_, 0, v___x_4405_);
lean_ctor_set(v___x_4415_, 1, v___x_4414_);
v___x_4416_ = l_Lean_Syntax_node2(v___x_4405_, v___x_4413_, v___x_4415_, v_val_4412_);
v___x_4417_ = l_Array_mkArray1___redArg(v___x_4416_);
v___y_4359_ = v___x_4411_;
v___y_4360_ = v___y_4390_;
v___y_4361_ = v___y_4394_;
v___y_4362_ = v___y_4399_;
v___y_4363_ = v___x_4407_;
v___y_4364_ = v___y_4400_;
v___y_4365_ = v___y_4398_;
v___y_4366_ = v___y_4396_;
v___y_4367_ = v___x_4405_;
v___y_4368_ = v___x_4409_;
v___y_4369_ = v___y_4395_;
v___y_4370_ = v___x_4410_;
v___y_4371_ = v___x_4406_;
v___y_4372_ = v___x_4404_;
v___y_4373_ = v___x_4408_;
v___y_4374_ = v___y_4397_;
v___y_4375_ = v___x_4403_;
v___y_4376_ = v___x_4417_;
goto v___jp_4358_;
}
else
{
lean_object* v___x_4418_; 
lean_dec(v_t_x3f_4393_);
v___x_4418_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__2));
v___y_4359_ = v___x_4411_;
v___y_4360_ = v___y_4390_;
v___y_4361_ = v___y_4394_;
v___y_4362_ = v___y_4399_;
v___y_4363_ = v___x_4407_;
v___y_4364_ = v___y_4400_;
v___y_4365_ = v___y_4398_;
v___y_4366_ = v___y_4396_;
v___y_4367_ = v___x_4405_;
v___y_4368_ = v___x_4409_;
v___y_4369_ = v___y_4395_;
v___y_4370_ = v___x_4410_;
v___y_4371_ = v___x_4406_;
v___y_4372_ = v___x_4404_;
v___y_4373_ = v___x_4408_;
v___y_4374_ = v___y_4397_;
v___y_4375_ = v___x_4403_;
v___y_4376_ = v___x_4418_;
goto v___jp_4358_;
}
}
v___jp_4420_:
{
lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; uint8_t v___x_4432_; 
v___x_4429_ = lean_unsigned_to_nat(2u);
v___x_4430_ = l_Lean_Syntax_getArg(v_stx_4342_, v___x_4429_);
lean_dec(v_stx_4342_);
v___x_4431_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__4));
lean_inc(v___x_4430_);
v___x_4432_ = l_Lean_Syntax_isOfKind(v___x_4430_, v___x_4431_);
if (v___x_4432_ == 0)
{
lean_dec(v___x_4430_);
lean_dec(v_mutTk_x3f_4421_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4435_; lean_object* v___x_4436_; uint8_t v___x_4437_; 
v___x_4435_ = l_Lean_Syntax_getArg(v___x_4430_, v___x_4356_);
v___x_4436_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc(v___x_4435_);
v___x_4437_ = l_Lean_Syntax_isOfKind(v___x_4435_, v___x_4436_);
if (v___x_4437_ == 0)
{
lean_dec(v___x_4435_);
lean_dec(v___x_4430_);
lean_dec(v_mutTk_x3f_4421_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4440_; lean_object* v___x_4441_; uint8_t v___x_4442_; 
v___x_4440_ = l_Lean_Syntax_getArg(v___x_4435_, v___x_4356_);
lean_dec(v___x_4435_);
v___x_4441_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v___x_4440_);
v___x_4442_ = l_Lean_Syntax_isOfKind(v___x_4440_, v___x_4441_);
if (v___x_4442_ == 0)
{
lean_dec(v___x_4440_);
lean_dec(v___x_4430_);
lean_dec(v_mutTk_x3f_4421_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4445_; uint8_t v___x_4446_; 
v___x_4445_ = l_Lean_Syntax_getArg(v___x_4430_, v___x_4419_);
v___x_4446_ = l_Lean_Syntax_matchesNull(v___x_4445_, v___x_4356_);
if (v___x_4446_ == 0)
{
lean_dec(v___x_4440_);
lean_dec(v___x_4430_);
lean_dec(v_mutTk_x3f_4421_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4449_; uint8_t v___x_4450_; 
v___x_4449_ = l_Lean_Syntax_getArg(v___x_4430_, v___x_4429_);
v___x_4450_ = l_Lean_Syntax_isNone(v___x_4449_);
if (v___x_4450_ == 0)
{
uint8_t v___x_4451_; 
lean_inc(v___x_4449_);
v___x_4451_ = l_Lean_Syntax_matchesNull(v___x_4449_, v___x_4419_);
if (v___x_4451_ == 0)
{
lean_dec(v___x_4449_);
lean_dec(v___x_4440_);
lean_dec(v___x_4430_);
lean_dec(v_mutTk_x3f_4421_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4454_; lean_object* v___x_4455_; uint8_t v___x_4456_; 
v___x_4454_ = l_Lean_Syntax_getArg(v___x_4449_, v___x_4356_);
lean_dec(v___x_4449_);
v___x_4455_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_4454_);
v___x_4456_ = l_Lean_Syntax_isOfKind(v___x_4454_, v___x_4455_);
if (v___x_4456_ == 0)
{
lean_dec(v___x_4454_);
lean_dec(v___x_4440_);
lean_dec(v___x_4430_);
lean_dec(v_mutTk_x3f_4421_);
lean_dec(v_tk_4357_);
lean_dec_ref(v_dec_4343_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_t_x3f_4459_; lean_object* v___x_4460_; 
v_t_x3f_4459_ = l_Lean_Syntax_getArg(v___x_4454_, v___x_4419_);
lean_dec(v___x_4454_);
v___x_4460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4460_, 0, v_t_x3f_4459_);
v___y_4389_ = v___x_4440_;
v___y_4390_ = v_mutTk_x3f_4421_;
v___y_4391_ = v___x_4430_;
v___y_4392_ = v___x_4436_;
v_t_x3f_4393_ = v___x_4460_;
v___y_4394_ = v___y_4422_;
v___y_4395_ = v___y_4423_;
v___y_4396_ = v___y_4424_;
v___y_4397_ = v___y_4425_;
v___y_4398_ = v___y_4426_;
v___y_4399_ = v___y_4427_;
v___y_4400_ = v___y_4428_;
goto v___jp_4388_;
}
}
}
else
{
lean_object* v___x_4461_; 
lean_dec(v___x_4449_);
v___x_4461_ = lean_box(0);
v___y_4389_ = v___x_4440_;
v___y_4390_ = v_mutTk_x3f_4421_;
v___y_4391_ = v___x_4430_;
v___y_4392_ = v___x_4436_;
v_t_x3f_4393_ = v___x_4461_;
v___y_4394_ = v___y_4422_;
v___y_4395_ = v___y_4423_;
v___y_4396_ = v___y_4424_;
v___y_4397_ = v___y_4425_;
v___y_4398_ = v___y_4426_;
v___y_4399_ = v___y_4427_;
v___y_4400_ = v___y_4428_;
goto v___jp_4388_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoErased___boxed(lean_object* v_stx_4470_, lean_object* v_dec_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_, lean_object* v_a_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_, lean_object* v_a_4479_){
_start:
{
lean_object* v_res_4480_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoErased(v_stx_4470_, v_dec_4471_, v_a_4472_, v_a_4473_, v_a_4474_, v_a_4475_, v_a_4476_, v_a_4477_, v_a_4478_);
v_res_4480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4480_, 0, _res.v0);
}
lean_dec(v_a_4478_);
lean_dec_ref(v_a_4477_);
lean_dec(v_a_4476_);
lean_dec_ref(v_a_4475_);
lean_dec(v_a_4474_);
lean_dec_ref(v_a_4473_);
lean_dec_ref(v_a_4472_);
return v_res_4480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1(){
_start:
{
lean_object* v___x_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; 
v___x_4488_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_4489_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__1));
v___x_4490_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___closed__1));
v___x_4491_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoErased___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4488_, v___x_4489_, v___x_4490_, v___x_4491_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___boxed(lean_object* v_a_4494_){
_start:
{
lean_object* v_res_4495_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1();
v_res_4495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4495_, 0, _res.v0);
}
return v_res_4495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow___lam__0(lean_object* v_____do__lift_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_){
_start:
{
uint8_t v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; 
v___x_4499_ = 0;
v___x_4500_ = l_Lean_SourceInfo_fromRef(v_____do__lift_4496_, v___x_4499_);
v___x_4501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4501_, 0, v___x_4500_);
lean_ctor_set(v___x_4501_, 1, v___y_4498_);
return v___x_4501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow___lam__0___boxed(lean_object* v_____do__lift_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
lean_object* v_res_4505_; 
v_res_4505_ = l_Lean_Elab_Do_expandDoErasedArrow___lam__0(v_____do__lift_4502_, v___y_4503_, v___y_4504_);
lean_dec_ref(v___y_4503_);
lean_dec(v_____do__lift_4502_);
return v_res_4505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow(lean_object* v_stx_4549_, lean_object* v_a_4550_, lean_object* v_a_4551_){
_start:
{
lean_object* v___y_4553_; lean_object* v___y_4554_; uint8_t v___y_4555_; lean_object* v___y_4556_; lean_object* v___y_4557_; lean_object* v___y_4558_; lean_object* v___y_4559_; lean_object* v___y_4560_; lean_object* v___y_4561_; lean_object* v___y_4562_; lean_object* v___y_4563_; lean_object* v___y_4564_; lean_object* v___x_4591_; uint8_t v___x_4592_; 
v___x_4591_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__8));
lean_inc(v_stx_4549_);
v___x_4592_ = l_Lean_Syntax_isOfKind(v_stx_4549_, v___x_4591_);
if (v___x_4592_ == 0)
{
lean_object* v___x_4593_; 
lean_dec(v_stx_4549_);
v___x_4593_ = l_Lean_Macro_throwUnsupported___redArg(v_a_4551_);
return v___x_4593_;
}
else
{
lean_object* v___x_4594_; lean_object* v_tk_4595_; lean_object* v___y_4597_; uint8_t v___y_4598_; lean_object* v___y_4599_; lean_object* v___y_4600_; lean_object* v___y_4601_; lean_object* v___y_4602_; lean_object* v___y_4603_; lean_object* v___y_4604_; lean_object* v___y_4605_; lean_object* v___y_4606_; lean_object* v___y_4607_; lean_object* v___y_4608_; lean_object* v___y_4609_; lean_object* v___y_4610_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v___y_4613_; lean_object* v___y_4640_; lean_object* v___y_4641_; lean_object* v___y_4642_; lean_object* v___y_4643_; lean_object* v_t_x3f_4644_; lean_object* v___y_4645_; lean_object* v___y_4646_; lean_object* v___x_4680_; lean_object* v_mutTk_x3f_4682_; lean_object* v___y_4683_; lean_object* v___y_4684_; lean_object* v___x_4705_; uint8_t v___x_4706_; 
v___x_4594_ = lean_unsigned_to_nat(0u);
v_tk_4595_ = l_Lean_Syntax_getArg(v_stx_4549_, v___x_4594_);
v___x_4680_ = lean_unsigned_to_nat(1u);
v___x_4705_ = l_Lean_Syntax_getArg(v_stx_4549_, v___x_4680_);
v___x_4706_ = l_Lean_Syntax_isNone(v___x_4705_);
if (v___x_4706_ == 0)
{
uint8_t v___x_4707_; 
lean_inc(v___x_4705_);
v___x_4707_ = l_Lean_Syntax_matchesNull(v___x_4705_, v___x_4680_);
if (v___x_4707_ == 0)
{
lean_object* v___x_4708_; 
lean_dec(v___x_4705_);
lean_dec(v_tk_4595_);
lean_dec(v_stx_4549_);
v___x_4708_ = l_Lean_Macro_throwUnsupported___redArg(v_a_4551_);
return v___x_4708_;
}
else
{
lean_object* v_mutTk_x3f_4709_; lean_object* v___x_4710_; 
v_mutTk_x3f_4709_ = l_Lean_Syntax_getArg(v___x_4705_, v___x_4594_);
lean_dec(v___x_4705_);
v___x_4710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4710_, 0, v_mutTk_x3f_4709_);
v_mutTk_x3f_4682_ = v___x_4710_;
v___y_4683_ = v_a_4550_;
v___y_4684_ = v_a_4551_;
goto v___jp_4681_;
}
}
else
{
lean_object* v___x_4711_; 
lean_dec(v___x_4705_);
v___x_4711_ = lean_box(0);
v_mutTk_x3f_4682_ = v___x_4711_;
v___y_4683_ = v_a_4550_;
v___y_4684_ = v_a_4551_;
goto v___jp_4681_;
}
v___jp_4596_:
{
lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v_a_4617_; lean_object* v_a_4618_; lean_object* v___x_4620_; uint8_t v_isShared_4621_; uint8_t v_isSharedCheck_4638_; 
lean_inc_ref(v___y_4606_);
v___x_4614_ = l_Array_append___redArg(v___y_4606_, v___y_4613_);
lean_dec_ref(v___y_4613_);
lean_inc(v___y_4600_);
lean_inc(v___y_4607_);
v___x_4615_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4615_, 0, v___y_4607_);
lean_ctor_set(v___x_4615_, 1, v___y_4600_);
lean_ctor_set(v___x_4615_, 2, v___x_4614_);
v___x_4616_ = l_Lean_Elab_Do_expandDoErasedArrow___lam__0(v___y_4610_, v___y_4605_, v___y_4601_);
v_a_4617_ = lean_ctor_get(v___x_4616_, 0);
v_a_4618_ = lean_ctor_get(v___x_4616_, 1);
v_isSharedCheck_4638_ = !lean_is_exclusive(v___x_4616_);
if (v_isSharedCheck_4638_ == 0)
{
v___x_4620_ = v___x_4616_;
v_isShared_4621_ = v_isSharedCheck_4638_;
goto v_resetjp_4619_;
}
else
{
lean_inc(v_a_4618_);
lean_inc(v_a_4617_);
lean_dec(v___x_4616_);
v___x_4620_ = lean_box(0);
v_isShared_4621_ = v_isSharedCheck_4638_;
goto v_resetjp_4619_;
}
v_resetjp_4619_:
{
lean_object* v___x_4622_; lean_object* v___x_4624_; 
v___x_4622_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__9));
lean_inc(v___y_4607_);
if (v_isShared_4621_ == 0)
{
lean_ctor_set_tag(v___x_4620_, 2);
lean_ctor_set(v___x_4620_, 1, v___x_4622_);
lean_ctor_set(v___x_4620_, 0, v___y_4607_);
v___x_4624_ = v___x_4620_;
goto v_reusejp_4623_;
}
else
{
lean_object* v_reuseFailAlloc_4637_; 
v_reuseFailAlloc_4637_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4637_, 0, v___y_4607_);
lean_ctor_set(v_reuseFailAlloc_4637_, 1, v___x_4622_);
v___x_4624_ = v_reuseFailAlloc_4637_;
goto v_reusejp_4623_;
}
v_reusejp_4623_:
{
lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; 
lean_inc(v___y_4609_);
lean_inc(v___y_4608_);
lean_inc(v___y_4607_);
v___x_4625_ = l_Lean_Syntax_node4(v___y_4607_, v___y_4608_, v___y_4609_, v___x_4615_, v___x_4624_, v___y_4603_);
lean_inc(v___y_4604_);
v___x_4626_ = l_Lean_Syntax_node4(v___y_4607_, v___y_4604_, v___y_4611_, v___y_4612_, v___y_4602_, v___x_4625_);
v___x_4627_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__1));
v___x_4628_ = l_Lean_SourceInfo_fromRef(v_tk_4595_, v___x_4592_);
lean_dec(v_tk_4595_);
v___x_4629_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__10));
v___x_4630_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4630_, 0, v___x_4628_);
lean_ctor_set(v___x_4630_, 1, v___x_4629_);
if (lean_obj_tag(v___y_4599_) == 1)
{
lean_object* v_val_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; 
v_val_4631_ = lean_ctor_get(v___y_4599_, 0);
lean_inc(v_val_4631_);
lean_dec_ref_known(v___y_4599_, 1);
v___x_4632_ = l_Lean_SourceInfo_fromRef(v_val_4631_, v___x_4592_);
lean_dec(v_val_4631_);
v___x_4633_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_4634_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4634_, 0, v___x_4632_);
lean_ctor_set(v___x_4634_, 1, v___x_4633_);
v___x_4635_ = l_Array_mkArray1___redArg(v___x_4634_);
v___y_4553_ = v___y_4597_;
v___y_4554_ = v___x_4626_;
v___y_4555_ = v___y_4598_;
v___y_4556_ = v___y_4606_;
v___y_4557_ = v___y_4600_;
v___y_4558_ = v___y_4609_;
v___y_4559_ = v_a_4617_;
v___y_4560_ = v___y_4610_;
v___y_4561_ = v___x_4627_;
v___y_4562_ = v___x_4630_;
v___y_4563_ = v_a_4618_;
v___y_4564_ = v___x_4635_;
goto v___jp_4552_;
}
else
{
lean_object* v___x_4636_; 
lean_dec(v___y_4599_);
v___x_4636_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__2));
v___y_4553_ = v___y_4597_;
v___y_4554_ = v___x_4626_;
v___y_4555_ = v___y_4598_;
v___y_4556_ = v___y_4606_;
v___y_4557_ = v___y_4600_;
v___y_4558_ = v___y_4609_;
v___y_4559_ = v_a_4617_;
v___y_4560_ = v___y_4610_;
v___y_4561_ = v___x_4627_;
v___y_4562_ = v___x_4630_;
v___y_4563_ = v_a_4618_;
v___y_4564_ = v___x_4636_;
goto v___jp_4552_;
}
}
}
}
v___jp_4639_:
{
lean_object* v_quotContext_4647_; lean_object* v_currMacroScope_4648_; lean_object* v_ref_4649_; lean_object* v___x_4650_; lean_object* v_a_4651_; lean_object* v_a_4652_; lean_object* v___x_4654_; uint8_t v_isShared_4655_; uint8_t v_isSharedCheck_4679_; 
v_quotContext_4647_ = lean_ctor_get(v___y_4645_, 1);
v_currMacroScope_4648_ = lean_ctor_get(v___y_4645_, 2);
v_ref_4649_ = lean_ctor_get(v___y_4645_, 5);
v___x_4650_ = l_Lean_Elab_Do_expandDoErasedArrow___lam__0(v_ref_4649_, v___y_4645_, v___y_4646_);
v_a_4651_ = lean_ctor_get(v___x_4650_, 0);
v_a_4652_ = lean_ctor_get(v___x_4650_, 1);
v_isSharedCheck_4679_ = !lean_is_exclusive(v___x_4650_);
if (v_isSharedCheck_4679_ == 0)
{
v___x_4654_ = v___x_4650_;
v_isShared_4655_ = v_isSharedCheck_4679_;
goto v_resetjp_4653_;
}
else
{
lean_inc(v_a_4652_);
lean_inc(v_a_4651_);
lean_dec(v___x_4650_);
v___x_4654_ = lean_box(0);
v_isShared_4655_ = v_isSharedCheck_4679_;
goto v_resetjp_4653_;
}
v_resetjp_4653_:
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; uint8_t v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4665_; 
v___x_4656_ = lean_unsigned_to_nat(3u);
v___x_4657_ = l_Lean_Syntax_getArg(v___y_4643_, v___x_4656_);
lean_dec(v___y_4643_);
v___x_4658_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__13));
lean_inc(v_currMacroScope_4648_);
lean_inc(v_quotContext_4647_);
v___x_4659_ = l_Lean_addMacroScope(v_quotContext_4647_, v___x_4658_, v_currMacroScope_4648_);
v___x_4660_ = 0;
v___x_4661_ = l_Lean_mkIdentFrom(v___y_4640_, v___x_4659_, v___x_4660_);
v___x_4662_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__15));
v___x_4663_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc(v_a_4651_);
if (v_isShared_4655_ == 0)
{
lean_ctor_set_tag(v___x_4654_, 2);
lean_ctor_set(v___x_4654_, 1, v___x_4663_);
v___x_4665_ = v___x_4654_;
goto v_reusejp_4664_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v_a_4651_);
lean_ctor_set(v_reuseFailAlloc_4678_, 1, v___x_4663_);
v___x_4665_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4664_;
}
v_reusejp_4664_:
{
lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; 
v___x_4666_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_4667_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
lean_inc_n(v_a_4651_, 2);
v___x_4668_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4668_, 0, v_a_4651_);
lean_ctor_set(v___x_4668_, 1, v___x_4666_);
lean_ctor_set(v___x_4668_, 2, v___x_4667_);
v___x_4669_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
lean_inc_ref(v___x_4668_);
v___x_4670_ = l_Lean_Syntax_node1(v_a_4651_, v___x_4669_, v___x_4668_);
if (lean_obj_tag(v_t_x3f_4644_) == 1)
{
lean_object* v_val_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; 
v_val_4671_ = lean_ctor_get(v_t_x3f_4644_, 0);
lean_inc(v_val_4671_);
lean_dec_ref_known(v_t_x3f_4644_, 1);
v___x_4672_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
v___x_4673_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
lean_inc_n(v_a_4651_, 2);
v___x_4674_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4674_, 0, v_a_4651_);
lean_ctor_set(v___x_4674_, 1, v___x_4673_);
v___x_4675_ = l_Lean_Syntax_node2(v_a_4651_, v___x_4672_, v___x_4674_, v_val_4671_);
v___x_4676_ = l_Array_mkArray1___redArg(v___x_4675_);
v___y_4597_ = v___y_4640_;
v___y_4598_ = v___x_4660_;
v___y_4599_ = v___y_4641_;
v___y_4600_ = v___x_4666_;
v___y_4601_ = v_a_4652_;
v___y_4602_ = v___x_4670_;
v___y_4603_ = v___x_4657_;
v___y_4604_ = v___x_4662_;
v___y_4605_ = v___y_4645_;
v___y_4606_ = v___x_4667_;
v___y_4607_ = v_a_4651_;
v___y_4608_ = v___y_4642_;
v___y_4609_ = v___x_4661_;
v___y_4610_ = v_ref_4649_;
v___y_4611_ = v___x_4665_;
v___y_4612_ = v___x_4668_;
v___y_4613_ = v___x_4676_;
goto v___jp_4596_;
}
else
{
lean_object* v___x_4677_; 
lean_dec(v_t_x3f_4644_);
v___x_4677_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__2));
v___y_4597_ = v___y_4640_;
v___y_4598_ = v___x_4660_;
v___y_4599_ = v___y_4641_;
v___y_4600_ = v___x_4666_;
v___y_4601_ = v_a_4652_;
v___y_4602_ = v___x_4670_;
v___y_4603_ = v___x_4657_;
v___y_4604_ = v___x_4662_;
v___y_4605_ = v___y_4645_;
v___y_4606_ = v___x_4667_;
v___y_4607_ = v_a_4651_;
v___y_4608_ = v___y_4642_;
v___y_4609_ = v___x_4661_;
v___y_4610_ = v_ref_4649_;
v___y_4611_ = v___x_4665_;
v___y_4612_ = v___x_4668_;
v___y_4613_ = v___x_4677_;
goto v___jp_4596_;
}
}
}
}
v___jp_4681_:
{
lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; uint8_t v___x_4688_; 
v___x_4685_ = lean_unsigned_to_nat(2u);
v___x_4686_ = l_Lean_Syntax_getArg(v_stx_4549_, v___x_4685_);
lean_dec(v_stx_4549_);
v___x_4687_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__17));
lean_inc(v___x_4686_);
v___x_4688_ = l_Lean_Syntax_isOfKind(v___x_4686_, v___x_4687_);
if (v___x_4688_ == 0)
{
lean_object* v___x_4689_; 
lean_dec(v___x_4686_);
lean_dec(v_mutTk_x3f_4682_);
lean_dec(v_tk_4595_);
v___x_4689_ = l_Lean_Macro_throwUnsupported___redArg(v___y_4684_);
return v___x_4689_;
}
else
{
lean_object* v___x_4690_; lean_object* v___x_4691_; uint8_t v___x_4692_; 
v___x_4690_ = l_Lean_Syntax_getArg(v___x_4686_, v___x_4594_);
v___x_4691_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v___x_4690_);
v___x_4692_ = l_Lean_Syntax_isOfKind(v___x_4690_, v___x_4691_);
if (v___x_4692_ == 0)
{
lean_object* v___x_4693_; 
lean_dec(v___x_4690_);
lean_dec(v___x_4686_);
lean_dec(v_mutTk_x3f_4682_);
lean_dec(v_tk_4595_);
v___x_4693_ = l_Lean_Macro_throwUnsupported___redArg(v___y_4684_);
return v___x_4693_;
}
else
{
lean_object* v___x_4694_; uint8_t v___x_4695_; 
v___x_4694_ = l_Lean_Syntax_getArg(v___x_4686_, v___x_4680_);
v___x_4695_ = l_Lean_Syntax_isNone(v___x_4694_);
if (v___x_4695_ == 0)
{
uint8_t v___x_4696_; 
lean_inc(v___x_4694_);
v___x_4696_ = l_Lean_Syntax_matchesNull(v___x_4694_, v___x_4680_);
if (v___x_4696_ == 0)
{
lean_object* v___x_4697_; 
lean_dec(v___x_4694_);
lean_dec(v___x_4690_);
lean_dec(v___x_4686_);
lean_dec(v_mutTk_x3f_4682_);
lean_dec(v_tk_4595_);
v___x_4697_ = l_Lean_Macro_throwUnsupported___redArg(v___y_4684_);
return v___x_4697_;
}
else
{
lean_object* v___x_4698_; lean_object* v___x_4699_; uint8_t v___x_4700_; 
v___x_4698_ = l_Lean_Syntax_getArg(v___x_4694_, v___x_4594_);
lean_dec(v___x_4694_);
v___x_4699_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_4698_);
v___x_4700_ = l_Lean_Syntax_isOfKind(v___x_4698_, v___x_4699_);
if (v___x_4700_ == 0)
{
lean_object* v___x_4701_; 
lean_dec(v___x_4698_);
lean_dec(v___x_4690_);
lean_dec(v___x_4686_);
lean_dec(v_mutTk_x3f_4682_);
lean_dec(v_tk_4595_);
v___x_4701_ = l_Lean_Macro_throwUnsupported___redArg(v___y_4684_);
return v___x_4701_;
}
else
{
lean_object* v_t_x3f_4702_; lean_object* v___x_4703_; 
v_t_x3f_4702_ = l_Lean_Syntax_getArg(v___x_4698_, v___x_4680_);
lean_dec(v___x_4698_);
v___x_4703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4703_, 0, v_t_x3f_4702_);
v___y_4640_ = v___x_4690_;
v___y_4641_ = v_mutTk_x3f_4682_;
v___y_4642_ = v___x_4687_;
v___y_4643_ = v___x_4686_;
v_t_x3f_4644_ = v___x_4703_;
v___y_4645_ = v___y_4683_;
v___y_4646_ = v___y_4684_;
goto v___jp_4639_;
}
}
}
else
{
lean_object* v___x_4704_; 
lean_dec(v___x_4694_);
v___x_4704_ = lean_box(0);
v___y_4640_ = v___x_4690_;
v___y_4641_ = v_mutTk_x3f_4682_;
v___y_4642_ = v___x_4687_;
v___y_4643_ = v___x_4686_;
v_t_x3f_4644_ = v___x_4704_;
v___y_4645_ = v___y_4683_;
v___y_4646_ = v___y_4684_;
goto v___jp_4639_;
}
}
}
}
}
v___jp_4552_:
{
lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; 
lean_inc_ref_n(v___y_4556_, 3);
v___x_4565_ = l_Array_append___redArg(v___y_4556_, v___y_4564_);
lean_dec_ref(v___y_4564_);
lean_inc_n(v___y_4557_, 5);
lean_inc_n(v___y_4559_, 5);
v___x_4566_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4566_, 0, v___y_4559_);
lean_ctor_set(v___x_4566_, 1, v___y_4557_);
lean_ctor_set(v___x_4566_, 2, v___x_4565_);
v___x_4567_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__4));
v___x_4568_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
v___x_4569_ = l_Lean_Syntax_node1(v___y_4559_, v___x_4568_, v___y_4553_);
v___x_4570_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4570_, 0, v___y_4559_);
lean_ctor_set(v___x_4570_, 1, v___y_4557_);
lean_ctor_set(v___x_4570_, 2, v___y_4556_);
v___x_4571_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_4572_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4572_, 0, v___y_4559_);
lean_ctor_set(v___x_4572_, 1, v___x_4571_);
lean_inc_ref(v___x_4570_);
v___x_4573_ = l_Lean_Syntax_node5(v___y_4559_, v___x_4567_, v___x_4569_, v___x_4570_, v___x_4570_, v___x_4572_, v___y_4558_);
lean_inc(v___y_4561_);
v___x_4574_ = l_Lean_Syntax_node3(v___y_4559_, v___y_4561_, v___y_4562_, v___x_4566_, v___x_4573_);
v___x_4575_ = l_Lean_SourceInfo_fromRef(v___y_4560_, v___y_4555_);
v___x_4576_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__1));
v___x_4577_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__2));
lean_inc_n(v___x_4575_, 8);
v___x_4578_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4578_, 0, v___x_4575_);
lean_ctor_set(v___x_4578_, 1, v___x_4577_);
v___x_4579_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__4));
v___x_4580_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__6));
v___x_4581_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7));
v___x_4582_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4582_, 0, v___x_4575_);
lean_ctor_set(v___x_4582_, 1, v___x_4581_);
v___x_4583_ = l_Lean_Syntax_node1(v___x_4575_, v___y_4557_, v___x_4582_);
v___x_4584_ = l_Lean_Syntax_node2(v___x_4575_, v___x_4580_, v___y_4554_, v___x_4583_);
v___x_4585_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4575_);
lean_ctor_set(v___x_4585_, 1, v___y_4557_);
lean_ctor_set(v___x_4585_, 2, v___y_4556_);
v___x_4586_ = l_Lean_Syntax_node2(v___x_4575_, v___x_4580_, v___x_4574_, v___x_4585_);
v___x_4587_ = l_Lean_Syntax_node2(v___x_4575_, v___y_4557_, v___x_4584_, v___x_4586_);
v___x_4588_ = l_Lean_Syntax_node1(v___x_4575_, v___x_4579_, v___x_4587_);
v___x_4589_ = l_Lean_Syntax_node2(v___x_4575_, v___x_4576_, v___x_4578_, v___x_4588_);
v___x_4590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4590_, 0, v___x_4589_);
lean_ctor_set(v___x_4590_, 1, v___y_4563_);
return v___x_4590_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoErasedArrow___boxed(lean_object* v_stx_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_){
_start:
{
lean_object* v_res_4715_; 
v_res_4715_ = l_Lean_Elab_Do_expandDoErasedArrow(v_stx_4712_, v_a_4713_, v_a_4714_);
lean_dec_ref(v_a_4713_);
return v_res_4715_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1(){
_start:
{
lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; 
v___x_4723_ = l_Lean_Elab_macroAttribute;
v___x_4724_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__8));
v___x_4725_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___closed__1));
v___x_4726_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_expandDoErasedArrow___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4723_, v___x_4724_, v___x_4725_, v___x_4726_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___boxed(lean_object* v_a_4729_){
_start:
{
lean_object* v_res_4730_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1();
v_res_4730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4730_, 0, _res.v0);
}
return v_res_4730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoHave(lean_object* v_stx_4737_, lean_object* v_dec_4738_, lean_object* v_a_4739_, lean_object* v_a_4740_, lean_object* v_a_4741_, lean_object* v_a_4742_, lean_object* v_a_4743_, lean_object* v_a_4744_, lean_object* v_a_4745_){
_start:
{
lean_object* v___x_4747_; uint8_t v___x_4748_; 
v___x_4747_ = ((lean_object*)(l_Lean_Elab_Do_elabDoHave___closed__1));
lean_inc(v_stx_4737_);
v___x_4748_ = l_Lean_Syntax_isOfKind(v_stx_4737_, v___x_4747_);
if (v___x_4748_ == 0)
{
lean_dec_ref(v_dec_4738_);
lean_dec(v_stx_4737_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; uint8_t v___x_4754_; 
v___x_4751_ = lean_unsigned_to_nat(1u);
v___x_4752_ = l_Lean_Syntax_getArg(v_stx_4737_, v___x_4751_);
v___x_4753_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
lean_inc(v___x_4752_);
v___x_4754_ = l_Lean_Syntax_isOfKind(v___x_4752_, v___x_4753_);
if (v___x_4754_ == 0)
{
lean_dec(v___x_4752_);
lean_dec_ref(v_dec_4738_);
lean_dec(v_stx_4737_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4757_; lean_object* v_decl_4758_; lean_object* v___x_4759_; uint8_t v___x_4760_; 
v___x_4757_ = lean_unsigned_to_nat(2u);
v_decl_4758_ = l_Lean_Syntax_getArg(v_stx_4737_, v___x_4757_);
v___x_4759_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
lean_inc(v_decl_4758_);
v___x_4760_ = l_Lean_Syntax_isOfKind(v_decl_4758_, v___x_4759_);
if (v___x_4760_ == 0)
{
lean_dec(v_decl_4758_);
lean_dec(v___x_4752_);
lean_dec_ref(v_dec_4738_);
lean_dec(v_stx_4737_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4763_; lean_object* v_tk_4764_; uint8_t v___x_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___y_4768_; uint8_t v___y_4769_; 
v___x_4763_ = lean_unsigned_to_nat(0u);
v_tk_4764_ = l_Lean_Syntax_getArg(v_stx_4737_, v___x_4763_);
lean_dec(v_stx_4737_);
v___x_4765_ = 0;
v___x_4766_ = lean_box(0);
v___x_4767_ = lean_alloc_ctor(0, 1, 5);
lean_ctor_set(v___x_4767_, 0, v___x_4766_);
lean_ctor_set_uint8(v___x_4767_, sizeof(void*)*1, v___x_4760_);
lean_ctor_set_uint8(v___x_4767_, sizeof(void*)*1 + 1, v___x_4765_);
lean_ctor_set_uint8(v___x_4767_, sizeof(void*)*1 + 2, v___x_4765_);
lean_ctor_set_uint8(v___x_4767_, sizeof(void*)*1 + 3, v___x_4765_);
lean_ctor_set_uint8(v___x_4767_, sizeof(void*)*1 + 4, v___x_4765_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkLetConfig(v___x_4752_, v___x_4767_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_, v_a_4744_, v_a_4745_);
v___y_4768_ = _res.v0;
v___y_4769_ = _res.v1;
}
if (v___y_4769_ == 0)
{
lean_object* v___x_4770_; 
v___x_4770_ = lean_box(1);
return l_Lean_Elab_Do_elabDoLetOrReassign(v___y_4768_, v___x_4770_, v_decl_4758_, v_tk_4764_, v_dec_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_, v_a_4744_, v_a_4745_);
}
else
{
uint8_t v_tag_4773_; 
lean_dec(v_tk_4764_);
lean_dec(v_decl_4758_);
lean_dec_ref(v_dec_4738_);
v_tag_4773_ = 1;
struct lean_results_1 _res = {v___y_4768_, v_tag_4773_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoHave___boxed(lean_object* v_stx_4774_, lean_object* v_dec_4775_, lean_object* v_a_4776_, lean_object* v_a_4777_, lean_object* v_a_4778_, lean_object* v_a_4779_, lean_object* v_a_4780_, lean_object* v_a_4781_, lean_object* v_a_4782_, lean_object* v_a_4783_){
_start:
{
lean_object* v_res_4784_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoHave(v_stx_4774_, v_dec_4775_, v_a_4776_, v_a_4777_, v_a_4778_, v_a_4779_, v_a_4780_, v_a_4781_, v_a_4782_);
v_res_4784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4784_, 0, _res.v0);
}
lean_dec(v_a_4782_);
lean_dec_ref(v_a_4781_);
lean_dec(v_a_4780_);
lean_dec_ref(v_a_4779_);
lean_dec(v_a_4778_);
lean_dec_ref(v_a_4777_);
lean_dec_ref(v_a_4776_);
return v_res_4784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1(){
_start:
{
lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; 
v___x_4792_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_4793_ = ((lean_object*)(l_Lean_Elab_Do_elabDoHave___closed__1));
v___x_4794_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___closed__1));
v___x_4795_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoHave___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4792_, v___x_4793_, v___x_4794_, v___x_4795_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___boxed(lean_object* v_a_4798_){
_start:
{
lean_object* v_res_4799_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1();
v_res_4799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4799_, 0, _res.v0);
}
return v_res_4799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetRec___lam__0(lean_object* v___x_4802_, lean_object* v___x_4803_, lean_object* v___x_4804_, lean_object* v___x_4805_, lean_object* v_decls_4806_, lean_object* v_a_4807_, uint8_t v___x_4808_, lean_object* v_body_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_){
_start:
{
lean_object* v_ref_4818_; uint8_t v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; 
v_ref_4818_ = lean_ctor_get(v___y_4815_, 2);
v___x_4819_ = 0;
v___x_4820_ = l_Lean_SourceInfo_fromRef(v_ref_4818_, v___x_4819_);
v___x_4821_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__0));
v___x_4822_ = l_Lean_Name_mkStr4(v___x_4802_, v___x_4803_, v___x_4804_, v___x_4821_);
v___x_4823_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc_n(v___x_4820_, 4);
v___x_4824_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4824_, 0, v___x_4820_);
lean_ctor_set(v___x_4824_, 1, v___x_4823_);
v___x_4825_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___lam__0___closed__1));
v___x_4826_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4826_, 0, v___x_4820_);
lean_ctor_set(v___x_4826_, 1, v___x_4825_);
v___x_4827_ = l_Lean_Syntax_node2(v___x_4820_, v___x_4805_, v___x_4824_, v___x_4826_);
v___x_4828_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7));
v___x_4829_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4829_, 0, v___x_4820_);
lean_ctor_set(v___x_4829_, 1, v___x_4828_);
v___x_4830_ = l_Lean_Syntax_node4(v___x_4820_, v___x_4822_, v___x_4827_, v_decls_4806_, v___x_4829_, v_body_4809_);
v___x_4831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4831_, 0, v_a_4807_);
return l_Lean_Elab_Term_elabTerm(v___x_4830_, v___x_4831_, v___x_4808_, v___x_4808_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetRec___lam__0___boxed(lean_object* v___x_4834_, lean_object* v___x_4835_, lean_object* v___x_4836_, lean_object* v___x_4837_, lean_object* v_decls_4838_, lean_object* v_a_4839_, lean_object* v___x_4840_, lean_object* v_body_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_){
_start:
{
uint8_t v___x_4156__boxed_4850_; lean_object* v_res_4851_; 
v___x_4156__boxed_4850_ = lean_unbox(v___x_4840_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetRec___lam__0(v___x_4834_, v___x_4835_, v___x_4836_, v___x_4837_, v_decls_4838_, v_a_4839_, v___x_4156__boxed_4850_, v_body_4841_, v___y_4842_, v___y_4843_, v___y_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
v_res_4851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4851_, 0, _res.v0);
}
lean_dec(v___y_4848_);
lean_dec_ref(v___y_4847_);
lean_dec(v___y_4846_);
lean_dec_ref(v___y_4845_);
lean_dec(v___y_4844_);
lean_dec_ref(v___y_4843_);
lean_dec_ref(v___y_4842_);
return v_res_4851_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Do_elabDoLetRec_spec__0(lean_object* v_a_4852_, lean_object* v_a_4853_){
_start:
{
if (!lean_is_scalar(v_a_4852_))
{
lean_object* v_head_4855_; lean_object* v_tail_4856_; lean_object* v___x_4858_; uint8_t v_isShared_4859_; uint8_t v_isSharedCheck_4865_; 
v_head_4855_ = lean_ctor_get(v_a_4852_, 0);
v_tail_4856_ = lean_ctor_get(v_a_4852_, 1);
v_isSharedCheck_4865_ = !lean_is_exclusive(v_a_4852_);
if (v_isSharedCheck_4865_ == 0)
{
v___x_4858_ = v_a_4852_;
v_isShared_4859_ = v_isSharedCheck_4865_;
goto v_resetjp_4857_;
}
else
{
lean_inc(v_tail_4856_);
lean_inc(v_head_4855_);
lean_dec(v_a_4852_);
v___x_4858_ = lean_box(0);
v_isShared_4859_ = v_isSharedCheck_4865_;
goto v_resetjp_4857_;
}
v_resetjp_4857_:
{
lean_object* v___x_4860_; lean_object* v___x_4862_; 
v___x_4860_ = l_Lean_MessageData_ofSyntax(v_head_4855_);
if (v_isShared_4859_ == 0)
{
lean_ctor_set(v___x_4858_, 1, v_a_4853_);
lean_ctor_set(v___x_4858_, 0, v___x_4860_);
v___x_4862_ = v___x_4858_;
goto v_reusejp_4861_;
}
else
{
lean_object* v_reuseFailAlloc_4864_; 
v_reuseFailAlloc_4864_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4864_, 0, v___x_4860_);
lean_ctor_set(v_reuseFailAlloc_4864_, 1, v_a_4853_);
v___x_4862_ = v_reuseFailAlloc_4864_;
goto v_reusejp_4861_;
}
v_reusejp_4861_:
{
v_a_4852_ = v_tail_4856_;
v_a_4853_ = v___x_4862_;
goto _start;
}
}
}
else
{
lean_object* v___x_4854_; 
v___x_4854_ = l_List_reverse___redArg(v_a_4853_);
return v___x_4854_;
}
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetRec___closed__7(void){
_start:
{
lean_object* v___x_4882_; lean_object* v___x_4883_; 
v___x_4882_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___closed__6));
v___x_4883_ = l_Lean_stringToMessageData(v___x_4882_);
return v___x_4883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetRec(lean_object* v_stx_4884_, lean_object* v_dec_4885_, lean_object* v_a_4886_, lean_object* v_a_4887_, lean_object* v_a_4888_, lean_object* v_a_4889_, lean_object* v_a_4890_, lean_object* v_a_4891_, lean_object* v_a_4892_){
_start:
{
lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; uint8_t v___x_4898_; 
v___x_4894_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0));
v___x_4895_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1));
v___x_4896_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2));
v___x_4897_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___closed__1));
lean_inc(v_stx_4884_);
v___x_4898_ = l_Lean_Syntax_isOfKind(v_stx_4884_, v___x_4897_);
if (v___x_4898_ == 0)
{
lean_dec_ref(v_dec_4885_);
lean_dec(v_stx_4884_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; uint8_t v___x_4904_; 
v___x_4901_ = lean_unsigned_to_nat(0u);
v___x_4902_ = l_Lean_Syntax_getArg(v_stx_4884_, v___x_4901_);
v___x_4903_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___closed__3));
lean_inc(v___x_4902_);
v___x_4904_ = l_Lean_Syntax_isOfKind(v___x_4902_, v___x_4903_);
if (v___x_4904_ == 0)
{
lean_dec(v___x_4902_);
lean_dec_ref(v_dec_4885_);
lean_dec(v_stx_4884_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_4907_; lean_object* v_decls_4908_; lean_object* v___x_4909_; uint8_t v___x_4910_; 
v___x_4907_ = lean_unsigned_to_nat(1u);
v_decls_4908_ = l_Lean_Syntax_getArg(v_stx_4884_, v___x_4907_);
lean_dec(v_stx_4884_);
v___x_4909_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___closed__5));
lean_inc(v_decls_4908_);
v___x_4910_ = l_Lean_Syntax_isOfKind(v_decls_4908_, v___x_4909_);
if (v___x_4910_ == 0)
{
lean_dec(v_decls_4908_);
lean_dec(v___x_4902_);
lean_dec_ref(v_dec_4885_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_tk_4913_; lean_object* v___y_4914_; uint8_t v___y_4915_; 
v_tk_4913_ = l_Lean_Syntax_getArg(v___x_4902_, v___x_4901_);
lean_dec(v___x_4902_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_DoElemCont_ensureUnitAt(v_dec_4885_, v_tk_4913_, v_a_4886_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_);
v___y_4914_ = _res.v0;
v___y_4915_ = _res.v1;
}
lean_dec(v_tk_4913_);
if (v___y_4915_ == 0)
{
lean_object* v___y_4916_; uint8_t v___y_4917_; 
lean_inc(v_decls_4908_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_getLetRecDeclsVars(v_decls_4908_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_);
v___y_4916_ = _res.v0;
v___y_4917_ = _res.v1;
}
if (v___y_4917_ == 0)
{
lean_object* v___y_4918_; uint8_t v___y_4919_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_checkMutVarsForShadowing(v___y_4916_, v_a_4886_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_);
v___y_4918_ = _res.v0;
v___y_4919_ = _res.v1;
}
if (v___y_4919_ == 0)
{
lean_object* v_doBlockResultType_4920_; lean_object* v___y_4921_; uint8_t v___y_4922_; 
lean_dec(v___y_4918_);
v_doBlockResultType_4920_ = lean_ctor_get(v_a_4886_, 3);
lean_inc_ref(v_doBlockResultType_4920_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_4920_, v_a_4886_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_);
v___y_4921_ = _res.v0;
v___y_4922_ = _res.v1;
}
if (v___y_4922_ == 0)
{
lean_object* v___x_4923_; lean_object* v___f_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; 
v___x_4923_ = lean_box(v___x_4910_);
v___f_4924_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetRec___lam__0___boxed), 16, 7);
lean_closure_set(v___f_4924_, 0, v___x_4894_);
lean_closure_set(v___f_4924_, 1, v___x_4895_);
lean_closure_set(v___f_4924_, 2, v___x_4896_);
lean_closure_set(v___f_4924_, 3, v___x_4903_);
lean_closure_set(v___f_4924_, 4, v_decls_4908_);
lean_closure_set(v___f_4924_, 5, v___y_4921_);
lean_closure_set(v___f_4924_, 6, v___x_4923_);
v___x_4925_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetRec___closed__7, &l_Lean_Elab_Do_elabDoLetRec___closed__7_once, _init_l_Lean_Elab_Do_elabDoLetRec___closed__7);
v___x_4926_ = lean_array_to_list(v___y_4916_);
v___x_4927_ = lean_box(0);
v___x_4928_ = l_List_mapTR_loop___at___00Lean_Elab_Do_elabDoLetRec_spec__0(v___x_4926_, v___x_4927_);
v___x_4929_ = l_Lean_MessageData_ofList(v___x_4928_);
v___x_4930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4930_, 0, v___x_4925_);
lean_ctor_set(v___x_4930_, 1, v___x_4929_);
v___x_4931_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_4931_, 0, v___y_4914_);
v___x_4932_ = lean_box(0);
return l_Lean_Elab_Do_doElabToSyntax___redArg(v___x_4930_, v___x_4931_, v___f_4924_, v___x_4932_, v_a_4886_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_);
}
else
{
lean_dec(v___y_4916_);
lean_dec(v___y_4914_);
lean_dec(v_decls_4908_);
struct lean_results_1 _res = {v___y_4921_, v___y_4922_};
return _res;
}
}
else
{
uint8_t v_tag_4935_; 
lean_dec(v___y_4916_);
lean_dec(v___y_4914_);
lean_dec(v_decls_4908_);
v_tag_4935_ = 1;
struct lean_results_1 _res = {v___y_4918_, v_tag_4935_};
return _res;
}
}
else
{
uint8_t v_tag_4936_; 
lean_dec(v___y_4914_);
lean_dec(v_decls_4908_);
v_tag_4936_ = 1;
struct lean_results_1 _res = {v___y_4916_, v_tag_4936_};
return _res;
}
}
else
{
uint8_t v_tag_4937_; 
lean_dec(v_decls_4908_);
v_tag_4937_ = 1;
struct lean_results_1 _res = {v___y_4914_, v_tag_4937_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetRec___boxed(lean_object* v_stx_4938_, lean_object* v_dec_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_, lean_object* v_a_4944_, lean_object* v_a_4945_, lean_object* v_a_4946_, lean_object* v_a_4947_){
_start:
{
lean_object* v_res_4948_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetRec(v_stx_4938_, v_dec_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_, v_a_4944_, v_a_4945_, v_a_4946_);
v_res_4948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4948_, 0, _res.v0);
}
lean_dec(v_a_4946_);
lean_dec_ref(v_a_4945_);
lean_dec(v_a_4944_);
lean_dec_ref(v_a_4943_);
lean_dec(v_a_4942_);
lean_dec_ref(v_a_4941_);
lean_dec_ref(v_a_4940_);
return v_res_4948_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1(){
_start:
{
lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; 
v___x_4956_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_4957_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetRec___closed__1));
v___x_4958_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___closed__1));
v___x_4959_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetRec___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4956_, v___x_4957_, v___x_4958_, v___x_4959_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___boxed(lean_object* v_a_4962_){
_start:
{
lean_object* v_res_4963_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1();
v_res_4963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4963_, 0, _res.v0);
}
return v_res_4963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoReassign(lean_object* v_stx_4970_, lean_object* v_dec_4971_, lean_object* v_a_4972_, lean_object* v_a_4973_, lean_object* v_a_4974_, lean_object* v_a_4975_, lean_object* v_a_4976_, lean_object* v_a_4977_, lean_object* v_a_4978_){
_start:
{
lean_object* v___y_4981_; lean_object* v___y_4982_; lean_object* v___y_4983_; lean_object* v___y_4984_; uint8_t v___y_4985_; lean_object* v___y_4986_; lean_object* v___y_4987_; lean_object* v___y_4988_; lean_object* v___y_4989_; lean_object* v___y_4990_; lean_object* v___y_4991_; lean_object* v___y_4992_; lean_object* v___y_4993_; lean_object* v___y_4994_; lean_object* v___y_4995_; lean_object* v___y_4996_; lean_object* v___y_4997_; lean_object* v___x_5014_; uint8_t v___x_5015_; 
v___x_5014_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassign___closed__1));
lean_inc(v_stx_4970_);
v___x_5015_ = l_Lean_Syntax_isOfKind(v_stx_4970_, v___x_5014_);
if (v___x_5015_ == 0)
{
lean_dec_ref(v_dec_4971_);
lean_dec(v_stx_4970_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; uint8_t v___x_5021_; 
v___x_5018_ = lean_unsigned_to_nat(0u);
v___x_5019_ = l_Lean_Syntax_getArg(v_stx_4970_, v___x_5018_);
lean_dec(v_stx_4970_);
v___x_5020_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__4));
lean_inc(v___x_5019_);
v___x_5021_ = l_Lean_Syntax_isOfKind(v___x_5019_, v___x_5020_);
if (v___x_5021_ == 0)
{
lean_object* v___x_5022_; uint8_t v___x_5023_; 
v___x_5022_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10));
lean_inc(v___x_5019_);
v___x_5023_ = l_Lean_Syntax_isOfKind(v___x_5019_, v___x_5022_);
if (v___x_5023_ == 0)
{
lean_dec(v___x_5019_);
lean_dec_ref(v_dec_4971_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; lean_object* v___x_5030_; lean_object* v_decl_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; 
v___x_5026_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
v___x_5027_ = lean_unsigned_to_nat(1u);
v___x_5028_ = lean_mk_empty_array_with_capacity(v___x_5027_);
v___x_5029_ = lean_array_push(v___x_5028_, v___x_5019_);
v___x_5030_ = lean_box(2);
v_decl_5031_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_decl_5031_, 0, v___x_5030_);
lean_ctor_set(v_decl_5031_, 1, v___x_5026_);
lean_ctor_set(v_decl_5031_, 2, v___x_5029_);
v___x_5032_ = lean_box(0);
v___x_5033_ = lean_alloc_ctor(0, 1, 5);
lean_ctor_set(v___x_5033_, 0, v___x_5032_);
lean_ctor_set_uint8(v___x_5033_, sizeof(void*)*1, v___x_5021_);
lean_ctor_set_uint8(v___x_5033_, sizeof(void*)*1 + 1, v___x_5021_);
lean_ctor_set_uint8(v___x_5033_, sizeof(void*)*1 + 2, v___x_5021_);
lean_ctor_set_uint8(v___x_5033_, sizeof(void*)*1 + 3, v___x_5021_);
lean_ctor_set_uint8(v___x_5033_, sizeof(void*)*1 + 4, v___x_5021_);
v___x_5034_ = lean_box(2);
lean_inc_ref(v_decl_5031_);
return l_Lean_Elab_Do_elabDoLetOrReassign(v___x_5033_, v___x_5034_, v_decl_5031_, v_decl_5031_, v_dec_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_, v_a_4977_, v_a_4978_);
}
}
else
{
lean_object* v___x_5037_; lean_object* v___x_5038_; uint8_t v___x_5039_; 
v___x_5037_ = l_Lean_Syntax_getArg(v___x_5019_, v___x_5018_);
v___x_5038_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc(v___x_5037_);
v___x_5039_ = l_Lean_Syntax_isOfKind(v___x_5037_, v___x_5038_);
if (v___x_5039_ == 0)
{
lean_dec(v___x_5037_);
lean_dec(v___x_5019_);
lean_dec_ref(v_dec_4971_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5042_; lean_object* v_xType_x3f_5044_; lean_object* v___y_5045_; lean_object* v___y_5046_; lean_object* v___y_5047_; lean_object* v___y_5048_; lean_object* v___y_5049_; lean_object* v___y_5050_; lean_object* v___y_5051_; lean_object* v___x_5071_; uint8_t v___x_5072_; 
v___x_5042_ = l_Lean_Syntax_getArg(v___x_5037_, v___x_5018_);
lean_dec(v___x_5037_);
v___x_5071_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v___x_5042_);
v___x_5072_ = l_Lean_Syntax_isOfKind(v___x_5042_, v___x_5071_);
if (v___x_5072_ == 0)
{
lean_dec(v___x_5042_);
lean_dec(v___x_5019_);
lean_dec_ref(v_dec_4971_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5075_; lean_object* v___x_5076_; uint8_t v___x_5077_; 
v___x_5075_ = lean_unsigned_to_nat(1u);
v___x_5076_ = l_Lean_Syntax_getArg(v___x_5019_, v___x_5075_);
v___x_5077_ = l_Lean_Syntax_matchesNull(v___x_5076_, v___x_5018_);
if (v___x_5077_ == 0)
{
lean_dec(v___x_5042_);
lean_dec(v___x_5019_);
lean_dec_ref(v_dec_4971_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5080_; lean_object* v___x_5081_; uint8_t v___x_5082_; 
v___x_5080_ = lean_unsigned_to_nat(2u);
v___x_5081_ = l_Lean_Syntax_getArg(v___x_5019_, v___x_5080_);
v___x_5082_ = l_Lean_Syntax_isNone(v___x_5081_);
if (v___x_5082_ == 0)
{
uint8_t v___x_5083_; 
lean_inc(v___x_5081_);
v___x_5083_ = l_Lean_Syntax_matchesNull(v___x_5081_, v___x_5075_);
if (v___x_5083_ == 0)
{
lean_dec(v___x_5081_);
lean_dec(v___x_5042_);
lean_dec(v___x_5019_);
lean_dec_ref(v_dec_4971_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5086_; lean_object* v___x_5087_; uint8_t v___x_5088_; 
v___x_5086_ = l_Lean_Syntax_getArg(v___x_5081_, v___x_5018_);
lean_dec(v___x_5081_);
v___x_5087_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_5086_);
v___x_5088_ = l_Lean_Syntax_isOfKind(v___x_5086_, v___x_5087_);
if (v___x_5088_ == 0)
{
lean_dec(v___x_5086_);
lean_dec(v___x_5042_);
lean_dec(v___x_5019_);
lean_dec_ref(v_dec_4971_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_xType_x3f_5091_; lean_object* v___x_5092_; 
v_xType_x3f_5091_ = l_Lean_Syntax_getArg(v___x_5086_, v___x_5075_);
lean_dec(v___x_5086_);
v___x_5092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5092_, 0, v_xType_x3f_5091_);
v_xType_x3f_5044_ = v___x_5092_;
v___y_5045_ = v_a_4972_;
v___y_5046_ = v_a_4973_;
v___y_5047_ = v_a_4974_;
v___y_5048_ = v_a_4975_;
v___y_5049_ = v_a_4976_;
v___y_5050_ = v_a_4977_;
v___y_5051_ = v_a_4978_;
goto v___jp_5043_;
}
}
}
else
{
lean_object* v___x_5093_; 
lean_dec(v___x_5081_);
v___x_5093_ = lean_box(0);
v_xType_x3f_5044_ = v___x_5093_;
v___y_5045_ = v_a_4972_;
v___y_5046_ = v_a_4973_;
v___y_5047_ = v_a_4974_;
v___y_5048_ = v_a_4975_;
v___y_5049_ = v_a_4976_;
v___y_5050_ = v_a_4977_;
v___y_5051_ = v_a_4978_;
goto v___jp_5043_;
}
}
}
v___jp_5043_:
{
lean_object* v_ref_5052_; lean_object* v___x_5053_; lean_object* v_tk_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; uint8_t v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; 
v_ref_5052_ = lean_ctor_get(v___y_5050_, 2);
v___x_5053_ = lean_unsigned_to_nat(3u);
v_tk_5054_ = l_Lean_Syntax_getArg(v___x_5019_, v___x_5053_);
v___x_5055_ = lean_unsigned_to_nat(4u);
v___x_5056_ = l_Lean_Syntax_getArg(v___x_5019_, v___x_5055_);
lean_dec(v___x_5019_);
v___x_5057_ = 0;
v___x_5058_ = l_Lean_SourceInfo_fromRef(v_ref_5052_, v___x_5057_);
v___x_5059_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
lean_inc_n(v___x_5058_, 2);
v___x_5060_ = l_Lean_Syntax_node1(v___x_5058_, v___x_5038_, v___x_5042_);
v___x_5061_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5062_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_5063_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5063_, 0, v___x_5058_);
lean_ctor_set(v___x_5063_, 1, v___x_5061_);
lean_ctor_set(v___x_5063_, 2, v___x_5062_);
if (lean_obj_tag(v_xType_x3f_5044_) == 1)
{
lean_object* v_val_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; 
v_val_5064_ = lean_ctor_get(v_xType_x3f_5044_, 0);
lean_inc(v_val_5064_);
lean_dec_ref_known(v_xType_x3f_5044_, 1);
v___x_5065_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
v___x_5066_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
lean_inc_n(v___x_5058_, 2);
v___x_5067_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5067_, 0, v___x_5058_);
lean_ctor_set(v___x_5067_, 1, v___x_5066_);
v___x_5068_ = l_Lean_Syntax_node2(v___x_5058_, v___x_5065_, v___x_5067_, v_val_5064_);
v___x_5069_ = l_Array_mkArray1___redArg(v___x_5068_);
v___y_4981_ = v___y_5047_;
v___y_4982_ = v___y_5048_;
v___y_4983_ = v___y_5046_;
v___y_4984_ = v___x_5060_;
v___y_4985_ = v___x_5057_;
v___y_4986_ = v___x_5062_;
v___y_4987_ = v___y_5051_;
v___y_4988_ = v___y_5045_;
v___y_4989_ = v___y_5050_;
v___y_4990_ = v___x_5058_;
v___y_4991_ = v_tk_5054_;
v___y_4992_ = v___x_5063_;
v___y_4993_ = v___x_5059_;
v___y_4994_ = v___y_5049_;
v___y_4995_ = v___x_5061_;
v___y_4996_ = v___x_5056_;
v___y_4997_ = v___x_5069_;
goto v___jp_4980_;
}
else
{
lean_object* v___x_5070_; 
lean_dec(v_xType_x3f_5044_);
v___x_5070_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__2));
v___y_4981_ = v___y_5047_;
v___y_4982_ = v___y_5048_;
v___y_4983_ = v___y_5046_;
v___y_4984_ = v___x_5060_;
v___y_4985_ = v___x_5057_;
v___y_4986_ = v___x_5062_;
v___y_4987_ = v___y_5051_;
v___y_4988_ = v___y_5045_;
v___y_4989_ = v___y_5050_;
v___y_4990_ = v___x_5058_;
v___y_4991_ = v_tk_5054_;
v___y_4992_ = v___x_5063_;
v___y_4993_ = v___x_5059_;
v___y_4994_ = v___y_5049_;
v___y_4995_ = v___x_5061_;
v___y_4996_ = v___x_5056_;
v___y_4997_ = v___x_5070_;
goto v___jp_4980_;
}
}
}
}
}
v___jp_4980_:
{
lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; 
lean_inc_ref(v___y_4986_);
v___x_4998_ = l_Array_append___redArg(v___y_4986_, v___y_4997_);
lean_dec_ref(v___y_4997_);
lean_inc(v___y_4995_);
lean_inc_n(v___y_4990_, 2);
v___x_4999_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4999_, 0, v___y_4990_);
lean_ctor_set(v___x_4999_, 1, v___y_4995_);
lean_ctor_set(v___x_4999_, 2, v___x_4998_);
v___x_5000_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5001_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5001_, 0, v___y_4990_);
lean_ctor_set(v___x_5001_, 1, v___x_5000_);
lean_inc(v___y_4993_);
v___x_5002_ = l_Lean_Syntax_node5(v___y_4990_, v___y_4993_, v___y_4984_, v___y_4992_, v___x_4999_, v___x_5001_, v___y_4996_);
v___x_5003_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
v___x_5004_ = lean_unsigned_to_nat(1u);
v___x_5005_ = lean_mk_empty_array_with_capacity(v___x_5004_);
v___x_5006_ = lean_array_push(v___x_5005_, v___x_5002_);
v___x_5007_ = lean_box(2);
v___x_5008_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5008_, 0, v___x_5007_);
lean_ctor_set(v___x_5008_, 1, v___x_5003_);
lean_ctor_set(v___x_5008_, 2, v___x_5006_);
v___x_5009_ = lean_box(0);
v___x_5010_ = lean_alloc_ctor(0, 1, 5);
lean_ctor_set(v___x_5010_, 0, v___x_5009_);
lean_ctor_set_uint8(v___x_5010_, sizeof(void*)*1, v___y_4985_);
lean_ctor_set_uint8(v___x_5010_, sizeof(void*)*1 + 1, v___y_4985_);
lean_ctor_set_uint8(v___x_5010_, sizeof(void*)*1 + 2, v___y_4985_);
lean_ctor_set_uint8(v___x_5010_, sizeof(void*)*1 + 3, v___y_4985_);
lean_ctor_set_uint8(v___x_5010_, sizeof(void*)*1 + 4, v___y_4985_);
v___x_5011_ = lean_box(2);
return l_Lean_Elab_Do_elabDoLetOrReassign(v___x_5010_, v___x_5011_, v___x_5008_, v___y_4991_, v_dec_4971_, v___y_4988_, v___y_4983_, v___y_4981_, v___y_4982_, v___y_4994_, v___y_4989_, v___y_4987_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoReassign___boxed(lean_object* v_stx_5094_, lean_object* v_dec_5095_, lean_object* v_a_5096_, lean_object* v_a_5097_, lean_object* v_a_5098_, lean_object* v_a_5099_, lean_object* v_a_5100_, lean_object* v_a_5101_, lean_object* v_a_5102_, lean_object* v_a_5103_){
_start:
{
lean_object* v_res_5104_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoReassign(v_stx_5094_, v_dec_5095_, v_a_5096_, v_a_5097_, v_a_5098_, v_a_5099_, v_a_5100_, v_a_5101_, v_a_5102_);
v_res_5104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5104_, 0, _res.v0);
}
lean_dec(v_a_5102_);
lean_dec_ref(v_a_5101_);
lean_dec(v_a_5100_);
lean_dec_ref(v_a_5099_);
lean_dec(v_a_5098_);
lean_dec_ref(v_a_5097_);
lean_dec_ref(v_a_5096_);
return v_res_5104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1(){
_start:
{
lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; 
v___x_5112_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_5113_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassign___closed__1));
v___x_5114_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___closed__1));
v___x_5115_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoReassign___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5112_, v___x_5113_, v___x_5114_, v___x_5115_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___boxed(lean_object* v_a_5118_){
_start:
{
lean_object* v_res_5119_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1();
v_res_5119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5119_, 0, _res.v0);
}
return v_res_5119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetElse___lam__0(lean_object* v_____do__lift_5120_, lean_object* v___y_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_, lean_object* v___y_5125_, lean_object* v___y_5126_, lean_object* v___y_5127_){
_start:
{
uint8_t v___x_5129_; lean_object* v___x_5130_; uint8_t v_tag_5131_; 
v___x_5129_ = 0;
v___x_5130_ = l_Lean_SourceInfo_fromRef(v_____do__lift_5120_, v___x_5129_);
v_tag_5131_ = 0;
struct lean_results_1 _res = {v___x_5130_, v_tag_5131_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetElse___lam__0___boxed(lean_object* v_____do__lift_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_){
_start:
{
lean_object* v_res_5141_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetElse___lam__0(v_____do__lift_5132_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_);
v_res_5141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5141_, 0, _res.v0);
}
lean_dec(v___y_5139_);
lean_dec_ref(v___y_5138_);
lean_dec(v___y_5137_);
lean_dec_ref(v___y_5136_);
lean_dec(v___y_5135_);
lean_dec_ref(v___y_5134_);
lean_dec_ref(v___y_5133_);
lean_dec(v_____do__lift_5132_);
return v_res_5141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg(lean_object* v_as_5142_, size_t v_sz_5143_, size_t v_i_5144_, lean_object* v_b_5145_, lean_object* v___y_5146_){
_start:
{
uint8_t v___x_5148_; 
v___x_5148_ = lean_usize_dec_lt(v_i_5144_, v_sz_5143_);
if (v___x_5148_ == 0)
{
uint8_t v_tag_5149_; 
v_tag_5149_ = 0;
struct lean_results_1 _res = {v_b_5145_, v_tag_5149_};
return _res;
}
else
{
lean_object* v_ref_5150_; lean_object* v___x_5151_; lean_object* v___x_5152_; lean_object* v_a_5153_; uint8_t v___x_5154_; lean_object* v___x_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; lean_object* v___x_5177_; lean_object* v___x_5178_; lean_object* v___x_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; size_t v___x_5187_; size_t v___x_5188_; 
v_ref_5150_ = lean_ctor_get(v___y_5146_, 2);
v___x_5151_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
v___x_5152_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__4));
v_a_5153_ = lean_array_uget_borrowed(v_as_5142_, v_i_5144_);
v___x_5154_ = 0;
v___x_5155_ = l_Lean_SourceInfo_fromRef(v_ref_5150_, v___x_5154_);
v___x_5156_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5157_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__6));
v___x_5158_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__1));
v___x_5159_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc_n(v___x_5155_, 17);
v___x_5160_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5160_, 0, v___x_5155_);
lean_ctor_set(v___x_5160_, 1, v___x_5159_);
v___x_5161_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_5162_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5162_, 0, v___x_5155_);
lean_ctor_set(v___x_5162_, 1, v___x_5161_);
v___x_5163_ = l_Lean_Syntax_node1(v___x_5155_, v___x_5156_, v___x_5162_);
v___x_5164_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_5165_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5165_, 0, v___x_5155_);
lean_ctor_set(v___x_5165_, 1, v___x_5156_);
lean_ctor_set(v___x_5165_, 2, v___x_5164_);
lean_inc_ref_n(v___x_5165_, 3);
v___x_5166_ = l_Lean_Syntax_node1(v___x_5155_, v___x_5151_, v___x_5165_);
v___x_5167_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
v___x_5168_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
v___x_5169_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc_n(v_a_5153_, 2);
v___x_5170_ = l_Lean_Syntax_node1(v___x_5155_, v___x_5169_, v_a_5153_);
v___x_5171_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5172_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5172_, 0, v___x_5155_);
lean_ctor_set(v___x_5172_, 1, v___x_5171_);
v___x_5173_ = l_Lean_Syntax_node5(v___x_5155_, v___x_5168_, v___x_5170_, v___x_5165_, v___x_5165_, v___x_5172_, v_a_5153_);
v___x_5174_ = l_Lean_Syntax_node1(v___x_5155_, v___x_5167_, v___x_5173_);
v___x_5175_ = l_Lean_Syntax_node4(v___x_5155_, v___x_5158_, v___x_5160_, v___x_5163_, v___x_5166_, v___x_5174_);
v___x_5176_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7));
v___x_5177_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5177_, 0, v___x_5155_);
lean_ctor_set(v___x_5177_, 1, v___x_5176_);
v___x_5178_ = l_Lean_Syntax_node1(v___x_5155_, v___x_5156_, v___x_5177_);
v___x_5179_ = l_Lean_Syntax_node2(v___x_5155_, v___x_5157_, v___x_5175_, v___x_5178_);
v___x_5180_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__1));
v___x_5181_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__2));
v___x_5182_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5182_, 0, v___x_5155_);
lean_ctor_set(v___x_5182_, 1, v___x_5181_);
v___x_5183_ = l_Lean_Syntax_node2(v___x_5155_, v___x_5180_, v___x_5182_, v_b_5145_);
v___x_5184_ = l_Lean_Syntax_node2(v___x_5155_, v___x_5157_, v___x_5183_, v___x_5165_);
v___x_5185_ = l_Lean_Syntax_node2(v___x_5155_, v___x_5156_, v___x_5179_, v___x_5184_);
v___x_5186_ = l_Lean_Syntax_node1(v___x_5155_, v___x_5152_, v___x_5185_);
v___x_5187_ = ((size_t)1ULL);
v___x_5188_ = lean_usize_add(v_i_5144_, v___x_5187_);
v_i_5144_ = v___x_5188_;
v_b_5145_ = v___x_5186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg___boxed(lean_object* v_as_5191_, lean_object* v_sz_5192_, lean_object* v_i_5193_, lean_object* v_b_5194_, lean_object* v___y_5195_, lean_object* v___y_5196_){
_start:
{
size_t v_sz_boxed_5197_; size_t v_i_boxed_5198_; lean_object* v_res_5199_; 
v_sz_boxed_5197_ = lean_unbox_usize(v_sz_5192_);
lean_dec(v_sz_5192_);
v_i_boxed_5198_ = lean_unbox_usize(v_i_5193_);
lean_dec(v_i_5193_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg(v_as_5191_, v_sz_boxed_5197_, v_i_boxed_5198_, v_b_5194_, v___y_5195_);
v_res_5199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5199_, 0, _res.v0);
}
lean_dec_ref(v___y_5195_);
lean_dec_ref(v_as_5191_);
return v_res_5199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0(lean_object* v_as_5200_, size_t v_sz_5201_, size_t v_i_5202_, lean_object* v_b_5203_, lean_object* v___y_5204_, lean_object* v___y_5205_, lean_object* v___y_5206_, lean_object* v___y_5207_, lean_object* v___y_5208_, lean_object* v___y_5209_, lean_object* v___y_5210_){
_start:
{
uint8_t v___x_5212_; 
v___x_5212_ = lean_usize_dec_lt(v_i_5202_, v_sz_5201_);
if (v___x_5212_ == 0)
{
uint8_t v_tag_5213_; 
v_tag_5213_ = 0;
struct lean_results_1 _res = {v_b_5203_, v_tag_5213_};
return _res;
}
else
{
lean_object* v_ref_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v_a_5217_; uint8_t v___x_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; lean_object* v___x_5223_; lean_object* v___x_5224_; lean_object* v___x_5225_; lean_object* v___x_5226_; lean_object* v___x_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; lean_object* v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; lean_object* v___x_5249_; lean_object* v___x_5250_; size_t v___x_5251_; size_t v___x_5252_; 
v_ref_5214_ = lean_ctor_get(v___y_5209_, 2);
v___x_5215_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
v___x_5216_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__4));
v_a_5217_ = lean_array_uget_borrowed(v_as_5200_, v_i_5202_);
v___x_5218_ = 0;
v___x_5219_ = l_Lean_SourceInfo_fromRef(v_ref_5214_, v___x_5218_);
v___x_5220_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5221_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__6));
v___x_5222_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__1));
v___x_5223_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc_n(v___x_5219_, 17);
v___x_5224_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5224_, 0, v___x_5219_);
lean_ctor_set(v___x_5224_, 1, v___x_5223_);
v___x_5225_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_5226_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5226_, 0, v___x_5219_);
lean_ctor_set(v___x_5226_, 1, v___x_5225_);
v___x_5227_ = l_Lean_Syntax_node1(v___x_5219_, v___x_5220_, v___x_5226_);
v___x_5228_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_5229_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5229_, 0, v___x_5219_);
lean_ctor_set(v___x_5229_, 1, v___x_5220_);
lean_ctor_set(v___x_5229_, 2, v___x_5228_);
lean_inc_ref_n(v___x_5229_, 3);
v___x_5230_ = l_Lean_Syntax_node1(v___x_5219_, v___x_5215_, v___x_5229_);
v___x_5231_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__4));
v___x_5232_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__8));
v___x_5233_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc_n(v_a_5217_, 2);
v___x_5234_ = l_Lean_Syntax_node1(v___x_5219_, v___x_5233_, v_a_5217_);
v___x_5235_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5236_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5236_, 0, v___x_5219_);
lean_ctor_set(v___x_5236_, 1, v___x_5235_);
v___x_5237_ = l_Lean_Syntax_node5(v___x_5219_, v___x_5232_, v___x_5234_, v___x_5229_, v___x_5229_, v___x_5236_, v_a_5217_);
v___x_5238_ = l_Lean_Syntax_node1(v___x_5219_, v___x_5231_, v___x_5237_);
v___x_5239_ = l_Lean_Syntax_node4(v___x_5219_, v___x_5222_, v___x_5224_, v___x_5227_, v___x_5230_, v___x_5238_);
v___x_5240_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__7));
v___x_5241_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5241_, 0, v___x_5219_);
lean_ctor_set(v___x_5241_, 1, v___x_5240_);
v___x_5242_ = l_Lean_Syntax_node1(v___x_5219_, v___x_5220_, v___x_5241_);
v___x_5243_ = l_Lean_Syntax_node2(v___x_5219_, v___x_5221_, v___x_5239_, v___x_5242_);
v___x_5244_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__1));
v___x_5245_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__2));
v___x_5246_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5246_, 0, v___x_5219_);
lean_ctor_set(v___x_5246_, 1, v___x_5245_);
v___x_5247_ = l_Lean_Syntax_node2(v___x_5219_, v___x_5244_, v___x_5246_, v_b_5203_);
v___x_5248_ = l_Lean_Syntax_node2(v___x_5219_, v___x_5221_, v___x_5247_, v___x_5229_);
v___x_5249_ = l_Lean_Syntax_node2(v___x_5219_, v___x_5220_, v___x_5243_, v___x_5248_);
v___x_5250_ = l_Lean_Syntax_node1(v___x_5219_, v___x_5216_, v___x_5249_);
v___x_5251_ = ((size_t)1ULL);
v___x_5252_ = lean_usize_add(v_i_5202_, v___x_5251_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg(v_as_5200_, v_sz_5201_, v___x_5252_, v___x_5250_, v___y_5209_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0___boxed(lean_object* v_as_5255_, lean_object* v_sz_5256_, lean_object* v_i_5257_, lean_object* v_b_5258_, lean_object* v___y_5259_, lean_object* v___y_5260_, lean_object* v___y_5261_, lean_object* v___y_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_){
_start:
{
size_t v_sz_boxed_5267_; size_t v_i_boxed_5268_; lean_object* v_res_5269_; 
v_sz_boxed_5267_ = lean_unbox_usize(v_sz_5256_);
lean_dec(v_sz_5256_);
v_i_boxed_5268_ = lean_unbox_usize(v_i_5257_);
lean_dec(v_i_5257_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0(v_as_5255_, v_sz_boxed_5267_, v_i_boxed_5268_, v_b_5258_, v___y_5259_, v___y_5260_, v___y_5261_, v___y_5262_, v___y_5263_, v___y_5264_, v___y_5265_);
v_res_5269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5269_, 0, _res.v0);
}
lean_dec(v___y_5265_);
lean_dec_ref(v___y_5264_);
lean_dec(v___y_5263_);
lean_dec_ref(v___y_5262_);
lean_dec(v___y_5261_);
lean_dec_ref(v___y_5260_);
lean_dec_ref(v___y_5259_);
lean_dec_ref(v_as_5255_);
return v_res_5269_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetElse___closed__11(void){
_start:
{
lean_object* v___x_5309_; lean_object* v___x_5310_; 
v___x_5309_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__10));
v___x_5310_ = l_String_toRawSubstring_x27(v___x_5309_);
return v___x_5310_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetElse___closed__18(void){
_start:
{
lean_object* v___x_5324_; lean_object* v___x_5325_; 
v___x_5324_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__17));
v___x_5325_ = l_String_toRawSubstring_x27(v___x_5324_);
return v___x_5325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetElse(lean_object* v_stx_5342_, lean_object* v_dec_5343_, lean_object* v_a_5344_, lean_object* v_a_5345_, lean_object* v_a_5346_, lean_object* v_a_5347_, lean_object* v_a_5348_, lean_object* v_a_5349_, lean_object* v_a_5350_){
_start:
{
lean_object* v___x_5352_; uint8_t v___x_5353_; 
v___x_5352_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__1));
lean_inc(v_stx_5342_);
v___x_5353_ = l_Lean_Syntax_isOfKind(v_stx_5342_, v___x_5352_);
if (v___x_5353_ == 0)
{
lean_dec_ref(v_dec_5343_);
lean_dec(v_stx_5342_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___y_5357_; lean_object* v___y_5358_; lean_object* v___y_5359_; lean_object* v___y_5360_; uint8_t v___y_5361_; lean_object* v_body_5362_; lean_object* v___y_5363_; lean_object* v___y_5364_; lean_object* v___y_5365_; lean_object* v___y_5366_; lean_object* v___y_5367_; lean_object* v___y_5368_; lean_object* v___y_5369_; lean_object* v___y_5445_; lean_object* v___y_5446_; lean_object* v___y_5447_; lean_object* v___y_5448_; lean_object* v___y_5449_; lean_object* v___y_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5457_; uint8_t v___y_5458_; lean_object* v_a_5459_; lean_object* v___y_5466_; lean_object* v___y_5467_; lean_object* v___y_5468_; lean_object* v___y_5469_; lean_object* v___y_5470_; lean_object* v___y_5471_; lean_object* v___y_5472_; lean_object* v___y_5473_; lean_object* v___y_5474_; lean_object* v___y_5475_; lean_object* v___y_5476_; lean_object* v___y_5477_; lean_object* v___y_5478_; lean_object* v_mutTk_x3f_5525_; lean_object* v___y_5526_; lean_object* v___y_5527_; lean_object* v___y_5528_; lean_object* v___y_5529_; lean_object* v___y_5530_; lean_object* v___y_5531_; lean_object* v___y_5532_; lean_object* v___x_5557_; lean_object* v___x_5558_; uint8_t v___x_5559_; 
v___x_5557_ = lean_unsigned_to_nat(1u);
v___x_5558_ = l_Lean_Syntax_getArg(v_stx_5342_, v___x_5557_);
v___x_5559_ = l_Lean_Syntax_isNone(v___x_5558_);
if (v___x_5559_ == 0)
{
uint8_t v___x_5560_; 
lean_inc(v___x_5558_);
v___x_5560_ = l_Lean_Syntax_matchesNull(v___x_5558_, v___x_5557_);
if (v___x_5560_ == 0)
{
lean_dec(v___x_5558_);
lean_dec_ref(v_dec_5343_);
lean_dec(v_stx_5342_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5563_; lean_object* v_mutTk_x3f_5564_; lean_object* v___x_5565_; 
v___x_5563_ = lean_unsigned_to_nat(0u);
v_mutTk_x3f_5564_ = l_Lean_Syntax_getArg(v___x_5558_, v___x_5563_);
lean_dec(v___x_5558_);
v___x_5565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5565_, 0, v_mutTk_x3f_5564_);
v_mutTk_x3f_5525_ = v___x_5565_;
v___y_5526_ = v_a_5344_;
v___y_5527_ = v_a_5345_;
v___y_5528_ = v_a_5346_;
v___y_5529_ = v_a_5347_;
v___y_5530_ = v_a_5348_;
v___y_5531_ = v_a_5349_;
v___y_5532_ = v_a_5350_;
goto v___jp_5524_;
}
}
else
{
lean_object* v___x_5566_; 
lean_dec(v___x_5558_);
v___x_5566_ = lean_box(0);
v_mutTk_x3f_5525_ = v___x_5566_;
v___y_5526_ = v_a_5344_;
v___y_5527_ = v_a_5345_;
v___y_5528_ = v_a_5346_;
v___y_5529_ = v_a_5347_;
v___y_5530_ = v_a_5348_;
v___y_5531_ = v_a_5349_;
v___y_5532_ = v_a_5350_;
goto v___jp_5524_;
}
v___jp_5356_:
{
lean_object* v_eq_x3f_5370_; 
v_eq_x3f_5370_ = lean_ctor_get(v___y_5358_, 0);
lean_inc(v_eq_x3f_5370_);
lean_dec_ref(v___y_5358_);
if (lean_obj_tag(v_eq_x3f_5370_) == 1)
{
lean_object* v_val_5371_; lean_object* v_ref_5372_; lean_object* v___x_5373_; lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; lean_object* v___x_5402_; lean_object* v___x_5403_; lean_object* v___x_5404_; lean_object* v___x_5405_; lean_object* v___x_5406_; 
v_val_5371_ = lean_ctor_get(v_eq_x3f_5370_, 0);
lean_inc(v_val_5371_);
lean_dec_ref_known(v_eq_x3f_5370_, 1);
v_ref_5372_ = lean_ctor_get(v___y_5368_, 2);
v___x_5373_ = l_Lean_SourceInfo_fromRef(v_ref_5372_, v___y_5361_);
v___x_5374_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__3));
v___x_5375_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10));
lean_inc_n(v___x_5373_, 19);
v___x_5376_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5376_, 0, v___x_5373_);
lean_ctor_set(v___x_5376_, 1, v___x_5375_);
v___x_5377_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5378_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_5379_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5379_, 0, v___x_5373_);
lean_ctor_set(v___x_5379_, 1, v___x_5377_);
lean_ctor_set(v___x_5379_, 2, v___x_5378_);
v___x_5380_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__4));
v___x_5381_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__36));
v___x_5382_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5382_, 0, v___x_5373_);
lean_ctor_set(v___x_5382_, 1, v___x_5381_);
v___x_5383_ = l_Lean_Syntax_node2(v___x_5373_, v___x_5377_, v_val_5371_, v___x_5382_);
v___x_5384_ = l_Lean_Syntax_node2(v___x_5373_, v___x_5380_, v___x_5383_, v___y_5359_);
v___x_5385_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5377_, v___x_5384_);
v___x_5386_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12));
v___x_5387_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5387_, 0, v___x_5373_);
lean_ctor_set(v___x_5387_, 1, v___x_5386_);
v___x_5388_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__5));
v___x_5389_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__6));
v___x_5390_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15));
v___x_5391_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5391_, 0, v___x_5373_);
lean_ctor_set(v___x_5391_, 1, v___x_5390_);
v___x_5392_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5377_, v___y_5360_);
v___x_5393_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5377_, v___x_5392_);
v___x_5394_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16));
v___x_5395_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5395_, 0, v___x_5373_);
lean_ctor_set(v___x_5395_, 1, v___x_5394_);
lean_inc_ref(v___x_5395_);
lean_inc_ref(v___x_5391_);
v___x_5396_ = l_Lean_Syntax_node4(v___x_5373_, v___x_5389_, v___x_5391_, v___x_5393_, v___x_5395_, v_body_5362_);
v___x_5397_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__7));
v___x_5398_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__21));
v___x_5399_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5399_, 0, v___x_5373_);
lean_ctor_set(v___x_5399_, 1, v___x_5398_);
v___x_5400_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5397_, v___x_5399_);
v___x_5401_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5377_, v___x_5400_);
v___x_5402_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5377_, v___x_5401_);
v___x_5403_ = l_Lean_Syntax_node4(v___x_5373_, v___x_5389_, v___x_5391_, v___x_5402_, v___x_5395_, v___y_5357_);
v___x_5404_ = l_Lean_Syntax_node2(v___x_5373_, v___x_5377_, v___x_5396_, v___x_5403_);
v___x_5405_ = l_Lean_Syntax_node1(v___x_5373_, v___x_5388_, v___x_5404_);
lean_inc_ref_n(v___x_5379_, 2);
v___x_5406_ = l_Lean_Syntax_node7(v___x_5373_, v___x_5374_, v___x_5376_, v___x_5379_, v___x_5379_, v___x_5379_, v___x_5385_, v___x_5387_, v___x_5405_);
return l_Lean_Elab_Do_elabDoElem(v___x_5406_, v_dec_5343_, v___x_5353_, v___y_5363_, v___y_5364_, v___y_5365_, v___y_5366_, v___y_5367_, v___y_5368_, v___y_5369_);
}
else
{
lean_object* v_ref_5409_; lean_object* v___y_5410_; uint8_t v___y_5411_; lean_object* v___x_5412_; lean_object* v___x_5413_; lean_object* v___x_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; lean_object* v___x_5425_; lean_object* v___x_5426_; lean_object* v___x_5427_; lean_object* v___x_5428_; lean_object* v___x_5429_; lean_object* v___x_5430_; lean_object* v___x_5431_; lean_object* v___x_5432_; lean_object* v___x_5433_; lean_object* v___x_5434_; lean_object* v___x_5435_; lean_object* v___x_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; 
lean_dec(v_eq_x3f_5370_);
v_ref_5409_ = lean_ctor_get(v___y_5368_, 2);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetElse___lam__0(v_ref_5409_, v___y_5363_, v___y_5364_, v___y_5365_, v___y_5366_, v___y_5367_, v___y_5368_, v___y_5369_);
v___y_5410_ = _res.v0;
v___y_5411_ = _res.v1;
}
v___x_5412_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__3));
v___x_5413_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__10));
lean_inc_n(v___y_5410_, 17);
v___x_5414_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5414_, 0, v___y_5410_);
lean_ctor_set(v___x_5414_, 1, v___x_5413_);
v___x_5415_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5416_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_5417_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5417_, 0, v___y_5410_);
lean_ctor_set(v___x_5417_, 1, v___x_5415_);
lean_ctor_set(v___x_5417_, 2, v___x_5416_);
v___x_5418_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__4));
lean_inc_ref_n(v___x_5417_, 3);
v___x_5419_ = l_Lean_Syntax_node2(v___y_5410_, v___x_5418_, v___x_5417_, v___y_5359_);
v___x_5420_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5415_, v___x_5419_);
v___x_5421_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__12));
v___x_5422_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5422_, 0, v___y_5410_);
lean_ctor_set(v___x_5422_, 1, v___x_5421_);
v___x_5423_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__5));
v___x_5424_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__6));
v___x_5425_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15));
v___x_5426_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5426_, 0, v___y_5410_);
lean_ctor_set(v___x_5426_, 1, v___x_5425_);
v___x_5427_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5415_, v___y_5360_);
v___x_5428_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5415_, v___x_5427_);
v___x_5429_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__16));
v___x_5430_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5430_, 0, v___y_5410_);
lean_ctor_set(v___x_5430_, 1, v___x_5429_);
lean_inc_ref(v___x_5430_);
lean_inc_ref(v___x_5426_);
v___x_5431_ = l_Lean_Syntax_node4(v___y_5410_, v___x_5424_, v___x_5426_, v___x_5428_, v___x_5430_, v_body_5362_);
v___x_5432_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__7));
v___x_5433_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__21));
v___x_5434_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5434_, 0, v___y_5410_);
lean_ctor_set(v___x_5434_, 1, v___x_5433_);
v___x_5435_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5432_, v___x_5434_);
v___x_5436_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5415_, v___x_5435_);
v___x_5437_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5415_, v___x_5436_);
v___x_5438_ = l_Lean_Syntax_node4(v___y_5410_, v___x_5424_, v___x_5426_, v___x_5437_, v___x_5430_, v___y_5357_);
v___x_5439_ = l_Lean_Syntax_node2(v___y_5410_, v___x_5415_, v___x_5431_, v___x_5438_);
v___x_5440_ = l_Lean_Syntax_node1(v___y_5410_, v___x_5423_, v___x_5439_);
v___x_5441_ = l_Lean_Syntax_node7(v___y_5410_, v___x_5412_, v___x_5414_, v___x_5417_, v___x_5417_, v___x_5417_, v___x_5420_, v___x_5422_, v___x_5440_);
return l_Lean_Elab_Do_elabDoElem(v___x_5441_, v_dec_5343_, v___x_5353_, v___y_5363_, v___y_5364_, v___y_5365_, v___y_5366_, v___y_5367_, v___y_5368_, v___y_5369_);
}
}
v___jp_5444_:
{
if (!lean_is_scalar(v___y_5456_))
{
size_t v_sz_5460_; size_t v___x_5461_; lean_object* v___y_5462_; uint8_t v___y_5463_; 
lean_dec_ref_known(v___y_5456_, 1);
v_sz_5460_ = lean_array_size(v___y_5454_);
v___x_5461_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0(v___y_5454_, v_sz_5460_, v___x_5461_, v_a_5459_, v___y_5447_, v___y_5455_, v___y_5450_, v___y_5446_, v___y_5445_, v___y_5449_, v___y_5451_);
v___y_5462_ = _res.v0;
v___y_5463_ = _res.v1;
}
lean_dec_ref(v___y_5454_);
if (v___y_5463_ == 0)
{
v___y_5357_ = v___y_5452_;
v___y_5358_ = v___y_5453_;
v___y_5359_ = v___y_5448_;
v___y_5360_ = v___y_5457_;
v___y_5361_ = v___y_5458_;
v_body_5362_ = v___y_5462_;
v___y_5363_ = v___y_5447_;
v___y_5364_ = v___y_5455_;
v___y_5365_ = v___y_5450_;
v___y_5366_ = v___y_5446_;
v___y_5367_ = v___y_5445_;
v___y_5368_ = v___y_5449_;
v___y_5369_ = v___y_5451_;
goto v___jp_5356_;
}
else
{
uint8_t v_tag_5464_; 
lean_dec(v___y_5457_);
lean_dec_ref(v___y_5453_);
lean_dec(v___y_5452_);
lean_dec(v___y_5448_);
lean_dec_ref(v_dec_5343_);
v_tag_5464_ = 1;
struct lean_results_1 _res = {v___y_5462_, v_tag_5464_};
return _res;
}
}
else
{
lean_dec_ref(v___y_5454_);
v___y_5357_ = v___y_5452_;
v___y_5358_ = v___y_5453_;
v___y_5359_ = v___y_5448_;
v___y_5360_ = v___y_5457_;
v___y_5361_ = v___y_5458_;
v_body_5362_ = v_a_5459_;
v___y_5363_ = v___y_5447_;
v___y_5364_ = v___y_5455_;
v___y_5365_ = v___y_5450_;
v___y_5366_ = v___y_5446_;
v___y_5367_ = v___y_5445_;
v___y_5368_ = v___y_5449_;
v___y_5369_ = v___y_5451_;
goto v___jp_5356_;
}
}
v___jp_5465_:
{
lean_object* v___x_5479_; uint8_t v___x_5480_; lean_object* v___x_5481_; lean_object* v___y_5482_; uint8_t v___y_5483_; 
v___x_5479_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__4));
v___x_5480_ = 0;
v___x_5481_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__4));
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut(v___y_5467_, v___y_5476_, v___x_5481_, v___y_5469_, v___y_5475_, v___y_5472_, v___y_5468_, v___y_5466_, v___y_5471_, v___y_5473_);
v___y_5482_ = _res.v0;
v___y_5483_ = _res.v1;
}
if (v___y_5483_ == 0)
{
lean_object* v___y_5484_; uint8_t v___y_5485_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo(v___y_5482_, v___y_5469_, v___y_5475_, v___y_5472_, v___y_5468_, v___y_5466_, v___y_5471_, v___y_5473_);
v___y_5484_ = _res.v0;
v___y_5485_ = _res.v1;
}
if (v___y_5485_ == 0)
{
lean_object* v___x_5486_; lean_object* v___y_5487_; uint8_t v___y_5488_; 
lean_dec(v___y_5484_);
lean_inc(v___y_5476_);
v___x_5486_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5486_, 0, v___y_5476_);
lean_ctor_set_uint8(v___x_5486_, sizeof(void*)*1, v___x_5480_);
lean_inc(v___y_5477_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_getPatternVarsEx(v___y_5477_, v___y_5475_, v___y_5472_, v___y_5468_, v___y_5466_, v___y_5471_, v___y_5473_);
v___y_5487_ = _res.v0;
v___y_5488_ = _res.v1;
}
if (v___y_5488_ == 0)
{
lean_object* v___y_5489_; uint8_t v___y_5490_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_LetOrReassign_checkMutVars(v___x_5486_, v___y_5487_, v___y_5469_, v___y_5475_, v___y_5472_, v___y_5468_, v___y_5466_, v___y_5471_, v___y_5473_);
v___y_5489_ = _res.v0;
v___y_5490_ = _res.v1;
}
lean_dec_ref_known(v___x_5486_, 1);
if (v___y_5490_ == 0)
{
lean_dec(v___y_5489_);
if (!lean_is_scalar(v___y_5478_))
{
lean_object* v_val_5519_; 
v_val_5519_ = lean_ctor_get(v___y_5478_, 0);
lean_inc(v_val_5519_);
lean_dec_ref_known(v___y_5478_, 1);
v___y_5445_ = v___y_5466_;
v___y_5446_ = v___y_5468_;
v___y_5447_ = v___y_5469_;
v___y_5448_ = v___y_5470_;
v___y_5449_ = v___y_5471_;
v___y_5450_ = v___y_5472_;
v___y_5451_ = v___y_5473_;
v___y_5452_ = v___y_5474_;
v___y_5453_ = v___y_5482_;
v___y_5454_ = v___y_5487_;
v___y_5455_ = v___y_5475_;
v___y_5456_ = v___y_5476_;
v___y_5457_ = v___y_5477_;
v___y_5458_ = v___x_5480_;
v_a_5459_ = v_val_5519_;
goto v___jp_5444_;
}
else
{
lean_object* v_toCold_5491_; lean_object* v_ref_5492_; lean_object* v___y_5493_; uint8_t v___y_5494_; lean_object* v_quotContext_5495_; lean_object* v_currMacroScope_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; lean_object* v___x_5500_; lean_object* v___x_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; lean_object* v___x_5505_; lean_object* v___x_5506_; lean_object* v___x_5507_; lean_object* v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v___x_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; lean_object* v___x_5518_; 
v_toCold_5491_ = lean_ctor_get(v___y_5471_, 0);
v_ref_5492_ = lean_ctor_get(v___y_5471_, 2);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetElse___lam__0(v_ref_5492_, v___y_5469_, v___y_5475_, v___y_5472_, v___y_5468_, v___y_5466_, v___y_5471_, v___y_5473_);
v___y_5493_ = _res.v0;
v___y_5494_ = _res.v1;
}
v_quotContext_5495_ = lean_ctor_get(v_toCold_5491_, 8);
v_currMacroScope_5496_ = lean_ctor_get(v_toCold_5491_, 9);
v___x_5497_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5498_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__6));
v___x_5499_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__9));
v___x_5500_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl___closed__1));
v___x_5501_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetElse___closed__11, &l_Lean_Elab_Do_elabDoLetElse___closed__11_once, _init_l_Lean_Elab_Do_elabDoLetElse___closed__11);
v___x_5502_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__12));
lean_inc_n(v_currMacroScope_5496_, 2);
lean_inc_n(v_quotContext_5495_, 2);
v___x_5503_ = l_Lean_addMacroScope(v_quotContext_5495_, v___x_5502_, v_currMacroScope_5496_);
v___x_5504_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__16));
lean_inc_n(v___y_5493_, 8);
v___x_5505_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5505_, 0, v___y_5493_);
lean_ctor_set(v___x_5505_, 1, v___x_5501_);
lean_ctor_set(v___x_5505_, 2, v___x_5503_);
lean_ctor_set(v___x_5505_, 3, v___x_5504_);
v___x_5506_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetElse___closed__18, &l_Lean_Elab_Do_elabDoLetElse___closed__18_once, _init_l_Lean_Elab_Do_elabDoLetElse___closed__18);
v___x_5507_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__21));
v___x_5508_ = l_Lean_addMacroScope(v_quotContext_5495_, v___x_5507_, v_currMacroScope_5496_);
v___x_5509_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__25));
v___x_5510_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_5510_, 0, v___y_5493_);
lean_ctor_set(v___x_5510_, 1, v___x_5506_);
lean_ctor_set(v___x_5510_, 2, v___x_5508_);
lean_ctor_set(v___x_5510_, 3, v___x_5509_);
v___x_5511_ = l_Lean_Syntax_node1(v___y_5493_, v___x_5497_, v___x_5510_);
v___x_5512_ = l_Lean_Syntax_node2(v___y_5493_, v___x_5500_, v___x_5505_, v___x_5511_);
v___x_5513_ = l_Lean_Syntax_node1(v___y_5493_, v___x_5499_, v___x_5512_);
v___x_5514_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_5515_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5515_, 0, v___y_5493_);
lean_ctor_set(v___x_5515_, 1, v___x_5497_);
lean_ctor_set(v___x_5515_, 2, v___x_5514_);
v___x_5516_ = l_Lean_Syntax_node2(v___y_5493_, v___x_5498_, v___x_5513_, v___x_5515_);
v___x_5517_ = l_Lean_Syntax_node1(v___y_5493_, v___x_5497_, v___x_5516_);
v___x_5518_ = l_Lean_Syntax_node1(v___y_5493_, v___x_5479_, v___x_5517_);
v___y_5445_ = v___y_5466_;
v___y_5446_ = v___y_5468_;
v___y_5447_ = v___y_5469_;
v___y_5448_ = v___y_5470_;
v___y_5449_ = v___y_5471_;
v___y_5450_ = v___y_5472_;
v___y_5451_ = v___y_5473_;
v___y_5452_ = v___y_5474_;
v___y_5453_ = v___y_5482_;
v___y_5454_ = v___y_5487_;
v___y_5455_ = v___y_5475_;
v___y_5456_ = v___y_5476_;
v___y_5457_ = v___y_5477_;
v___y_5458_ = v___x_5480_;
v_a_5459_ = v___x_5518_;
goto v___jp_5444_;
}
}
else
{
uint8_t v_tag_5520_; 
lean_dec(v___y_5487_);
lean_dec(v___y_5482_);
lean_dec(v___y_5478_);
lean_dec(v___y_5477_);
lean_dec(v___y_5476_);
lean_dec(v___y_5474_);
lean_dec(v___y_5470_);
lean_dec_ref(v_dec_5343_);
v_tag_5520_ = 1;
struct lean_results_1 _res = {v___y_5489_, v_tag_5520_};
return _res;
}
}
else
{
uint8_t v_tag_5521_; 
lean_dec_ref_known(v___x_5486_, 1);
lean_dec(v___y_5482_);
lean_dec(v___y_5478_);
lean_dec(v___y_5477_);
lean_dec(v___y_5476_);
lean_dec(v___y_5474_);
lean_dec(v___y_5470_);
lean_dec_ref(v_dec_5343_);
v_tag_5521_ = 1;
struct lean_results_1 _res = {v___y_5487_, v_tag_5521_};
return _res;
}
}
else
{
uint8_t v_tag_5522_; 
lean_dec(v___y_5482_);
lean_dec(v___y_5478_);
lean_dec(v___y_5477_);
lean_dec(v___y_5476_);
lean_dec(v___y_5474_);
lean_dec(v___y_5470_);
lean_dec_ref(v_dec_5343_);
v_tag_5522_ = 1;
struct lean_results_1 _res = {v___y_5484_, v_tag_5522_};
return _res;
}
}
else
{
uint8_t v_tag_5523_; 
lean_dec(v___y_5478_);
lean_dec(v___y_5477_);
lean_dec(v___y_5476_);
lean_dec(v___y_5474_);
lean_dec(v___y_5470_);
lean_dec_ref(v_dec_5343_);
v_tag_5523_ = 1;
struct lean_results_1 _res = {v___y_5482_, v_tag_5523_};
return _res;
}
}
v___jp_5524_:
{
lean_object* v___x_5533_; lean_object* v_cfg_5534_; lean_object* v___x_5535_; uint8_t v___x_5536_; 
v___x_5533_ = lean_unsigned_to_nat(2u);
v_cfg_5534_ = l_Lean_Syntax_getArg(v_stx_5342_, v___x_5533_);
v___x_5535_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
lean_inc(v_cfg_5534_);
v___x_5536_ = l_Lean_Syntax_isOfKind(v_cfg_5534_, v___x_5535_);
if (v___x_5536_ == 0)
{
lean_dec(v_cfg_5534_);
lean_dec(v_mutTk_x3f_5525_);
lean_dec_ref(v_dec_5343_);
lean_dec(v_stx_5342_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5539_; lean_object* v_pattern_5540_; lean_object* v___x_5541_; lean_object* v___x_5542_; lean_object* v___x_5543_; lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; lean_object* v___x_5547_; 
v___x_5539_ = lean_unsigned_to_nat(3u);
v_pattern_5540_ = l_Lean_Syntax_getArg(v_stx_5342_, v___x_5539_);
v___x_5541_ = lean_unsigned_to_nat(5u);
v___x_5542_ = l_Lean_Syntax_getArg(v_stx_5342_, v___x_5541_);
v___x_5543_ = lean_unsigned_to_nat(7u);
v___x_5544_ = l_Lean_Syntax_getArg(v_stx_5342_, v___x_5543_);
v___x_5545_ = lean_unsigned_to_nat(8u);
v___x_5546_ = l_Lean_Syntax_getArg(v_stx_5342_, v___x_5545_);
lean_dec(v_stx_5342_);
v___x_5547_ = l_Lean_Syntax_getOptional_x3f(v___x_5546_);
lean_dec(v___x_5546_);
if (!lean_is_scalar(v___x_5547_))
{
lean_object* v_val_5549_; lean_object* v___x_5551_; uint8_t v_isShared_5552_; uint8_t v_isSharedCheck_5556_; 
v_val_5549_ = lean_ctor_get(v___x_5547_, 0);
v_isSharedCheck_5556_ = !lean_is_exclusive(v___x_5547_);
if (v_isSharedCheck_5556_ == 0)
{
v___x_5551_ = v___x_5547_;
v_isShared_5552_ = v_isSharedCheck_5556_;
goto v_resetjp_5550_;
}
else
{
lean_inc(v_val_5549_);
lean_dec(v___x_5547_);
v___x_5551_ = lean_box(0);
v_isShared_5552_ = v_isSharedCheck_5556_;
goto v_resetjp_5550_;
}
v_resetjp_5550_:
{
lean_object* v___x_5554_; 
if (v_isShared_5552_ == 0)
{
v___x_5554_ = v___x_5551_;
goto v_reusejp_5553_;
}
else
{
lean_object* v_reuseFailAlloc_5555_; 
v_reuseFailAlloc_5555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5555_, 0, v_val_5549_);
v___x_5554_ = v_reuseFailAlloc_5555_;
goto v_reusejp_5553_;
}
v_reusejp_5553_:
{
v___y_5466_ = v___y_5530_;
v___y_5467_ = v_cfg_5534_;
v___y_5468_ = v___y_5529_;
v___y_5469_ = v___y_5526_;
v___y_5470_ = v___x_5542_;
v___y_5471_ = v___y_5531_;
v___y_5472_ = v___y_5528_;
v___y_5473_ = v___y_5532_;
v___y_5474_ = v___x_5544_;
v___y_5475_ = v___y_5527_;
v___y_5476_ = v_mutTk_x3f_5525_;
v___y_5477_ = v_pattern_5540_;
v___y_5478_ = v___x_5554_;
goto v___jp_5465_;
}
}
}
else
{
lean_object* v___x_5548_; 
v___x_5548_ = lean_box(0);
v___y_5466_ = v___y_5530_;
v___y_5467_ = v_cfg_5534_;
v___y_5468_ = v___y_5529_;
v___y_5469_ = v___y_5526_;
v___y_5470_ = v___x_5542_;
v___y_5471_ = v___y_5531_;
v___y_5472_ = v___y_5528_;
v___y_5473_ = v___y_5532_;
v___y_5474_ = v___x_5544_;
v___y_5475_ = v___y_5527_;
v___y_5476_ = v_mutTk_x3f_5525_;
v___y_5477_ = v_pattern_5540_;
v___y_5478_ = v___x_5548_;
goto v___jp_5465_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetElse___boxed(lean_object* v_stx_5567_, lean_object* v_dec_5568_, lean_object* v_a_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_, lean_object* v_a_5573_, lean_object* v_a_5574_, lean_object* v_a_5575_, lean_object* v_a_5576_){
_start:
{
lean_object* v_res_5577_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetElse(v_stx_5567_, v_dec_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_, v_a_5573_, v_a_5574_, v_a_5575_);
v_res_5577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5577_, 0, _res.v0);
}
lean_dec(v_a_5575_);
lean_dec_ref(v_a_5574_);
lean_dec(v_a_5573_);
lean_dec_ref(v_a_5572_);
lean_dec(v_a_5571_);
lean_dec_ref(v_a_5570_);
lean_dec_ref(v_a_5569_);
return v_res_5577_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0(lean_object* v_as_5578_, size_t v_sz_5579_, size_t v_i_5580_, lean_object* v_b_5581_, lean_object* v___y_5582_, lean_object* v___y_5583_, lean_object* v___y_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___redArg(v_as_5578_, v_sz_5579_, v_i_5580_, v_b_5581_, v___y_5587_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0___boxed(lean_object* v_as_5592_, lean_object* v_sz_5593_, lean_object* v_i_5594_, lean_object* v_b_5595_, lean_object* v___y_5596_, lean_object* v___y_5597_, lean_object* v___y_5598_, lean_object* v___y_5599_, lean_object* v___y_5600_, lean_object* v___y_5601_, lean_object* v___y_5602_, lean_object* v___y_5603_){
_start:
{
size_t v_sz_boxed_5604_; size_t v_i_boxed_5605_; lean_object* v_res_5606_; 
v_sz_boxed_5604_ = lean_unbox_usize(v_sz_5593_);
lean_dec(v_sz_5593_);
v_i_boxed_5605_ = lean_unbox_usize(v_i_5594_);
lean_dec(v_i_5594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoLetElse_spec__0_spec__0(v_as_5592_, v_sz_boxed_5604_, v_i_boxed_5605_, v_b_5595_, v___y_5596_, v___y_5597_, v___y_5598_, v___y_5599_, v___y_5600_, v___y_5601_, v___y_5602_);
v_res_5606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5606_, 0, _res.v0);
}
lean_dec(v___y_5602_);
lean_dec_ref(v___y_5601_);
lean_dec(v___y_5600_);
lean_dec_ref(v___y_5599_);
lean_dec(v___y_5598_);
lean_dec_ref(v___y_5597_);
lean_dec_ref(v___y_5596_);
lean_dec_ref(v_as_5592_);
return v_res_5606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1(){
_start:
{
lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; 
v___x_5614_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_5615_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__1));
v___x_5616_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___closed__1));
v___x_5617_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetElse___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_5614_, v___x_5615_, v___x_5616_, v___x_5617_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___boxed(lean_object* v_a_5620_){
_start:
{
lean_object* v_res_5621_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1();
v_res_5621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5621_, 0, _res.v0);
}
return v_res_5621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetArrow___lam__0(lean_object* v_otherwise_x3f_5622_, uint8_t v___x_5623_, lean_object* v___x_5624_, lean_object* v___x_5625_, lean_object* v___x_5626_, lean_object* v___x_5627_, lean_object* v___x_5628_, lean_object* v___x_5629_, lean_object* v_dec_5630_, uint8_t v___x_5631_, lean_object* v_mutTk_x3f_5632_, lean_object* v___x_5633_, lean_object* v___y_5634_, lean_object* v___y_5635_, lean_object* v___y_5636_, lean_object* v___y_5637_, lean_object* v___y_5638_, lean_object* v___y_5639_, lean_object* v___y_5640_, lean_object* v___y_5641_){
_start:
{
if (!lean_is_scalar(v_otherwise_x3f_5622_))
{
lean_object* v_val_5674_; lean_object* v_ref_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; lean_object* v___y_5684_; lean_object* v___y_5685_; lean_object* v___y_5686_; lean_object* v___y_5687_; lean_object* v___y_5688_; lean_object* v___y_5706_; 
v_val_5674_ = lean_ctor_get(v_otherwise_x3f_5622_, 0);
lean_inc(v_val_5674_);
lean_dec_ref_known(v_otherwise_x3f_5622_, 1);
v_ref_5675_ = lean_ctor_get(v___y_5640_, 2);
v___x_5676_ = l_Lean_SourceInfo_fromRef(v_ref_5675_, v___x_5623_);
v___x_5677_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__0));
v___x_5678_ = l_Lean_Name_mkStr4(v___x_5624_, v___x_5625_, v___x_5626_, v___x_5677_);
v___x_5679_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc(v___x_5676_);
v___x_5680_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5680_, 0, v___x_5676_);
lean_ctor_set(v___x_5680_, 1, v___x_5679_);
v___x_5681_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5682_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
if (lean_obj_tag(v_mutTk_x3f_5632_) == 1)
{
lean_object* v_val_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; lean_object* v___x_5722_; lean_object* v___x_5723_; 
v_val_5719_ = lean_ctor_get(v_mutTk_x3f_5632_, 0);
v___x_5720_ = l_Lean_SourceInfo_fromRef(v_val_5719_, v___x_5631_);
v___x_5721_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_5722_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5722_, 0, v___x_5720_);
lean_ctor_set(v___x_5722_, 1, v___x_5721_);
v___x_5723_ = l_Array_mkArray1___redArg(v___x_5722_);
v___y_5706_ = v___x_5723_;
goto v___jp_5705_;
}
else
{
lean_object* v___x_5724_; 
v___x_5724_ = lean_mk_empty_array_with_capacity(v___x_5633_);
v___y_5706_ = v___x_5724_;
goto v___jp_5705_;
}
v___jp_5683_:
{
lean_object* v___x_5689_; lean_object* v___x_5690_; lean_object* v___x_5691_; lean_object* v___x_5692_; lean_object* v___x_5693_; lean_object* v___x_5694_; lean_object* v___x_5695_; lean_object* v___x_5696_; lean_object* v___x_5697_; lean_object* v___x_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; 
v___x_5689_ = l_Array_append___redArg(v___x_5682_, v___y_5688_);
lean_dec_ref(v___y_5688_);
lean_inc(v___x_5676_);
v___x_5690_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5690_, 0, v___x_5676_);
lean_ctor_set(v___x_5690_, 1, v___x_5681_);
lean_ctor_set(v___x_5690_, 2, v___x_5689_);
v___x_5691_ = lean_unsigned_to_nat(9u);
v___x_5692_ = lean_mk_empty_array_with_capacity(v___x_5691_);
v___x_5693_ = lean_array_push(v___x_5692_, v___x_5680_);
v___x_5694_ = lean_array_push(v___x_5693_, v___y_5687_);
v___x_5695_ = lean_array_push(v___x_5694_, v___y_5686_);
v___x_5696_ = lean_array_push(v___x_5695_, v___x_5628_);
v___x_5697_ = lean_array_push(v___x_5696_, v___y_5684_);
v___x_5698_ = lean_array_push(v___x_5697_, v___x_5629_);
v___x_5699_ = lean_array_push(v___x_5698_, v___y_5685_);
v___x_5700_ = lean_array_push(v___x_5699_, v_val_5674_);
v___x_5701_ = lean_array_push(v___x_5700_, v___x_5690_);
v___x_5702_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5702_, 0, v___x_5676_);
lean_ctor_set(v___x_5702_, 1, v___x_5678_);
lean_ctor_set(v___x_5702_, 2, v___x_5701_);
return l_Lean_Elab_Do_elabDoElem(v___x_5702_, v_dec_5630_, v___x_5631_, v___y_5635_, v___y_5636_, v___y_5637_, v___y_5638_, v___y_5639_, v___y_5640_, v___y_5641_);
}
v___jp_5705_:
{
lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; 
v___x_5707_ = l_Array_append___redArg(v___x_5682_, v___y_5706_);
lean_dec_ref(v___y_5706_);
lean_inc_n(v___x_5676_, 5);
v___x_5708_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5708_, 0, v___x_5676_);
lean_ctor_set(v___x_5708_, 1, v___x_5681_);
lean_ctor_set(v___x_5708_, 2, v___x_5707_);
v___x_5709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5709_, 0, v___x_5676_);
lean_ctor_set(v___x_5709_, 1, v___x_5681_);
lean_ctor_set(v___x_5709_, 2, v___x_5682_);
v___x_5710_ = l_Lean_Syntax_node1(v___x_5676_, v___x_5627_, v___x_5709_);
v___x_5711_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5712_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5712_, 0, v___x_5676_);
lean_ctor_set(v___x_5712_, 1, v___x_5711_);
v___x_5713_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15));
v___x_5714_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5714_, 0, v___x_5676_);
lean_ctor_set(v___x_5714_, 1, v___x_5713_);
if (!lean_is_scalar(v___y_5634_))
{
lean_object* v_val_5716_; lean_object* v___x_5717_; lean_object* v___x_5718_; 
v_val_5716_ = lean_ctor_get(v___y_5634_, 0);
lean_inc(v_val_5716_);
lean_dec_ref_known(v___y_5634_, 1);
v___x_5717_ = lean_mk_empty_array_with_capacity(v___x_5633_);
v___x_5718_ = lean_array_push(v___x_5717_, v_val_5716_);
v___y_5684_ = v___x_5712_;
v___y_5685_ = v___x_5714_;
v___y_5686_ = v___x_5710_;
v___y_5687_ = v___x_5708_;
v___y_5688_ = v___x_5718_;
goto v___jp_5683_;
}
else
{
lean_object* v___x_5715_; 
v___x_5715_ = lean_mk_empty_array_with_capacity(v___x_5633_);
v___y_5684_ = v___x_5712_;
v___y_5685_ = v___x_5714_;
v___y_5686_ = v___x_5710_;
v___y_5687_ = v___x_5708_;
v___y_5688_ = v___x_5715_;
goto v___jp_5683_;
}
}
}
else
{
lean_object* v_ref_5643_; lean_object* v___x_5644_; lean_object* v___x_5645_; lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5648_; lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___y_5652_; 
lean_dec(v___y_5634_);
v_ref_5643_ = lean_ctor_get(v___y_5640_, 2);
v___x_5644_ = l_Lean_SourceInfo_fromRef(v_ref_5643_, v___x_5623_);
v___x_5645_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__0));
lean_inc_ref(v___x_5626_);
lean_inc_ref(v___x_5625_);
lean_inc_ref(v___x_5624_);
v___x_5646_ = l_Lean_Name_mkStr4(v___x_5624_, v___x_5625_, v___x_5626_, v___x_5645_);
v___x_5647_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc(v___x_5644_);
v___x_5648_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5648_, 0, v___x_5644_);
lean_ctor_set(v___x_5648_, 1, v___x_5647_);
v___x_5649_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5650_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
if (lean_obj_tag(v_mutTk_x3f_5632_) == 1)
{
lean_object* v_val_5668_; lean_object* v___x_5669_; lean_object* v___x_5670_; lean_object* v___x_5671_; lean_object* v___x_5672_; 
v_val_5668_ = lean_ctor_get(v_mutTk_x3f_5632_, 0);
v___x_5669_ = l_Lean_SourceInfo_fromRef(v_val_5668_, v___x_5631_);
v___x_5670_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_5671_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5671_, 0, v___x_5669_);
lean_ctor_set(v___x_5671_, 1, v___x_5670_);
v___x_5672_ = l_Array_mkArray1___redArg(v___x_5671_);
v___y_5652_ = v___x_5672_;
goto v___jp_5651_;
}
else
{
lean_object* v___x_5673_; 
v___x_5673_ = lean_mk_empty_array_with_capacity(v___x_5633_);
v___y_5652_ = v___x_5673_;
goto v___jp_5651_;
}
v___jp_5651_:
{
lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; lean_object* v___x_5660_; lean_object* v___x_5661_; lean_object* v___x_5662_; lean_object* v___x_5663_; lean_object* v___x_5664_; lean_object* v___x_5665_; 
v___x_5653_ = l_Array_append___redArg(v___x_5650_, v___y_5652_);
lean_dec_ref(v___y_5652_);
lean_inc_n(v___x_5644_, 6);
v___x_5654_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5654_, 0, v___x_5644_);
lean_ctor_set(v___x_5654_, 1, v___x_5649_);
lean_ctor_set(v___x_5654_, 2, v___x_5653_);
v___x_5655_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5644_);
lean_ctor_set(v___x_5655_, 1, v___x_5649_);
lean_ctor_set(v___x_5655_, 2, v___x_5650_);
lean_inc_ref_n(v___x_5655_, 2);
v___x_5656_ = l_Lean_Syntax_node1(v___x_5644_, v___x_5627_, v___x_5655_);
v___x_5657_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__3));
lean_inc_ref(v___x_5626_);
lean_inc_ref(v___x_5625_);
lean_inc_ref(v___x_5624_);
v___x_5658_ = l_Lean_Name_mkStr4(v___x_5624_, v___x_5625_, v___x_5626_, v___x_5657_);
v___x_5659_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__9));
v___x_5660_ = l_Lean_Name_mkStr4(v___x_5624_, v___x_5625_, v___x_5626_, v___x_5659_);
v___x_5661_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5662_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5662_, 0, v___x_5644_);
lean_ctor_set(v___x_5662_, 1, v___x_5661_);
v___x_5663_ = l_Lean_Syntax_node5(v___x_5644_, v___x_5660_, v___x_5628_, v___x_5655_, v___x_5655_, v___x_5662_, v___x_5629_);
v___x_5664_ = l_Lean_Syntax_node1(v___x_5644_, v___x_5658_, v___x_5663_);
v___x_5665_ = l_Lean_Syntax_node4(v___x_5644_, v___x_5646_, v___x_5648_, v___x_5654_, v___x_5656_, v___x_5664_);
return l_Lean_Elab_Do_elabDoElem(v___x_5665_, v_dec_5630_, v___x_5631_, v___y_5635_, v___y_5636_, v___y_5637_, v___y_5638_, v___y_5639_, v___y_5640_, v___y_5641_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetArrow___lam__0___boxed(lean_object** _args){
lean_object* v_otherwise_x3f_5725_ = _args[0];
lean_object* v___x_5726_ = _args[1];
lean_object* v___x_5727_ = _args[2];
lean_object* v___x_5728_ = _args[3];
lean_object* v___x_5729_ = _args[4];
lean_object* v___x_5730_ = _args[5];
lean_object* v___x_5731_ = _args[6];
lean_object* v___x_5732_ = _args[7];
lean_object* v_dec_5733_ = _args[8];
lean_object* v___x_5734_ = _args[9];
lean_object* v_mutTk_x3f_5735_ = _args[10];
lean_object* v___x_5736_ = _args[11];
lean_object* v___y_5737_ = _args[12];
lean_object* v___y_5738_ = _args[13];
lean_object* v___y_5739_ = _args[14];
lean_object* v___y_5740_ = _args[15];
lean_object* v___y_5741_ = _args[16];
lean_object* v___y_5742_ = _args[17];
lean_object* v___y_5743_ = _args[18];
lean_object* v___y_5744_ = _args[19];
lean_object* v___y_5745_ = _args[20];
_start:
{
uint8_t v___x_20154__boxed_5746_; uint8_t v___x_20161__boxed_5747_; lean_object* v_res_5748_; 
v___x_20154__boxed_5746_ = lean_unbox(v___x_5726_);
v___x_20161__boxed_5747_ = lean_unbox(v___x_5734_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetArrow___lam__0(v_otherwise_x3f_5725_, v___x_20154__boxed_5746_, v___x_5727_, v___x_5728_, v___x_5729_, v___x_5730_, v___x_5731_, v___x_5732_, v_dec_5733_, v___x_20161__boxed_5747_, v_mutTk_x3f_5735_, v___x_5736_, v___y_5737_, v___y_5738_, v___y_5739_, v___y_5740_, v___y_5741_, v___y_5742_, v___y_5743_, v___y_5744_);
v_res_5748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5748_, 0, _res.v0);
}
lean_dec(v___y_5744_);
lean_dec_ref(v___y_5743_);
lean_dec(v___y_5742_);
lean_dec_ref(v___y_5741_);
lean_dec(v___y_5740_);
lean_dec_ref(v___y_5739_);
lean_dec_ref(v___y_5738_);
lean_dec(v___x_5736_);
lean_dec(v_mutTk_x3f_5735_);
return v_res_5748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetArrow___lam__1(lean_object* v_otherwise_x3f_5749_, uint8_t v___x_5750_, lean_object* v___x_5751_, lean_object* v___x_5752_, lean_object* v___x_5753_, lean_object* v___x_5754_, lean_object* v___x_5755_, lean_object* v___x_5756_, lean_object* v_dec_5757_, uint8_t v___x_5758_, lean_object* v_mutTk_x3f_5759_, lean_object* v___x_5760_, lean_object* v___y_5761_, lean_object* v___y_5762_, lean_object* v___y_5763_, lean_object* v___y_5764_, lean_object* v___y_5765_, lean_object* v___y_5766_, lean_object* v___y_5767_, lean_object* v___y_5768_){
_start:
{
if (!lean_is_scalar(v_otherwise_x3f_5749_))
{
lean_object* v_val_5801_; lean_object* v_ref_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___y_5811_; lean_object* v___y_5812_; lean_object* v___y_5813_; lean_object* v___y_5814_; lean_object* v___y_5815_; lean_object* v___y_5833_; 
v_val_5801_ = lean_ctor_get(v_otherwise_x3f_5749_, 0);
lean_inc(v_val_5801_);
lean_dec_ref_known(v_otherwise_x3f_5749_, 1);
v_ref_5802_ = lean_ctor_get(v___y_5767_, 2);
v___x_5803_ = l_Lean_SourceInfo_fromRef(v_ref_5802_, v___x_5750_);
v___x_5804_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__0));
v___x_5805_ = l_Lean_Name_mkStr4(v___x_5751_, v___x_5752_, v___x_5753_, v___x_5804_);
v___x_5806_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc(v___x_5803_);
v___x_5807_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5807_, 0, v___x_5803_);
lean_ctor_set(v___x_5807_, 1, v___x_5806_);
v___x_5808_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5809_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
if (lean_obj_tag(v_mutTk_x3f_5759_) == 1)
{
lean_object* v_val_5846_; lean_object* v___x_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; 
v_val_5846_ = lean_ctor_get(v_mutTk_x3f_5759_, 0);
v___x_5847_ = l_Lean_SourceInfo_fromRef(v_val_5846_, v___x_5758_);
v___x_5848_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_5849_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5849_, 0, v___x_5847_);
lean_ctor_set(v___x_5849_, 1, v___x_5848_);
v___x_5850_ = l_Array_mkArray1___redArg(v___x_5849_);
v___y_5833_ = v___x_5850_;
goto v___jp_5832_;
}
else
{
lean_object* v___x_5851_; 
v___x_5851_ = lean_mk_empty_array_with_capacity(v___x_5760_);
v___y_5833_ = v___x_5851_;
goto v___jp_5832_;
}
v___jp_5810_:
{
lean_object* v___x_5816_; lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; 
v___x_5816_ = l_Array_append___redArg(v___x_5809_, v___y_5815_);
lean_dec_ref(v___y_5815_);
lean_inc(v___x_5803_);
v___x_5817_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5817_, 0, v___x_5803_);
lean_ctor_set(v___x_5817_, 1, v___x_5808_);
lean_ctor_set(v___x_5817_, 2, v___x_5816_);
v___x_5818_ = lean_unsigned_to_nat(9u);
v___x_5819_ = lean_mk_empty_array_with_capacity(v___x_5818_);
v___x_5820_ = lean_array_push(v___x_5819_, v___x_5807_);
v___x_5821_ = lean_array_push(v___x_5820_, v___y_5813_);
v___x_5822_ = lean_array_push(v___x_5821_, v___y_5812_);
v___x_5823_ = lean_array_push(v___x_5822_, v___x_5755_);
v___x_5824_ = lean_array_push(v___x_5823_, v___y_5811_);
v___x_5825_ = lean_array_push(v___x_5824_, v___x_5756_);
v___x_5826_ = lean_array_push(v___x_5825_, v___y_5814_);
v___x_5827_ = lean_array_push(v___x_5826_, v_val_5801_);
v___x_5828_ = lean_array_push(v___x_5827_, v___x_5817_);
v___x_5829_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5829_, 0, v___x_5803_);
lean_ctor_set(v___x_5829_, 1, v___x_5805_);
lean_ctor_set(v___x_5829_, 2, v___x_5828_);
return l_Lean_Elab_Do_elabDoElem(v___x_5829_, v_dec_5757_, v___x_5758_, v___y_5762_, v___y_5763_, v___y_5764_, v___y_5765_, v___y_5766_, v___y_5767_, v___y_5768_);
}
v___jp_5832_:
{
lean_object* v___x_5834_; lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5840_; lean_object* v___x_5841_; 
v___x_5834_ = l_Array_append___redArg(v___x_5809_, v___y_5833_);
lean_dec_ref(v___y_5833_);
lean_inc_n(v___x_5803_, 5);
v___x_5835_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5835_, 0, v___x_5803_);
lean_ctor_set(v___x_5835_, 1, v___x_5808_);
lean_ctor_set(v___x_5835_, 2, v___x_5834_);
v___x_5836_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5836_, 0, v___x_5803_);
lean_ctor_set(v___x_5836_, 1, v___x_5808_);
lean_ctor_set(v___x_5836_, 2, v___x_5809_);
v___x_5837_ = l_Lean_Syntax_node1(v___x_5803_, v___x_5754_, v___x_5836_);
v___x_5838_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5839_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5839_, 0, v___x_5803_);
lean_ctor_set(v___x_5839_, 1, v___x_5838_);
v___x_5840_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__6___closed__15));
v___x_5841_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5841_, 0, v___x_5803_);
lean_ctor_set(v___x_5841_, 1, v___x_5840_);
if (!lean_is_scalar(v___y_5761_))
{
lean_object* v_val_5843_; lean_object* v___x_5844_; lean_object* v___x_5845_; 
v_val_5843_ = lean_ctor_get(v___y_5761_, 0);
lean_inc(v_val_5843_);
lean_dec_ref_known(v___y_5761_, 1);
v___x_5844_ = lean_mk_empty_array_with_capacity(v___x_5760_);
v___x_5845_ = lean_array_push(v___x_5844_, v_val_5843_);
v___y_5811_ = v___x_5839_;
v___y_5812_ = v___x_5837_;
v___y_5813_ = v___x_5835_;
v___y_5814_ = v___x_5841_;
v___y_5815_ = v___x_5845_;
goto v___jp_5810_;
}
else
{
lean_object* v___x_5842_; 
v___x_5842_ = lean_mk_empty_array_with_capacity(v___x_5760_);
v___y_5811_ = v___x_5839_;
v___y_5812_ = v___x_5837_;
v___y_5813_ = v___x_5835_;
v___y_5814_ = v___x_5841_;
v___y_5815_ = v___x_5842_;
goto v___jp_5810_;
}
}
}
else
{
lean_object* v_ref_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___y_5779_; 
lean_dec(v___y_5761_);
v_ref_5770_ = lean_ctor_get(v___y_5767_, 2);
v___x_5771_ = l_Lean_SourceInfo_fromRef(v_ref_5770_, v___x_5750_);
v___x_5772_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__0));
lean_inc_ref(v___x_5753_);
lean_inc_ref(v___x_5752_);
lean_inc_ref(v___x_5751_);
v___x_5773_ = l_Lean_Name_mkStr4(v___x_5751_, v___x_5752_, v___x_5753_, v___x_5772_);
v___x_5774_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetOrReassign___lam__1___closed__6));
lean_inc(v___x_5771_);
v___x_5775_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5775_, 0, v___x_5771_);
lean_ctor_set(v___x_5775_, 1, v___x_5774_);
v___x_5776_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_5777_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
if (lean_obj_tag(v_mutTk_x3f_5759_) == 1)
{
lean_object* v_val_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; 
v_val_5795_ = lean_ctor_get(v_mutTk_x3f_5759_, 0);
v___x_5796_ = l_Lean_SourceInfo_fromRef(v_val_5795_, v___x_5758_);
v___x_5797_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__11));
v___x_5798_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5798_, 0, v___x_5796_);
lean_ctor_set(v___x_5798_, 1, v___x_5797_);
v___x_5799_ = l_Array_mkArray1___redArg(v___x_5798_);
v___y_5779_ = v___x_5799_;
goto v___jp_5778_;
}
else
{
lean_object* v___x_5800_; 
v___x_5800_ = lean_mk_empty_array_with_capacity(v___x_5760_);
v___y_5779_ = v___x_5800_;
goto v___jp_5778_;
}
v___jp_5778_:
{
lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; 
v___x_5780_ = l_Array_append___redArg(v___x_5777_, v___y_5779_);
lean_dec_ref(v___y_5779_);
lean_inc_n(v___x_5771_, 6);
v___x_5781_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5781_, 0, v___x_5771_);
lean_ctor_set(v___x_5781_, 1, v___x_5776_);
lean_ctor_set(v___x_5781_, 2, v___x_5780_);
v___x_5782_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5782_, 0, v___x_5771_);
lean_ctor_set(v___x_5782_, 1, v___x_5776_);
lean_ctor_set(v___x_5782_, 2, v___x_5777_);
lean_inc_ref_n(v___x_5782_, 2);
v___x_5783_ = l_Lean_Syntax_node1(v___x_5771_, v___x_5754_, v___x_5782_);
v___x_5784_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__3));
lean_inc_ref(v___x_5753_);
lean_inc_ref(v___x_5752_);
lean_inc_ref(v___x_5751_);
v___x_5785_ = l_Lean_Name_mkStr4(v___x_5751_, v___x_5752_, v___x_5753_, v___x_5784_);
v___x_5786_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__9));
v___x_5787_ = l_Lean_Name_mkStr4(v___x_5751_, v___x_5752_, v___x_5753_, v___x_5786_);
v___x_5788_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_5789_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_5789_, 0, v___x_5771_);
lean_ctor_set(v___x_5789_, 1, v___x_5788_);
v___x_5790_ = l_Lean_Syntax_node5(v___x_5771_, v___x_5787_, v___x_5755_, v___x_5782_, v___x_5782_, v___x_5789_, v___x_5756_);
v___x_5791_ = l_Lean_Syntax_node1(v___x_5771_, v___x_5785_, v___x_5790_);
v___x_5792_ = l_Lean_Syntax_node4(v___x_5771_, v___x_5773_, v___x_5775_, v___x_5781_, v___x_5783_, v___x_5791_);
return l_Lean_Elab_Do_elabDoElem(v___x_5792_, v_dec_5757_, v___x_5758_, v___y_5762_, v___y_5763_, v___y_5764_, v___y_5765_, v___y_5766_, v___y_5767_, v___y_5768_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetArrow___lam__1___boxed(lean_object** _args){
lean_object* v_otherwise_x3f_5852_ = _args[0];
lean_object* v___x_5853_ = _args[1];
lean_object* v___x_5854_ = _args[2];
lean_object* v___x_5855_ = _args[3];
lean_object* v___x_5856_ = _args[4];
lean_object* v___x_5857_ = _args[5];
lean_object* v___x_5858_ = _args[6];
lean_object* v___x_5859_ = _args[7];
lean_object* v_dec_5860_ = _args[8];
lean_object* v___x_5861_ = _args[9];
lean_object* v_mutTk_x3f_5862_ = _args[10];
lean_object* v___x_5863_ = _args[11];
lean_object* v___y_5864_ = _args[12];
lean_object* v___y_5865_ = _args[13];
lean_object* v___y_5866_ = _args[14];
lean_object* v___y_5867_ = _args[15];
lean_object* v___y_5868_ = _args[16];
lean_object* v___y_5869_ = _args[17];
lean_object* v___y_5870_ = _args[18];
lean_object* v___y_5871_ = _args[19];
lean_object* v___y_5872_ = _args[20];
_start:
{
uint8_t v___x_20393__boxed_5873_; uint8_t v___x_20400__boxed_5874_; lean_object* v_res_5875_; 
v___x_20393__boxed_5873_ = lean_unbox(v___x_5853_);
v___x_20400__boxed_5874_ = lean_unbox(v___x_5861_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetArrow___lam__1(v_otherwise_x3f_5852_, v___x_20393__boxed_5873_, v___x_5854_, v___x_5855_, v___x_5856_, v___x_5857_, v___x_5858_, v___x_5859_, v_dec_5860_, v___x_20400__boxed_5874_, v_mutTk_x3f_5862_, v___x_5863_, v___y_5864_, v___y_5865_, v___y_5866_, v___y_5867_, v___y_5868_, v___y_5869_, v___y_5870_, v___y_5871_);
v_res_5875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5875_, 0, _res.v0);
}
lean_dec(v___y_5871_);
lean_dec_ref(v___y_5870_);
lean_dec(v___y_5869_);
lean_dec_ref(v___y_5868_);
lean_dec(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec_ref(v___y_5865_);
lean_dec(v___x_5863_);
lean_dec(v_mutTk_x3f_5862_);
return v_res_5875_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoLetArrow___closed__1(void){
_start:
{
lean_object* v___x_5877_; lean_object* v___x_5878_; 
v___x_5877_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetArrow___closed__0));
v___x_5878_ = l_Lean_stringToMessageData(v___x_5877_);
return v___x_5878_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoLetArrow(lean_object* v_stx_5885_, lean_object* v_dec_5886_, lean_object* v_a_5887_, lean_object* v_a_5888_, lean_object* v_a_5889_, lean_object* v_a_5890_, lean_object* v_a_5891_, lean_object* v_a_5892_, lean_object* v_a_5893_){
_start:
{
lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; uint8_t v___x_5899_; 
v___x_5895_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__0));
v___x_5896_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__1));
v___x_5897_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__2));
v___x_5898_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__15));
lean_inc(v_stx_5885_);
v___x_5899_ = l_Lean_Syntax_isOfKind(v_stx_5885_, v___x_5898_);
if (v___x_5899_ == 0)
{
lean_dec_ref(v_dec_5886_);
lean_dec(v_stx_5885_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_5902_; lean_object* v___y_5904_; uint8_t v___y_5905_; lean_object* v___y_5906_; uint8_t v___y_5907_; lean_object* v___y_5908_; lean_object* v___y_5909_; lean_object* v___y_5910_; lean_object* v___y_5911_; lean_object* v___y_5912_; lean_object* v___y_5913_; lean_object* v___y_5914_; lean_object* v___y_5915_; lean_object* v___y_5916_; lean_object* v___y_5917_; lean_object* v___y_5918_; lean_object* v___y_5919_; lean_object* v___y_5920_; lean_object* v___y_5933_; uint8_t v___y_5934_; lean_object* v___y_5935_; lean_object* v___y_5936_; lean_object* v___y_5937_; lean_object* v___y_5938_; lean_object* v___y_5939_; lean_object* v___y_5940_; lean_object* v___y_5941_; lean_object* v___y_5942_; lean_object* v___y_5943_; uint8_t v___y_5944_; lean_object* v___y_5945_; lean_object* v___y_5946_; lean_object* v___y_5947_; lean_object* v___y_5948_; lean_object* v___y_5949_; lean_object* v___y_5952_; lean_object* v___y_5953_; lean_object* v___y_5954_; lean_object* v___y_5955_; lean_object* v___y_5956_; lean_object* v___y_5957_; lean_object* v___y_5958_; lean_object* v___y_5959_; uint8_t v___y_5960_; lean_object* v___y_5961_; lean_object* v___y_5962_; lean_object* v___y_5963_; lean_object* v___y_5964_; uint8_t v___y_5965_; lean_object* v___y_5966_; lean_object* v___y_5967_; lean_object* v___y_5968_; lean_object* v___y_5981_; uint8_t v___y_5982_; lean_object* v___y_5983_; lean_object* v___y_5984_; lean_object* v___y_5985_; lean_object* v___y_5986_; lean_object* v___y_5987_; lean_object* v___y_5988_; lean_object* v___y_5989_; lean_object* v___y_5990_; lean_object* v___y_5991_; uint8_t v___y_5992_; lean_object* v___y_5993_; lean_object* v___y_5994_; lean_object* v___y_5995_; lean_object* v___y_5996_; lean_object* v___y_5997_; lean_object* v_tk_5999_; lean_object* v___x_6000_; lean_object* v___y_6002_; uint8_t v___y_6003_; lean_object* v___y_6004_; lean_object* v___y_6005_; lean_object* v___y_6006_; lean_object* v___y_6007_; uint8_t v___y_6008_; lean_object* v___y_6009_; lean_object* v___y_6010_; lean_object* v___y_6011_; lean_object* v___y_6012_; lean_object* v_patType_x3f_6013_; lean_object* v___y_6014_; lean_object* v___y_6015_; lean_object* v___y_6016_; lean_object* v___y_6017_; lean_object* v___y_6018_; lean_object* v___y_6019_; lean_object* v___y_6020_; lean_object* v___y_6053_; uint8_t v___y_6054_; lean_object* v___y_6055_; lean_object* v___y_6056_; lean_object* v___y_6057_; lean_object* v___y_6058_; uint8_t v___y_6059_; lean_object* v___y_6060_; lean_object* v___y_6061_; lean_object* v___y_6062_; lean_object* v_patType_x3f_6063_; lean_object* v___y_6064_; lean_object* v___y_6065_; lean_object* v___y_6066_; lean_object* v___y_6067_; lean_object* v___y_6068_; lean_object* v___y_6069_; lean_object* v___y_6070_; lean_object* v___y_6090_; lean_object* v___y_6091_; uint8_t v___y_6092_; lean_object* v___y_6093_; lean_object* v___y_6094_; lean_object* v_xType_x3f_6095_; lean_object* v___y_6096_; lean_object* v___y_6097_; lean_object* v___y_6098_; lean_object* v___y_6099_; lean_object* v___y_6100_; lean_object* v___y_6101_; lean_object* v___y_6102_; lean_object* v___y_6119_; lean_object* v___y_6120_; lean_object* v___y_6121_; lean_object* v___y_6122_; lean_object* v___y_6123_; uint8_t v___y_6124_; lean_object* v___y_6125_; lean_object* v___y_6126_; lean_object* v___y_6127_; lean_object* v___y_6128_; lean_object* v___y_6129_; lean_object* v___y_6130_; lean_object* v___y_6131_; lean_object* v___y_6132_; lean_object* v___y_6133_; lean_object* v___y_6134_; lean_object* v___y_6135_; lean_object* v___y_6186_; lean_object* v___y_6187_; lean_object* v___y_6188_; lean_object* v___y_6189_; lean_object* v___y_6190_; lean_object* v___y_6191_; lean_object* v___y_6192_; lean_object* v___y_6193_; lean_object* v___y_6194_; lean_object* v___y_6195_; lean_object* v___y_6196_; lean_object* v___y_6197_; lean_object* v___y_6198_; uint8_t v___y_6199_; lean_object* v___y_6200_; lean_object* v___y_6201_; lean_object* v___y_6202_; lean_object* v___y_6203_; lean_object* v_mutTk_x3f_6209_; lean_object* v___y_6210_; lean_object* v___y_6211_; lean_object* v___y_6212_; lean_object* v___y_6213_; lean_object* v___y_6214_; lean_object* v___y_6215_; lean_object* v___y_6216_; lean_object* v___x_6240_; uint8_t v___x_6241_; 
v___x_5902_ = lean_unsigned_to_nat(0u);
v_tk_5999_ = l_Lean_Syntax_getArg(v_stx_5885_, v___x_5902_);
v___x_6000_ = lean_unsigned_to_nat(1u);
v___x_6240_ = l_Lean_Syntax_getArg(v_stx_5885_, v___x_6000_);
v___x_6241_ = l_Lean_Syntax_isNone(v___x_6240_);
if (v___x_6241_ == 0)
{
uint8_t v___x_6242_; 
lean_inc(v___x_6240_);
v___x_6242_ = l_Lean_Syntax_matchesNull(v___x_6240_, v___x_6000_);
if (v___x_6242_ == 0)
{
lean_dec(v___x_6240_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
lean_dec(v_stx_5885_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_mutTk_x3f_6245_; lean_object* v___x_6246_; 
v_mutTk_x3f_6245_ = l_Lean_Syntax_getArg(v___x_6240_, v___x_5902_);
lean_dec(v___x_6240_);
v___x_6246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6246_, 0, v_mutTk_x3f_6245_);
v_mutTk_x3f_6209_ = v___x_6246_;
v___y_6210_ = v_a_5887_;
v___y_6211_ = v_a_5888_;
v___y_6212_ = v_a_5889_;
v___y_6213_ = v_a_5890_;
v___y_6214_ = v_a_5891_;
v___y_6215_ = v_a_5892_;
v___y_6216_ = v_a_5893_;
goto v___jp_6208_;
}
}
else
{
lean_object* v___x_6247_; 
lean_dec(v___x_6240_);
v___x_6247_ = lean_box(0);
v_mutTk_x3f_6209_ = v___x_6247_;
v___y_6210_ = v_a_5887_;
v___y_6211_ = v_a_5888_;
v___y_6212_ = v_a_5889_;
v___y_6213_ = v_a_5890_;
v___y_6214_ = v_a_5891_;
v___y_6215_ = v_a_5892_;
v___y_6216_ = v_a_5893_;
goto v___jp_6208_;
}
v___jp_5903_:
{
lean_object* v___x_5921_; lean_object* v___y_5922_; uint8_t v___y_5923_; 
v___x_5921_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__13));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_5921_, v___y_5913_, v___y_5917_);
v___y_5922_ = _res.v0;
v___y_5923_ = _res.v1;
}
if (v___y_5923_ == 0)
{
lean_object* v___x_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___y_5927_; uint8_t v___x_5928_; 
v___x_5924_ = l_Lean_mkIdentFrom(v___y_5919_, v___y_5922_, v___y_5907_);
lean_dec(v___y_5919_);
v___x_5925_ = lean_box(v___y_5905_);
v___x_5926_ = lean_box(v___x_5899_);
lean_inc(v___x_5924_);
lean_inc(v___y_5911_);
v___y_5927_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetArrow___lam__1___boxed), 21, 13);
lean_closure_set(v___y_5927_, 0, v___y_5912_);
lean_closure_set(v___y_5927_, 1, v___x_5925_);
lean_closure_set(v___y_5927_, 2, v___x_5895_);
lean_closure_set(v___y_5927_, 3, v___x_5896_);
lean_closure_set(v___y_5927_, 4, v___x_5897_);
lean_closure_set(v___y_5927_, 5, v___y_5911_);
lean_closure_set(v___y_5927_, 6, v___y_5915_);
lean_closure_set(v___y_5927_, 7, v___x_5924_);
lean_closure_set(v___y_5927_, 8, v_dec_5886_);
lean_closure_set(v___y_5927_, 9, v___x_5926_);
lean_closure_set(v___y_5927_, 10, v___y_5908_);
lean_closure_set(v___y_5927_, 11, v___x_5902_);
lean_closure_set(v___y_5927_, 12, v___y_5920_);
v___x_5928_ = 0;
return l_Lean_Elab_Do_elabDoIdDecl(v___x_5924_, v___y_5910_, v___y_5918_, v___y_5927_, v___x_5928_, v___y_5909_, v___y_5906_, v___y_5914_, v___y_5916_, v___y_5904_, v___y_5913_, v___y_5917_);
}
else
{
uint8_t v_tag_5931_; 
lean_dec(v___y_5920_);
lean_dec(v___y_5919_);
lean_dec(v___y_5918_);
lean_dec(v___y_5915_);
lean_dec(v___y_5912_);
lean_dec(v___y_5910_);
lean_dec(v___y_5908_);
lean_dec_ref(v_dec_5886_);
v_tag_5931_ = 1;
struct lean_results_1 _res = {v___y_5922_, v_tag_5931_};
return _res;
}
}
v___jp_5932_:
{
lean_object* v___x_5950_; 
v___x_5950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5950_, 0, v___y_5938_);
v___y_5904_ = v___y_5945_;
v___y_5905_ = v___y_5934_;
v___y_5906_ = v___y_5947_;
v___y_5907_ = v___y_5944_;
v___y_5908_ = v___y_5936_;
v___y_5909_ = v___y_5940_;
v___y_5910_ = v___y_5939_;
v___y_5911_ = v___y_5933_;
v___y_5912_ = v___x_5950_;
v___y_5913_ = v___y_5943_;
v___y_5914_ = v___y_5937_;
v___y_5915_ = v___y_5935_;
v___y_5916_ = v___y_5942_;
v___y_5917_ = v___y_5948_;
v___y_5918_ = v___y_5941_;
v___y_5919_ = v___y_5946_;
v___y_5920_ = v___y_5949_;
goto v___jp_5903_;
}
v___jp_5951_:
{
lean_object* v___x_5969_; lean_object* v___y_5970_; uint8_t v___y_5971_; 
v___x_5969_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__13));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_5969_, v___y_5961_, v___y_5966_);
v___y_5970_ = _res.v0;
v___y_5971_ = _res.v1;
}
if (v___y_5971_ == 0)
{
lean_object* v___x_5972_; lean_object* v___x_5973_; lean_object* v___x_5974_; lean_object* v___y_5975_; uint8_t v___x_5976_; 
v___x_5972_ = l_Lean_mkIdentFrom(v___y_5957_, v___y_5970_, v___y_5965_);
lean_dec(v___y_5957_);
v___x_5973_ = lean_box(v___y_5960_);
v___x_5974_ = lean_box(v___x_5899_);
lean_inc(v___x_5972_);
lean_inc(v___y_5959_);
v___y_5975_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetArrow___lam__0___boxed), 21, 13);
lean_closure_set(v___y_5975_, 0, v___y_5952_);
lean_closure_set(v___y_5975_, 1, v___x_5973_);
lean_closure_set(v___y_5975_, 2, v___x_5895_);
lean_closure_set(v___y_5975_, 3, v___x_5896_);
lean_closure_set(v___y_5975_, 4, v___x_5897_);
lean_closure_set(v___y_5975_, 5, v___y_5959_);
lean_closure_set(v___y_5975_, 6, v___y_5963_);
lean_closure_set(v___y_5975_, 7, v___x_5972_);
lean_closure_set(v___y_5975_, 8, v_dec_5886_);
lean_closure_set(v___y_5975_, 9, v___x_5974_);
lean_closure_set(v___y_5975_, 10, v___y_5956_);
lean_closure_set(v___y_5975_, 11, v___x_5902_);
lean_closure_set(v___y_5975_, 12, v___y_5968_);
v___x_5976_ = 0;
return l_Lean_Elab_Do_elabDoIdDecl(v___x_5972_, v___y_5964_, v___y_5955_, v___y_5975_, v___x_5976_, v___y_5967_, v___y_5954_, v___y_5962_, v___y_5953_, v___y_5958_, v___y_5961_, v___y_5966_);
}
else
{
uint8_t v_tag_5979_; 
lean_dec(v___y_5968_);
lean_dec(v___y_5964_);
lean_dec(v___y_5963_);
lean_dec(v___y_5957_);
lean_dec(v___y_5956_);
lean_dec(v___y_5955_);
lean_dec(v___y_5952_);
lean_dec_ref(v_dec_5886_);
v_tag_5979_ = 1;
struct lean_results_1 _res = {v___y_5970_, v_tag_5979_};
return _res;
}
}
v___jp_5980_:
{
lean_object* v___x_5998_; 
v___x_5998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5998_, 0, v___y_5991_);
v___y_5952_ = v___x_5998_;
v___y_5953_ = v___y_5996_;
v___y_5954_ = v___y_5990_;
v___y_5955_ = v___y_5989_;
v___y_5956_ = v___y_5984_;
v___y_5957_ = v___y_5995_;
v___y_5958_ = v___y_5994_;
v___y_5959_ = v___y_5981_;
v___y_5960_ = v___y_5982_;
v___y_5961_ = v___y_5985_;
v___y_5962_ = v___y_5993_;
v___y_5963_ = v___y_5983_;
v___y_5964_ = v___y_5987_;
v___y_5965_ = v___y_5992_;
v___y_5966_ = v___y_5986_;
v___y_5967_ = v___y_5988_;
v___y_5968_ = v___y_5997_;
goto v___jp_5951_;
}
v___jp_6001_:
{
lean_object* v___x_6021_; lean_object* v___x_6022_; lean_object* v___x_6023_; uint8_t v___x_6024_; 
v___x_6021_ = l_Lean_Syntax_getArg(v___y_6007_, v___y_6006_);
v___x_6022_ = lean_unsigned_to_nat(4u);
v___x_6023_ = l_Lean_Syntax_getArg(v___y_6007_, v___x_6022_);
lean_dec(v___y_6007_);
lean_inc(v___x_6023_);
v___x_6024_ = l_Lean_Syntax_matchesNull(v___x_6023_, v___x_5902_);
if (v___x_6024_ == 0)
{
uint8_t v___x_6025_; 
lean_dec(v___y_6012_);
lean_dec(v_tk_5999_);
v___x_6025_ = l_Lean_Syntax_isNone(v___x_6023_);
if (v___x_6025_ == 0)
{
uint8_t v___x_6026_; 
lean_inc(v___x_6023_);
v___x_6026_ = l_Lean_Syntax_matchesNull(v___x_6023_, v___y_6006_);
if (v___x_6026_ == 0)
{
lean_dec(v___x_6023_);
lean_dec(v___x_6021_);
lean_dec(v_patType_x3f_6013_);
lean_dec(v___y_6010_);
lean_dec(v___y_6005_);
lean_dec(v___y_6004_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6031_; 
v___x_6029_ = l_Lean_Syntax_getArg(v___x_6023_, v___x_6000_);
v___x_6030_ = l_Lean_Syntax_getArg(v___x_6023_, v___y_6011_);
lean_dec(v___x_6023_);
v___x_6031_ = l_Lean_Syntax_getOptional_x3f(v___x_6030_);
lean_dec(v___x_6030_);
if (!lean_is_scalar(v___x_6031_))
{
lean_object* v_val_6032_; lean_object* v___x_6034_; uint8_t v_isShared_6035_; uint8_t v_isSharedCheck_6039_; 
v_val_6032_ = lean_ctor_get(v___x_6031_, 0);
v_isSharedCheck_6039_ = !lean_is_exclusive(v___x_6031_);
if (v_isSharedCheck_6039_ == 0)
{
v___x_6034_ = v___x_6031_;
v_isShared_6035_ = v_isSharedCheck_6039_;
goto v_resetjp_6033_;
}
else
{
lean_inc(v_val_6032_);
lean_dec(v___x_6031_);
v___x_6034_ = lean_box(0);
v_isShared_6035_ = v_isSharedCheck_6039_;
goto v_resetjp_6033_;
}
v_resetjp_6033_:
{
lean_object* v___x_6037_; 
if (v_isShared_6035_ == 0)
{
v___x_6037_ = v___x_6034_;
goto v_reusejp_6036_;
}
else
{
lean_object* v_reuseFailAlloc_6038_; 
v_reuseFailAlloc_6038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6038_, 0, v_val_6032_);
v___x_6037_ = v_reuseFailAlloc_6038_;
goto v_reusejp_6036_;
}
v_reusejp_6036_:
{
v___y_5933_ = v___y_6002_;
v___y_5934_ = v___y_6003_;
v___y_5935_ = v___y_6004_;
v___y_5936_ = v___y_6005_;
v___y_5937_ = v___y_6016_;
v___y_5938_ = v___x_6029_;
v___y_5939_ = v_patType_x3f_6013_;
v___y_5940_ = v___y_6014_;
v___y_5941_ = v___x_6021_;
v___y_5942_ = v___y_6017_;
v___y_5943_ = v___y_6019_;
v___y_5944_ = v___y_6008_;
v___y_5945_ = v___y_6018_;
v___y_5946_ = v___y_6010_;
v___y_5947_ = v___y_6015_;
v___y_5948_ = v___y_6020_;
v___y_5949_ = v___x_6037_;
goto v___jp_5932_;
}
}
}
else
{
lean_inc(v___y_6009_);
v___y_5933_ = v___y_6002_;
v___y_5934_ = v___y_6003_;
v___y_5935_ = v___y_6004_;
v___y_5936_ = v___y_6005_;
v___y_5937_ = v___y_6016_;
v___y_5938_ = v___x_6029_;
v___y_5939_ = v_patType_x3f_6013_;
v___y_5940_ = v___y_6014_;
v___y_5941_ = v___x_6021_;
v___y_5942_ = v___y_6017_;
v___y_5943_ = v___y_6019_;
v___y_5944_ = v___y_6008_;
v___y_5945_ = v___y_6018_;
v___y_5946_ = v___y_6010_;
v___y_5947_ = v___y_6015_;
v___y_5948_ = v___y_6020_;
v___y_5949_ = v___y_6009_;
goto v___jp_5932_;
}
}
}
else
{
lean_dec(v___x_6023_);
lean_inc_n(v___y_6009_, 2);
v___y_5904_ = v___y_6018_;
v___y_5905_ = v___y_6003_;
v___y_5906_ = v___y_6015_;
v___y_5907_ = v___y_6008_;
v___y_5908_ = v___y_6005_;
v___y_5909_ = v___y_6014_;
v___y_5910_ = v_patType_x3f_6013_;
v___y_5911_ = v___y_6002_;
v___y_5912_ = v___y_6009_;
v___y_5913_ = v___y_6019_;
v___y_5914_ = v___y_6016_;
v___y_5915_ = v___y_6004_;
v___y_5916_ = v___y_6017_;
v___y_5917_ = v___y_6020_;
v___y_5918_ = v___x_6021_;
v___y_5919_ = v___y_6010_;
v___y_5920_ = v___y_6009_;
goto v___jp_5903_;
}
}
else
{
lean_object* v___x_6040_; lean_object* v___y_6041_; uint8_t v___y_6042_; 
lean_dec(v___x_6023_);
lean_dec(v___y_6010_);
lean_dec(v___y_6005_);
lean_dec(v___y_6004_);
v___x_6040_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__13));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_6040_, v___y_6019_, v___y_6020_);
v___y_6041_ = _res.v0;
v___y_6042_ = _res.v1;
}
if (v___y_6042_ == 0)
{
lean_object* v___x_6043_; lean_object* v___y_6044_; uint8_t v___y_6045_; 
v___x_6043_ = l_Lean_mkIdentFrom(v___y_6012_, v___y_6041_, v___y_6008_);
lean_dec(v___y_6012_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_DoElemCont_ensureUnitAt(v_dec_5886_, v_tk_5999_, v___y_6014_, v___y_6015_, v___y_6016_, v___y_6017_, v___y_6018_, v___y_6019_, v___y_6020_);
v___y_6044_ = _res.v0;
v___y_6045_ = _res.v1;
}
lean_dec(v_tk_5999_);
if (v___y_6045_ == 0)
{
uint8_t v_kind_6046_; lean_object* v___x_6047_; 
v_kind_6046_ = lean_ctor_get_uint8(v___y_6044_, sizeof(void*)*3);
v___x_6047_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_6047_, 0, v___y_6044_);
return l_Lean_Elab_Do_elabDoIdDecl(v___x_6043_, v_patType_x3f_6013_, v___x_6021_, v___x_6047_, v_kind_6046_, v___y_6014_, v___y_6015_, v___y_6016_, v___y_6017_, v___y_6018_, v___y_6019_, v___y_6020_);
}
else
{
uint8_t v_tag_6050_; 
lean_dec(v___x_6043_);
lean_dec(v___x_6021_);
lean_dec(v_patType_x3f_6013_);
v_tag_6050_ = 1;
struct lean_results_1 _res = {v___y_6044_, v_tag_6050_};
return _res;
}
}
else
{
uint8_t v_tag_6051_; 
lean_dec(v___x_6021_);
lean_dec(v_patType_x3f_6013_);
lean_dec(v___y_6012_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
v_tag_6051_ = 1;
struct lean_results_1 _res = {v___y_6041_, v_tag_6051_};
return _res;
}
}
}
v___jp_6052_:
{
lean_object* v___x_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; uint8_t v___x_6074_; 
v___x_6071_ = l_Lean_Syntax_getArg(v___y_6058_, v___y_6057_);
v___x_6072_ = lean_unsigned_to_nat(4u);
v___x_6073_ = l_Lean_Syntax_getArg(v___y_6058_, v___x_6072_);
lean_dec(v___y_6058_);
v___x_6074_ = l_Lean_Syntax_isNone(v___x_6073_);
if (v___x_6074_ == 0)
{
uint8_t v___x_6075_; 
lean_inc(v___x_6073_);
v___x_6075_ = l_Lean_Syntax_matchesNull(v___x_6073_, v___y_6057_);
if (v___x_6075_ == 0)
{
lean_dec(v___x_6073_);
lean_dec(v___x_6071_);
lean_dec(v_patType_x3f_6063_);
lean_dec(v___y_6061_);
lean_dec(v___y_6056_);
lean_dec(v___y_6055_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6080_; 
v___x_6078_ = l_Lean_Syntax_getArg(v___x_6073_, v___x_6000_);
v___x_6079_ = l_Lean_Syntax_getArg(v___x_6073_, v___y_6062_);
lean_dec(v___x_6073_);
v___x_6080_ = l_Lean_Syntax_getOptional_x3f(v___x_6079_);
lean_dec(v___x_6079_);
if (!lean_is_scalar(v___x_6080_))
{
lean_object* v_val_6081_; lean_object* v___x_6083_; uint8_t v_isShared_6084_; uint8_t v_isSharedCheck_6088_; 
v_val_6081_ = lean_ctor_get(v___x_6080_, 0);
v_isSharedCheck_6088_ = !lean_is_exclusive(v___x_6080_);
if (v_isSharedCheck_6088_ == 0)
{
v___x_6083_ = v___x_6080_;
v_isShared_6084_ = v_isSharedCheck_6088_;
goto v_resetjp_6082_;
}
else
{
lean_inc(v_val_6081_);
lean_dec(v___x_6080_);
v___x_6083_ = lean_box(0);
v_isShared_6084_ = v_isSharedCheck_6088_;
goto v_resetjp_6082_;
}
v_resetjp_6082_:
{
lean_object* v___x_6086_; 
if (v_isShared_6084_ == 0)
{
v___x_6086_ = v___x_6083_;
goto v_reusejp_6085_;
}
else
{
lean_object* v_reuseFailAlloc_6087_; 
v_reuseFailAlloc_6087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6087_, 0, v_val_6081_);
v___x_6086_ = v_reuseFailAlloc_6087_;
goto v_reusejp_6085_;
}
v_reusejp_6085_:
{
v___y_5981_ = v___y_6053_;
v___y_5982_ = v___y_6054_;
v___y_5983_ = v___y_6055_;
v___y_5984_ = v___y_6056_;
v___y_5985_ = v___y_6069_;
v___y_5986_ = v___y_6070_;
v___y_5987_ = v_patType_x3f_6063_;
v___y_5988_ = v___y_6064_;
v___y_5989_ = v___x_6071_;
v___y_5990_ = v___y_6065_;
v___y_5991_ = v___x_6078_;
v___y_5992_ = v___y_6059_;
v___y_5993_ = v___y_6066_;
v___y_5994_ = v___y_6068_;
v___y_5995_ = v___y_6061_;
v___y_5996_ = v___y_6067_;
v___y_5997_ = v___x_6086_;
goto v___jp_5980_;
}
}
}
else
{
lean_inc(v___y_6060_);
v___y_5981_ = v___y_6053_;
v___y_5982_ = v___y_6054_;
v___y_5983_ = v___y_6055_;
v___y_5984_ = v___y_6056_;
v___y_5985_ = v___y_6069_;
v___y_5986_ = v___y_6070_;
v___y_5987_ = v_patType_x3f_6063_;
v___y_5988_ = v___y_6064_;
v___y_5989_ = v___x_6071_;
v___y_5990_ = v___y_6065_;
v___y_5991_ = v___x_6078_;
v___y_5992_ = v___y_6059_;
v___y_5993_ = v___y_6066_;
v___y_5994_ = v___y_6068_;
v___y_5995_ = v___y_6061_;
v___y_5996_ = v___y_6067_;
v___y_5997_ = v___y_6060_;
goto v___jp_5980_;
}
}
}
else
{
lean_dec(v___x_6073_);
lean_inc_n(v___y_6060_, 2);
v___y_5952_ = v___y_6060_;
v___y_5953_ = v___y_6067_;
v___y_5954_ = v___y_6065_;
v___y_5955_ = v___x_6071_;
v___y_5956_ = v___y_6056_;
v___y_5957_ = v___y_6061_;
v___y_5958_ = v___y_6068_;
v___y_5959_ = v___y_6053_;
v___y_5960_ = v___y_6054_;
v___y_5961_ = v___y_6069_;
v___y_5962_ = v___y_6066_;
v___y_5963_ = v___y_6055_;
v___y_5964_ = v_patType_x3f_6063_;
v___y_5965_ = v___y_6059_;
v___y_5966_ = v___y_6070_;
v___y_5967_ = v___y_6064_;
v___y_5968_ = v___y_6060_;
goto v___jp_5951_;
}
}
v___jp_6089_:
{
lean_object* v___x_6103_; lean_object* v___x_6104_; lean_object* v___x_6105_; lean_object* v___y_6106_; uint8_t v___y_6107_; 
v___x_6103_ = l_Lean_Syntax_getArg(v___y_6091_, v___y_6090_);
lean_dec(v___y_6091_);
v___x_6104_ = lean_mk_empty_array_with_capacity(v___x_6000_);
lean_inc(v___y_6093_);
v___x_6105_ = lean_array_push(v___x_6104_, v___y_6093_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_checkMutVarsForShadowing(v___x_6105_, v___y_6096_, v___y_6097_, v___y_6098_, v___y_6099_, v___y_6100_, v___y_6101_, v___y_6102_);
v___y_6106_ = _res.v0;
v___y_6107_ = _res.v1;
}
lean_dec_ref(v___x_6105_);
if (v___y_6107_ == 0)
{
lean_object* v___y_6108_; uint8_t v___y_6109_; 
lean_dec(v___y_6106_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_DoElemCont_ensureUnitAt(v_dec_5886_, v_tk_5999_, v___y_6096_, v___y_6097_, v___y_6098_, v___y_6099_, v___y_6100_, v___y_6101_, v___y_6102_);
v___y_6108_ = _res.v0;
v___y_6109_ = _res.v1;
}
lean_dec(v_tk_5999_);
if (v___y_6109_ == 0)
{
uint8_t v_kind_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; 
v_kind_6110_ = lean_ctor_get_uint8(v___y_6108_, sizeof(void*)*3);
v___x_6111_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_6111_, 0, v___y_6108_);
v___x_6112_ = lean_box(v___y_6092_);
lean_inc(v___y_6093_);
v___x_6113_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_declareMutVar_x3f___boxed), 13, 5);
lean_closure_set(v___x_6113_, 0, lean_box(0));
lean_closure_set(v___x_6113_, 1, v___y_6094_);
lean_closure_set(v___x_6113_, 2, v___y_6093_);
lean_closure_set(v___x_6113_, 3, v___x_6112_);
lean_closure_set(v___x_6113_, 4, v___x_6111_);
return l_Lean_Elab_Do_elabDoIdDecl(v___y_6093_, v_xType_x3f_6095_, v___x_6103_, v___x_6113_, v_kind_6110_, v___y_6096_, v___y_6097_, v___y_6098_, v___y_6099_, v___y_6100_, v___y_6101_, v___y_6102_);
}
else
{
uint8_t v_tag_6116_; 
lean_dec(v___x_6103_);
lean_dec(v_xType_x3f_6095_);
lean_dec(v___y_6094_);
lean_dec(v___y_6093_);
v_tag_6116_ = 1;
struct lean_results_1 _res = {v___y_6108_, v_tag_6116_};
return _res;
}
}
else
{
uint8_t v_tag_6117_; 
lean_dec(v___x_6103_);
lean_dec(v_xType_x3f_6095_);
lean_dec(v___y_6094_);
lean_dec(v___y_6093_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
v_tag_6117_ = 1;
struct lean_results_1 _res = {v___y_6106_, v_tag_6117_};
return _res;
}
}
v___jp_6118_:
{
uint8_t v___x_6136_; 
lean_inc(v___y_6123_);
v___x_6136_ = l_Lean_Syntax_isOfKind(v___y_6123_, v___y_6128_);
if (v___x_6136_ == 0)
{
uint8_t v___x_6137_; 
lean_dec(v___y_6127_);
lean_inc(v___y_6123_);
v___x_6137_ = l_Lean_Syntax_isOfKind(v___y_6123_, v___y_6122_);
if (v___x_6137_ == 0)
{
lean_dec(v___y_6123_);
lean_dec(v___y_6120_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6140_; lean_object* v___x_6141_; uint8_t v___x_6142_; 
v___x_6140_ = l_Lean_Syntax_getArg(v___y_6123_, v___x_5902_);
v___x_6141_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetElse___closed__7));
lean_inc(v___x_6140_);
v___x_6142_ = l_Lean_Syntax_isOfKind(v___x_6140_, v___x_6141_);
if (v___x_6142_ == 0)
{
lean_object* v___x_6143_; uint8_t v___x_6144_; 
lean_dec(v_tk_5999_);
v___x_6143_ = l_Lean_Syntax_getArg(v___y_6123_, v___x_6000_);
v___x_6144_ = l_Lean_Syntax_isNone(v___x_6143_);
if (v___x_6144_ == 0)
{
uint8_t v___x_6145_; 
lean_inc(v___x_6143_);
v___x_6145_ = l_Lean_Syntax_matchesNull(v___x_6143_, v___x_6000_);
if (v___x_6145_ == 0)
{
lean_dec(v___x_6143_);
lean_dec(v___x_6140_);
lean_dec(v___y_6123_);
lean_dec(v___y_6120_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6148_; lean_object* v___x_6149_; uint8_t v___x_6150_; 
v___x_6148_ = l_Lean_Syntax_getArg(v___x_6143_, v___x_5902_);
lean_dec(v___x_6143_);
v___x_6149_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_6148_);
v___x_6150_ = l_Lean_Syntax_isOfKind(v___x_6148_, v___x_6149_);
if (v___x_6150_ == 0)
{
lean_dec(v___x_6148_);
lean_dec(v___x_6140_);
lean_dec(v___y_6123_);
lean_dec(v___y_6120_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6153_; lean_object* v___x_6154_; 
v___x_6153_ = l_Lean_Syntax_getArg(v___x_6148_, v___x_6000_);
lean_dec(v___x_6148_);
v___x_6154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6154_, 0, v___x_6153_);
lean_inc(v___x_6140_);
v___y_6053_ = v___y_6119_;
v___y_6054_ = v___x_6142_;
v___y_6055_ = v___x_6140_;
v___y_6056_ = v___y_6120_;
v___y_6057_ = v___y_6121_;
v___y_6058_ = v___y_6123_;
v___y_6059_ = v___y_6124_;
v___y_6060_ = v___y_6125_;
v___y_6061_ = v___x_6140_;
v___y_6062_ = v___y_6126_;
v_patType_x3f_6063_ = v___x_6154_;
v___y_6064_ = v___y_6129_;
v___y_6065_ = v___y_6130_;
v___y_6066_ = v___y_6131_;
v___y_6067_ = v___y_6132_;
v___y_6068_ = v___y_6133_;
v___y_6069_ = v___y_6134_;
v___y_6070_ = v___y_6135_;
goto v___jp_6052_;
}
}
}
else
{
lean_dec(v___x_6143_);
lean_inc(v___y_6125_);
lean_inc(v___x_6140_);
v___y_6053_ = v___y_6119_;
v___y_6054_ = v___x_6142_;
v___y_6055_ = v___x_6140_;
v___y_6056_ = v___y_6120_;
v___y_6057_ = v___y_6121_;
v___y_6058_ = v___y_6123_;
v___y_6059_ = v___y_6124_;
v___y_6060_ = v___y_6125_;
v___y_6061_ = v___x_6140_;
v___y_6062_ = v___y_6126_;
v_patType_x3f_6063_ = v___y_6125_;
v___y_6064_ = v___y_6129_;
v___y_6065_ = v___y_6130_;
v___y_6066_ = v___y_6131_;
v___y_6067_ = v___y_6132_;
v___y_6068_ = v___y_6133_;
v___y_6069_ = v___y_6134_;
v___y_6070_ = v___y_6135_;
goto v___jp_6052_;
}
}
else
{
lean_object* v___x_6155_; lean_object* v___x_6156_; uint8_t v___x_6157_; 
v___x_6155_ = l_Lean_Syntax_getArg(v___x_6140_, v___x_5902_);
v___x_6156_ = l_Lean_Syntax_getArg(v___y_6123_, v___x_6000_);
v___x_6157_ = l_Lean_Syntax_isNone(v___x_6156_);
if (v___x_6157_ == 0)
{
uint8_t v___x_6158_; 
lean_inc(v___x_6156_);
v___x_6158_ = l_Lean_Syntax_matchesNull(v___x_6156_, v___x_6000_);
if (v___x_6158_ == 0)
{
lean_dec(v___x_6156_);
lean_dec(v___x_6155_);
lean_dec(v___x_6140_);
lean_dec(v___y_6123_);
lean_dec(v___y_6120_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6161_; lean_object* v___x_6162_; uint8_t v___x_6163_; 
v___x_6161_ = l_Lean_Syntax_getArg(v___x_6156_, v___x_5902_);
lean_dec(v___x_6156_);
v___x_6162_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_6161_);
v___x_6163_ = l_Lean_Syntax_isOfKind(v___x_6161_, v___x_6162_);
if (v___x_6163_ == 0)
{
lean_dec(v___x_6161_);
lean_dec(v___x_6155_);
lean_dec(v___x_6140_);
lean_dec(v___y_6123_);
lean_dec(v___y_6120_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6166_; lean_object* v___x_6167_; 
v___x_6166_ = l_Lean_Syntax_getArg(v___x_6161_, v___x_6000_);
lean_dec(v___x_6161_);
v___x_6167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6167_, 0, v___x_6166_);
lean_inc(v___x_6140_);
v___y_6002_ = v___y_6119_;
v___y_6003_ = v___x_6136_;
v___y_6004_ = v___x_6140_;
v___y_6005_ = v___y_6120_;
v___y_6006_ = v___y_6121_;
v___y_6007_ = v___y_6123_;
v___y_6008_ = v___y_6124_;
v___y_6009_ = v___y_6125_;
v___y_6010_ = v___x_6140_;
v___y_6011_ = v___y_6126_;
v___y_6012_ = v___x_6155_;
v_patType_x3f_6013_ = v___x_6167_;
v___y_6014_ = v___y_6129_;
v___y_6015_ = v___y_6130_;
v___y_6016_ = v___y_6131_;
v___y_6017_ = v___y_6132_;
v___y_6018_ = v___y_6133_;
v___y_6019_ = v___y_6134_;
v___y_6020_ = v___y_6135_;
goto v___jp_6001_;
}
}
}
else
{
lean_dec(v___x_6156_);
lean_inc(v___y_6125_);
lean_inc(v___x_6140_);
v___y_6002_ = v___y_6119_;
v___y_6003_ = v___x_6136_;
v___y_6004_ = v___x_6140_;
v___y_6005_ = v___y_6120_;
v___y_6006_ = v___y_6121_;
v___y_6007_ = v___y_6123_;
v___y_6008_ = v___y_6124_;
v___y_6009_ = v___y_6125_;
v___y_6010_ = v___x_6140_;
v___y_6011_ = v___y_6126_;
v___y_6012_ = v___x_6155_;
v_patType_x3f_6013_ = v___y_6125_;
v___y_6014_ = v___y_6129_;
v___y_6015_ = v___y_6130_;
v___y_6016_ = v___y_6131_;
v___y_6017_ = v___y_6132_;
v___y_6018_ = v___y_6133_;
v___y_6019_ = v___y_6134_;
v___y_6020_ = v___y_6135_;
goto v___jp_6001_;
}
}
}
}
else
{
lean_object* v___x_6168_; lean_object* v___x_6169_; uint8_t v___x_6170_; 
lean_dec(v___y_6120_);
v___x_6168_ = l_Lean_Syntax_getArg(v___y_6123_, v___x_5902_);
v___x_6169_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v___x_6168_);
v___x_6170_ = l_Lean_Syntax_isOfKind(v___x_6168_, v___x_6169_);
if (v___x_6170_ == 0)
{
lean_dec(v___x_6168_);
lean_dec(v___y_6127_);
lean_dec(v___y_6123_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6173_; uint8_t v___x_6174_; 
v___x_6173_ = l_Lean_Syntax_getArg(v___y_6123_, v___x_6000_);
v___x_6174_ = l_Lean_Syntax_isNone(v___x_6173_);
if (v___x_6174_ == 0)
{
uint8_t v___x_6175_; 
lean_inc(v___x_6173_);
v___x_6175_ = l_Lean_Syntax_matchesNull(v___x_6173_, v___x_6000_);
if (v___x_6175_ == 0)
{
lean_dec(v___x_6173_);
lean_dec(v___x_6168_);
lean_dec(v___y_6127_);
lean_dec(v___y_6123_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6178_; lean_object* v___x_6179_; uint8_t v___x_6180_; 
v___x_6178_ = l_Lean_Syntax_getArg(v___x_6173_, v___x_5902_);
lean_dec(v___x_6173_);
v___x_6179_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_6178_);
v___x_6180_ = l_Lean_Syntax_isOfKind(v___x_6178_, v___x_6179_);
if (v___x_6180_ == 0)
{
lean_dec(v___x_6178_);
lean_dec(v___x_6168_);
lean_dec(v___y_6127_);
lean_dec(v___y_6123_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6183_; lean_object* v___x_6184_; 
v___x_6183_ = l_Lean_Syntax_getArg(v___x_6178_, v___x_6000_);
lean_dec(v___x_6178_);
v___x_6184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6184_, 0, v___x_6183_);
v___y_6090_ = v___y_6121_;
v___y_6091_ = v___y_6123_;
v___y_6092_ = v___y_6124_;
v___y_6093_ = v___x_6168_;
v___y_6094_ = v___y_6127_;
v_xType_x3f_6095_ = v___x_6184_;
v___y_6096_ = v___y_6129_;
v___y_6097_ = v___y_6130_;
v___y_6098_ = v___y_6131_;
v___y_6099_ = v___y_6132_;
v___y_6100_ = v___y_6133_;
v___y_6101_ = v___y_6134_;
v___y_6102_ = v___y_6135_;
goto v___jp_6089_;
}
}
}
else
{
lean_dec(v___x_6173_);
lean_inc(v___y_6125_);
v___y_6090_ = v___y_6121_;
v___y_6091_ = v___y_6123_;
v___y_6092_ = v___y_6124_;
v___y_6093_ = v___x_6168_;
v___y_6094_ = v___y_6127_;
v_xType_x3f_6095_ = v___y_6125_;
v___y_6096_ = v___y_6129_;
v___y_6097_ = v___y_6130_;
v___y_6098_ = v___y_6131_;
v___y_6099_ = v___y_6132_;
v___y_6100_ = v___y_6133_;
v___y_6101_ = v___y_6134_;
v___y_6102_ = v___y_6135_;
goto v___jp_6089_;
}
}
}
}
v___jp_6185_:
{
lean_object* v___x_6204_; lean_object* v___y_6205_; uint8_t v___y_6206_; uint8_t v_tag_6207_; 
lean_dec(v___y_6195_);
lean_dec(v___y_6189_);
lean_dec(v___y_6187_);
v___x_6204_ = lean_obj_once(&l_Lean_Elab_Do_elabDoLetArrow___closed__1, &l_Lean_Elab_Do_elabDoLetArrow___closed__1_once, _init_l_Lean_Elab_Do_elabDoLetArrow___closed__1);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0___redArg(v___y_6194_, v___x_6204_, v___y_6191_, v___y_6200_, v___y_6198_, v___y_6193_, v___y_6192_, v___y_6203_, v___y_6201_);
v___y_6205_ = _res.v0;
v___y_6206_ = _res.v1;
}
lean_dec(v___y_6194_);
v_tag_6207_ = 1;
struct lean_results_1 _res = {v___y_6205_, v_tag_6207_};
return _res;
}
v___jp_6208_:
{
lean_object* v___x_6217_; lean_object* v_cfg_6218_; lean_object* v___x_6219_; uint8_t v___x_6220_; 
v___x_6217_ = lean_unsigned_to_nat(2u);
v_cfg_6218_ = l_Lean_Syntax_getArg(v_stx_5885_, v___x_6217_);
v___x_6219_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__3));
lean_inc(v_cfg_6218_);
v___x_6220_ = l_Lean_Syntax_isOfKind(v_cfg_6218_, v___x_6219_);
if (v___x_6220_ == 0)
{
lean_dec(v_cfg_6218_);
lean_dec(v_mutTk_x3f_6209_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
lean_dec(v_stx_5885_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; uint8_t v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___y_6230_; uint8_t v___y_6231_; 
v___x_6223_ = lean_unsigned_to_nat(3u);
v___x_6224_ = l_Lean_Syntax_getArg(v_stx_5885_, v___x_6223_);
lean_dec(v_stx_5885_);
v___x_6225_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__17));
v___x_6226_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetArrow___closed__3));
v___x_6227_ = 0;
v___x_6228_ = lean_box(0);
v___x_6229_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLet___closed__4));
lean_inc(v_cfg_6218_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_getLetConfigAndCheckMut(v_cfg_6218_, v_mutTk_x3f_6209_, v___x_6229_, v___y_6210_, v___y_6211_, v___y_6212_, v___y_6213_, v___y_6214_, v___y_6215_, v___y_6216_);
v___y_6230_ = _res.v0;
v___y_6231_ = _res.v1;
}
if (v___y_6231_ == 0)
{
lean_object* v___y_6232_; uint8_t v___y_6233_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_checkLetConfigInDo(v___y_6230_, v___y_6210_, v___y_6211_, v___y_6212_, v___y_6213_, v___y_6214_, v___y_6215_, v___y_6216_);
v___y_6232_ = _res.v0;
v___y_6233_ = _res.v1;
}
if (v___y_6233_ == 0)
{
uint8_t v_nondep_6234_; 
lean_dec(v___y_6232_);
v_nondep_6234_ = lean_ctor_get_uint8(v___y_6230_, sizeof(void*)*1);
if (v_nondep_6234_ == 0)
{
uint8_t v_usedOnly_6235_; 
v_usedOnly_6235_ = lean_ctor_get_uint8(v___y_6230_, sizeof(void*)*1 + 1);
if (v_usedOnly_6235_ == 0)
{
uint8_t v_zeta_6236_; 
v_zeta_6236_ = lean_ctor_get_uint8(v___y_6230_, sizeof(void*)*1 + 2);
if (v_zeta_6236_ == 0)
{
lean_object* v_eq_x3f_6237_; 
v_eq_x3f_6237_ = lean_ctor_get(v___y_6230_, 0);
lean_inc(v_eq_x3f_6237_);
lean_dec(v___y_6230_);
if (!lean_is_scalar(v_eq_x3f_6237_))
{
lean_dec_ref_known(v_eq_x3f_6237_, 1);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
lean_inc(v_mutTk_x3f_6209_);
v___y_6186_ = v___x_6219_;
v___y_6187_ = v_mutTk_x3f_6209_;
v___y_6188_ = v___x_6223_;
v___y_6189_ = v___x_6224_;
v___y_6190_ = v___x_6228_;
v___y_6191_ = v___y_6210_;
v___y_6192_ = v___y_6214_;
v___y_6193_ = v___y_6213_;
v___y_6194_ = v_cfg_6218_;
v___y_6195_ = v_mutTk_x3f_6209_;
v___y_6196_ = v___x_6225_;
v___y_6197_ = v___x_6226_;
v___y_6198_ = v___y_6212_;
v___y_6199_ = v___x_6227_;
v___y_6200_ = v___y_6211_;
v___y_6201_ = v___y_6216_;
v___y_6202_ = v___x_6217_;
v___y_6203_ = v___y_6215_;
goto v___jp_6185_;
}
else
{
lean_dec(v_cfg_6218_);
lean_inc(v_mutTk_x3f_6209_);
v___y_6119_ = v___x_6219_;
v___y_6120_ = v_mutTk_x3f_6209_;
v___y_6121_ = v___x_6223_;
v___y_6122_ = v___x_6226_;
v___y_6123_ = v___x_6224_;
v___y_6124_ = v___x_6227_;
v___y_6125_ = v___x_6228_;
v___y_6126_ = v___x_6217_;
v___y_6127_ = v_mutTk_x3f_6209_;
v___y_6128_ = v___x_6225_;
v___y_6129_ = v___y_6210_;
v___y_6130_ = v___y_6211_;
v___y_6131_ = v___y_6212_;
v___y_6132_ = v___y_6213_;
v___y_6133_ = v___y_6214_;
v___y_6134_ = v___y_6215_;
v___y_6135_ = v___y_6216_;
goto v___jp_6118_;
}
}
else
{
lean_dec(v___y_6230_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
lean_inc(v_mutTk_x3f_6209_);
v___y_6186_ = v___x_6219_;
v___y_6187_ = v_mutTk_x3f_6209_;
v___y_6188_ = v___x_6223_;
v___y_6189_ = v___x_6224_;
v___y_6190_ = v___x_6228_;
v___y_6191_ = v___y_6210_;
v___y_6192_ = v___y_6214_;
v___y_6193_ = v___y_6213_;
v___y_6194_ = v_cfg_6218_;
v___y_6195_ = v_mutTk_x3f_6209_;
v___y_6196_ = v___x_6225_;
v___y_6197_ = v___x_6226_;
v___y_6198_ = v___y_6212_;
v___y_6199_ = v___x_6227_;
v___y_6200_ = v___y_6211_;
v___y_6201_ = v___y_6216_;
v___y_6202_ = v___x_6217_;
v___y_6203_ = v___y_6215_;
goto v___jp_6185_;
}
}
else
{
lean_dec(v___y_6230_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
lean_inc(v_mutTk_x3f_6209_);
v___y_6186_ = v___x_6219_;
v___y_6187_ = v_mutTk_x3f_6209_;
v___y_6188_ = v___x_6223_;
v___y_6189_ = v___x_6224_;
v___y_6190_ = v___x_6228_;
v___y_6191_ = v___y_6210_;
v___y_6192_ = v___y_6214_;
v___y_6193_ = v___y_6213_;
v___y_6194_ = v_cfg_6218_;
v___y_6195_ = v_mutTk_x3f_6209_;
v___y_6196_ = v___x_6225_;
v___y_6197_ = v___x_6226_;
v___y_6198_ = v___y_6212_;
v___y_6199_ = v___x_6227_;
v___y_6200_ = v___y_6211_;
v___y_6201_ = v___y_6216_;
v___y_6202_ = v___x_6217_;
v___y_6203_ = v___y_6215_;
goto v___jp_6185_;
}
}
else
{
lean_dec(v___y_6230_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
lean_inc(v_mutTk_x3f_6209_);
v___y_6186_ = v___x_6219_;
v___y_6187_ = v_mutTk_x3f_6209_;
v___y_6188_ = v___x_6223_;
v___y_6189_ = v___x_6224_;
v___y_6190_ = v___x_6228_;
v___y_6191_ = v___y_6210_;
v___y_6192_ = v___y_6214_;
v___y_6193_ = v___y_6213_;
v___y_6194_ = v_cfg_6218_;
v___y_6195_ = v_mutTk_x3f_6209_;
v___y_6196_ = v___x_6225_;
v___y_6197_ = v___x_6226_;
v___y_6198_ = v___y_6212_;
v___y_6199_ = v___x_6227_;
v___y_6200_ = v___y_6211_;
v___y_6201_ = v___y_6216_;
v___y_6202_ = v___x_6217_;
v___y_6203_ = v___y_6215_;
goto v___jp_6185_;
}
}
else
{
uint8_t v_tag_6238_; 
lean_dec(v___y_6230_);
lean_dec(v___x_6224_);
lean_dec(v_cfg_6218_);
lean_dec(v_mutTk_x3f_6209_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
v_tag_6238_ = 1;
struct lean_results_1 _res = {v___y_6232_, v_tag_6238_};
return _res;
}
}
else
{
uint8_t v_tag_6239_; 
lean_dec(v___x_6224_);
lean_dec(v_cfg_6218_);
lean_dec(v_mutTk_x3f_6209_);
lean_dec(v_tk_5999_);
lean_dec_ref(v_dec_5886_);
v_tag_6239_ = 1;
struct lean_results_1 _res = {v___y_6230_, v_tag_6239_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoLetArrow___boxed(lean_object* v_stx_6248_, lean_object* v_dec_6249_, lean_object* v_a_6250_, lean_object* v_a_6251_, lean_object* v_a_6252_, lean_object* v_a_6253_, lean_object* v_a_6254_, lean_object* v_a_6255_, lean_object* v_a_6256_, lean_object* v_a_6257_){
_start:
{
lean_object* v_res_6258_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoLetArrow(v_stx_6248_, v_dec_6249_, v_a_6250_, v_a_6251_, v_a_6252_, v_a_6253_, v_a_6254_, v_a_6255_, v_a_6256_);
v_res_6258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6258_, 0, _res.v0);
}
lean_dec(v_a_6256_);
lean_dec_ref(v_a_6255_);
lean_dec(v_a_6254_);
lean_dec_ref(v_a_6253_);
lean_dec(v_a_6252_);
lean_dec_ref(v_a_6251_);
lean_dec_ref(v_a_6250_);
return v_res_6258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1(){
_start:
{
lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; 
v___x_6266_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_6267_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__15));
v___x_6268_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___closed__1));
v___x_6269_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoLetArrow___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_6266_, v___x_6267_, v___x_6268_, v___x_6269_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___boxed(lean_object* v_a_6272_){
_start:
{
lean_object* v_res_6273_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1();
v_res_6273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6273_, 0, _res.v0);
}
return v_res_6273_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoReassignArrow___closed__3(void){
_start:
{
lean_object* v___x_6281_; lean_object* v___x_6282_; 
v___x_6281_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassignArrow___closed__2));
v___x_6282_ = l_Lean_stringToMessageData(v___x_6281_);
return v___x_6282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoReassignArrow(lean_object* v_stx_6283_, lean_object* v_dec_6284_, lean_object* v_a_6285_, lean_object* v_a_6286_, lean_object* v_a_6287_, lean_object* v_a_6288_, lean_object* v_a_6289_, lean_object* v_a_6290_, lean_object* v_a_6291_){
_start:
{
lean_object* v___x_6293_; uint8_t v___x_6294_; 
v___x_6293_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassignArrow___closed__1));
lean_inc(v_stx_6283_);
v___x_6294_ = l_Lean_Syntax_isOfKind(v_stx_6283_, v___x_6293_);
if (v___x_6294_ == 0)
{
lean_dec_ref(v_dec_6284_);
lean_dec(v_stx_6283_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6297_; lean_object* v___x_6298_; lean_object* v___x_6299_; uint8_t v___x_6300_; 
v___x_6297_ = lean_unsigned_to_nat(0u);
v___x_6298_ = l_Lean_Syntax_getArg(v_stx_6283_, v___x_6297_);
lean_dec(v_stx_6283_);
v___x_6299_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__17));
lean_inc(v___x_6298_);
v___x_6300_ = l_Lean_Syntax_isOfKind(v___x_6298_, v___x_6299_);
if (v___x_6300_ == 0)
{
lean_object* v___x_6301_; uint8_t v___x_6302_; 
v___x_6301_ = ((lean_object*)(l_Lean_Elab_Do_elabDoLetArrow___closed__3));
lean_inc(v___x_6298_);
v___x_6302_ = l_Lean_Syntax_isOfKind(v___x_6298_, v___x_6301_);
if (v___x_6302_ == 0)
{
lean_dec(v___x_6298_);
lean_dec_ref(v_dec_6284_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6305_; lean_object* v___y_6307_; lean_object* v___y_6308_; lean_object* v___y_6309_; lean_object* v___y_6310_; lean_object* v___y_6311_; lean_object* v___y_6312_; lean_object* v___y_6313_; lean_object* v___y_6314_; lean_object* v___y_6315_; lean_object* v_t_x3f_6338_; lean_object* v___y_6339_; lean_object* v___y_6340_; lean_object* v___y_6341_; lean_object* v___y_6342_; lean_object* v___y_6343_; lean_object* v___y_6344_; lean_object* v___y_6345_; lean_object* v___x_6358_; lean_object* v___x_6359_; uint8_t v___x_6360_; 
v___x_6305_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6297_);
v___x_6358_ = lean_unsigned_to_nat(1u);
v___x_6359_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6358_);
v___x_6360_ = l_Lean_Syntax_isNone(v___x_6359_);
if (v___x_6360_ == 0)
{
uint8_t v___x_6361_; 
lean_inc(v___x_6359_);
v___x_6361_ = l_Lean_Syntax_matchesNull(v___x_6359_, v___x_6358_);
if (v___x_6361_ == 0)
{
lean_dec(v___x_6359_);
lean_dec(v___x_6305_);
lean_dec(v___x_6298_);
lean_dec_ref(v_dec_6284_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6364_; lean_object* v___x_6365_; uint8_t v___x_6366_; 
v___x_6364_ = l_Lean_Syntax_getArg(v___x_6359_, v___x_6297_);
lean_dec(v___x_6359_);
v___x_6365_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_6364_);
v___x_6366_ = l_Lean_Syntax_isOfKind(v___x_6364_, v___x_6365_);
if (v___x_6366_ == 0)
{
lean_dec(v___x_6364_);
lean_dec(v___x_6305_);
lean_dec(v___x_6298_);
lean_dec_ref(v_dec_6284_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_t_x3f_6369_; lean_object* v___x_6370_; 
v_t_x3f_6369_ = l_Lean_Syntax_getArg(v___x_6364_, v___x_6358_);
lean_dec(v___x_6364_);
v___x_6370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6370_, 0, v_t_x3f_6369_);
v_t_x3f_6338_ = v___x_6370_;
v___y_6339_ = v_a_6285_;
v___y_6340_ = v_a_6286_;
v___y_6341_ = v_a_6287_;
v___y_6342_ = v_a_6288_;
v___y_6343_ = v_a_6289_;
v___y_6344_ = v_a_6290_;
v___y_6345_ = v_a_6291_;
goto v___jp_6337_;
}
}
}
else
{
lean_object* v___x_6371_; 
lean_dec(v___x_6359_);
v___x_6371_ = lean_box(0);
v_t_x3f_6338_ = v___x_6371_;
v___y_6339_ = v_a_6285_;
v___y_6340_ = v_a_6286_;
v___y_6341_ = v_a_6287_;
v___y_6342_ = v_a_6288_;
v___y_6343_ = v_a_6289_;
v___y_6344_ = v_a_6290_;
v___y_6345_ = v_a_6291_;
goto v___jp_6337_;
}
v___jp_6306_:
{
lean_object* v___x_6316_; lean_object* v___y_6317_; uint8_t v___y_6318_; 
v___x_6316_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__13));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_6316_, v___y_6314_, v___y_6315_);
v___y_6317_ = _res.v0;
v___y_6318_ = _res.v1;
}
if (v___y_6318_ == 0)
{
lean_object* v_ref_6319_; lean_object* v___x_6320_; lean_object* v___x_6321_; lean_object* v___x_6322_; lean_object* v___x_6323_; lean_object* v___x_6324_; lean_object* v___x_6325_; lean_object* v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; uint8_t v_kind_6330_; lean_object* v___x_6331_; lean_object* v___x_6332_; lean_object* v___x_6333_; 
v_ref_6319_ = lean_ctor_get(v___y_6314_, 2);
v___x_6320_ = l_Lean_mkIdentFrom(v___x_6305_, v___y_6317_, v___x_6300_);
v___x_6321_ = l_Lean_SourceInfo_fromRef(v_ref_6319_, v___x_6300_);
v___x_6322_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassign___closed__1));
v___x_6323_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__10));
v___x_6324_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_6325_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
lean_inc_n(v___x_6321_, 3);
v___x_6326_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6326_, 0, v___x_6321_);
lean_ctor_set(v___x_6326_, 1, v___x_6324_);
lean_ctor_set(v___x_6326_, 2, v___x_6325_);
v___x_6327_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_6328_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_6328_, 0, v___x_6321_);
lean_ctor_set(v___x_6328_, 1, v___x_6327_);
lean_inc(v___x_6320_);
lean_inc_ref(v___x_6326_);
v___x_6329_ = l_Lean_Syntax_node5(v___x_6321_, v___x_6323_, v___x_6305_, v___x_6326_, v___x_6326_, v___x_6328_, v___x_6320_);
v_kind_6330_ = lean_ctor_get_uint8(v_dec_6284_, sizeof(void*)*3);
v___x_6331_ = l_Lean_Syntax_node1(v___x_6321_, v___x_6322_, v___x_6329_);
v___x_6332_ = lean_box(v___x_6294_);
v___x_6333_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoElem___boxed), 11, 3);
lean_closure_set(v___x_6333_, 0, v___x_6331_);
lean_closure_set(v___x_6333_, 1, v_dec_6284_);
lean_closure_set(v___x_6333_, 2, v___x_6332_);
return l_Lean_Elab_Do_elabDoIdDecl(v___x_6320_, v___y_6307_, v___y_6308_, v___x_6333_, v_kind_6330_, v___y_6309_, v___y_6310_, v___y_6311_, v___y_6312_, v___y_6313_, v___y_6314_, v___y_6315_);
}
else
{
uint8_t v_tag_6336_; 
lean_dec(v___y_6308_);
lean_dec(v___y_6307_);
lean_dec(v___x_6305_);
lean_dec_ref(v_dec_6284_);
v_tag_6336_ = 1;
struct lean_results_1 _res = {v___y_6317_, v_tag_6336_};
return _res;
}
}
v___jp_6337_:
{
lean_object* v___x_6346_; lean_object* v_rhs_6347_; lean_object* v___x_6348_; lean_object* v___x_6349_; uint8_t v___x_6350_; 
v___x_6346_ = lean_unsigned_to_nat(3u);
v_rhs_6347_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6346_);
v___x_6348_ = lean_unsigned_to_nat(4u);
v___x_6349_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6348_);
lean_dec(v___x_6298_);
v___x_6350_ = l_Lean_Syntax_isNone(v___x_6349_);
if (v___x_6350_ == 0)
{
uint8_t v___x_6351_; 
lean_dec(v_rhs_6347_);
lean_dec(v_t_x3f_6338_);
lean_dec(v___x_6305_);
lean_dec_ref(v_dec_6284_);
v___x_6351_ = l_Lean_Syntax_matchesNull(v___x_6349_, v___x_6346_);
if (v___x_6351_ == 0)
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6354_; lean_object* v___y_6355_; uint8_t v___y_6356_; uint8_t v_tag_6357_; 
v___x_6354_ = lean_obj_once(&l_Lean_Elab_Do_elabDoReassignArrow___closed__3, &l_Lean_Elab_Do_elabDoReassignArrow___closed__3_once, _init_l_Lean_Elab_Do_elabDoReassignArrow___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Do_LetOrReassign_checkMutVars_spec__0_spec__0___redArg(v___x_6354_, v___y_6342_, v___y_6343_, v___y_6344_, v___y_6345_);
v___y_6355_ = _res.v0;
v___y_6356_ = _res.v1;
}
v_tag_6357_ = 1;
struct lean_results_1 _res = {v___y_6355_, v_tag_6357_};
return _res;
}
}
else
{
lean_dec(v___x_6349_);
v___y_6307_ = v_t_x3f_6338_;
v___y_6308_ = v_rhs_6347_;
v___y_6309_ = v___y_6339_;
v___y_6310_ = v___y_6340_;
v___y_6311_ = v___y_6341_;
v___y_6312_ = v___y_6342_;
v___y_6313_ = v___y_6343_;
v___y_6314_ = v___y_6344_;
v___y_6315_ = v___y_6345_;
goto v___jp_6306_;
}
}
}
}
else
{
lean_object* v_x_6372_; lean_object* v___y_6374_; lean_object* v_t_6375_; lean_object* v___y_6376_; lean_object* v___y_6377_; lean_object* v___y_6378_; lean_object* v___y_6379_; lean_object* v___y_6380_; lean_object* v___y_6381_; lean_object* v___y_6382_; lean_object* v_t_x3f_6409_; lean_object* v___y_6410_; lean_object* v___y_6411_; lean_object* v___y_6412_; lean_object* v___y_6413_; lean_object* v___y_6414_; lean_object* v___y_6415_; lean_object* v___y_6416_; lean_object* v___x_6431_; uint8_t v___x_6432_; 
v_x_6372_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6297_);
v___x_6431_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__43));
lean_inc(v_x_6372_);
v___x_6432_ = l_Lean_Syntax_isOfKind(v_x_6372_, v___x_6431_);
if (v___x_6432_ == 0)
{
lean_dec(v_x_6372_);
lean_dec(v___x_6298_);
lean_dec_ref(v_dec_6284_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6435_; lean_object* v___x_6436_; uint8_t v___x_6437_; 
v___x_6435_ = lean_unsigned_to_nat(1u);
v___x_6436_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6435_);
v___x_6437_ = l_Lean_Syntax_isNone(v___x_6436_);
if (v___x_6437_ == 0)
{
uint8_t v___x_6438_; 
lean_inc(v___x_6436_);
v___x_6438_ = l_Lean_Syntax_matchesNull(v___x_6436_, v___x_6435_);
if (v___x_6438_ == 0)
{
lean_dec(v___x_6436_);
lean_dec(v_x_6372_);
lean_dec(v___x_6298_);
lean_dec_ref(v_dec_6284_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v___x_6441_; lean_object* v___x_6442_; uint8_t v___x_6443_; 
v___x_6441_ = l_Lean_Syntax_getArg(v___x_6436_, v___x_6297_);
lean_dec(v___x_6436_);
v___x_6442_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__39));
lean_inc(v___x_6441_);
v___x_6443_ = l_Lean_Syntax_isOfKind(v___x_6441_, v___x_6442_);
if (v___x_6443_ == 0)
{
lean_dec(v___x_6441_);
lean_dec(v_x_6372_);
lean_dec(v___x_6298_);
lean_dec_ref(v_dec_6284_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_wrapErasedDecl_spec__0___redArg();
}
else
{
lean_object* v_t_x3f_6446_; lean_object* v___x_6447_; 
v_t_x3f_6446_ = l_Lean_Syntax_getArg(v___x_6441_, v___x_6435_);
lean_dec(v___x_6441_);
v___x_6447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6447_, 0, v_t_x3f_6446_);
v_t_x3f_6409_ = v___x_6447_;
v___y_6410_ = v_a_6285_;
v___y_6411_ = v_a_6286_;
v___y_6412_ = v_a_6287_;
v___y_6413_ = v_a_6288_;
v___y_6414_ = v_a_6289_;
v___y_6415_ = v_a_6290_;
v___y_6416_ = v_a_6291_;
goto v___jp_6408_;
}
}
}
else
{
lean_object* v___x_6448_; 
lean_dec(v___x_6436_);
v___x_6448_ = lean_box(0);
v_t_x3f_6409_ = v___x_6448_;
v___y_6410_ = v_a_6285_;
v___y_6411_ = v_a_6286_;
v___y_6412_ = v_a_6287_;
v___y_6413_ = v_a_6288_;
v___y_6414_ = v_a_6289_;
v___y_6415_ = v_a_6290_;
v___y_6416_ = v_a_6291_;
goto v___jp_6408_;
}
}
v___jp_6373_:
{
lean_object* v___x_6383_; lean_object* v___y_6384_; uint8_t v___y_6385_; 
v___x_6383_ = ((lean_object*)(l_Lean_Elab_Do_expandDoErasedArrow___closed__13));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_6383_, v___y_6381_, v___y_6382_);
v___y_6384_ = _res.v0;
v___y_6385_ = _res.v1;
}
if (v___y_6385_ == 0)
{
lean_object* v_ref_6386_; uint8_t v___x_6387_; lean_object* v___x_6388_; lean_object* v___x_6389_; lean_object* v___x_6390_; lean_object* v___x_6391_; lean_object* v___x_6392_; lean_object* v___x_6393_; lean_object* v___x_6394_; lean_object* v___x_6395_; lean_object* v___x_6396_; lean_object* v___x_6397_; lean_object* v___x_6398_; lean_object* v___x_6399_; uint8_t v_kind_6400_; lean_object* v___x_6401_; lean_object* v___x_6402_; lean_object* v___x_6403_; lean_object* v___x_6404_; 
v_ref_6386_ = lean_ctor_get(v___y_6381_, 2);
v___x_6387_ = 0;
v___x_6388_ = l_Lean_mkIdentFrom(v_x_6372_, v___y_6384_, v___x_6387_);
v___x_6389_ = l_Lean_SourceInfo_fromRef(v_ref_6386_, v___x_6387_);
v___x_6390_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassign___closed__1));
v___x_6391_ = ((lean_object*)(l_Lean_Elab_Do_elabDoErased___closed__4));
v___x_6392_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__41));
lean_inc_n(v___x_6389_, 4);
v___x_6393_ = l_Lean_Syntax_node1(v___x_6389_, v___x_6392_, v_x_6372_);
v___x_6394_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__12));
v___x_6395_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13, &l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__13);
v___x_6396_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_6396_, 0, v___x_6389_);
lean_ctor_set(v___x_6396_, 1, v___x_6394_);
lean_ctor_set(v___x_6396_, 2, v___x_6395_);
v___x_6397_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_pushTypeIntoReassignment___closed__14));
v___x_6398_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_6398_, 0, v___x_6389_);
lean_ctor_set(v___x_6398_, 1, v___x_6397_);
lean_inc(v___x_6388_);
lean_inc_ref(v___x_6396_);
v___x_6399_ = l_Lean_Syntax_node5(v___x_6389_, v___x_6391_, v___x_6393_, v___x_6396_, v___x_6396_, v___x_6398_, v___x_6388_);
v_kind_6400_ = lean_ctor_get_uint8(v_dec_6284_, sizeof(void*)*3);
v___x_6401_ = l_Lean_Syntax_node1(v___x_6389_, v___x_6390_, v___x_6399_);
v___x_6402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6402_, 0, v_t_6375_);
v___x_6403_ = lean_box(v___x_6294_);
v___x_6404_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoElem___boxed), 11, 3);
lean_closure_set(v___x_6404_, 0, v___x_6401_);
lean_closure_set(v___x_6404_, 1, v_dec_6284_);
lean_closure_set(v___x_6404_, 2, v___x_6403_);
return l_Lean_Elab_Do_elabDoIdDecl(v___x_6388_, v___x_6402_, v___y_6374_, v___x_6404_, v_kind_6400_, v___y_6376_, v___y_6377_, v___y_6378_, v___y_6379_, v___y_6380_, v___y_6381_, v___y_6382_);
}
else
{
uint8_t v_tag_6407_; 
lean_dec(v_t_6375_);
lean_dec(v___y_6374_);
lean_dec(v_x_6372_);
lean_dec_ref(v_dec_6284_);
v_tag_6407_ = 1;
struct lean_results_1 _res = {v___y_6384_, v_tag_6407_};
return _res;
}
}
v___jp_6408_:
{
lean_object* v___x_6417_; lean_object* v_rhs_6418_; lean_object* v___y_6419_; uint8_t v___y_6420_; 
v___x_6417_ = lean_unsigned_to_nat(3u);
v_rhs_6418_ = l_Lean_Syntax_getArg(v___x_6298_, v___x_6417_);
lean_dec(v___x_6298_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_throwUnlessMutVarDeclared(v_x_6372_, v___y_6410_, v___y_6411_, v___y_6412_, v___y_6413_, v___y_6414_, v___y_6415_, v___y_6416_);
v___y_6419_ = _res.v0;
v___y_6420_ = _res.v1;
}
if (v___y_6420_ == 0)
{
lean_dec(v___y_6419_);
if (!lean_is_scalar(v_t_x3f_6409_))
{
lean_object* v_val_6429_; 
v_val_6429_ = lean_ctor_get(v_t_x3f_6409_, 0);
lean_inc(v_val_6429_);
lean_dec_ref_known(v_t_x3f_6409_, 1);
v___y_6374_ = v_rhs_6418_;
v_t_6375_ = v_val_6429_;
v___y_6376_ = v___y_6410_;
v___y_6377_ = v___y_6411_;
v___y_6378_ = v___y_6412_;
v___y_6379_ = v___y_6413_;
v___y_6380_ = v___y_6414_;
v___y_6381_ = v___y_6415_;
v___y_6382_ = v___y_6416_;
goto v___jp_6373_;
}
else
{
lean_object* v___x_6421_; lean_object* v___y_6422_; uint8_t v___y_6423_; 
v___x_6421_ = l_Lean_TSyntax_getId(v_x_6372_);
{
struct lean_results_1 _res = l_Lean_Meta_getLocalDeclFromUserName(v___x_6421_, v___y_6413_, v___y_6414_, v___y_6415_, v___y_6416_);
v___y_6422_ = _res.v0;
v___y_6423_ = _res.v1;
}
if (v___y_6423_ == 0)
{
lean_object* v___x_6424_; lean_object* v___y_6425_; uint8_t v___y_6426_; 
v___x_6424_ = l_Lean_LocalDecl_type(v___y_6422_);
lean_dec(v___y_6422_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v___x_6424_, v___y_6411_, v___y_6412_, v___y_6413_, v___y_6414_, v___y_6415_, v___y_6416_);
v___y_6425_ = _res.v0;
v___y_6426_ = _res.v1;
}
if (v___y_6426_ == 0)
{
v___y_6374_ = v_rhs_6418_;
v_t_6375_ = v___y_6425_;
v___y_6376_ = v___y_6410_;
v___y_6377_ = v___y_6411_;
v___y_6378_ = v___y_6412_;
v___y_6379_ = v___y_6413_;
v___y_6380_ = v___y_6414_;
v___y_6381_ = v___y_6415_;
v___y_6382_ = v___y_6416_;
goto v___jp_6373_;
}
else
{
uint8_t v_tag_6427_; 
lean_dec(v_rhs_6418_);
lean_dec(v_x_6372_);
lean_dec_ref(v_dec_6284_);
v_tag_6427_ = 1;
struct lean_results_1 _res = {v___y_6425_, v_tag_6427_};
return _res;
}
}
else
{
uint8_t v_tag_6428_; 
lean_dec(v_rhs_6418_);
lean_dec(v_x_6372_);
lean_dec_ref(v_dec_6284_);
v_tag_6428_ = 1;
struct lean_results_1 _res = {v___y_6422_, v_tag_6428_};
return _res;
}
}
}
else
{
uint8_t v_tag_6430_; 
lean_dec(v_rhs_6418_);
lean_dec(v_t_x3f_6409_);
lean_dec(v_x_6372_);
lean_dec_ref(v_dec_6284_);
v_tag_6430_ = 1;
struct lean_results_1 _res = {v___y_6419_, v_tag_6430_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoReassignArrow___boxed(lean_object* v_stx_6449_, lean_object* v_dec_6450_, lean_object* v_a_6451_, lean_object* v_a_6452_, lean_object* v_a_6453_, lean_object* v_a_6454_, lean_object* v_a_6455_, lean_object* v_a_6456_, lean_object* v_a_6457_, lean_object* v_a_6458_){
_start:
{
lean_object* v_res_6459_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoReassignArrow(v_stx_6449_, v_dec_6450_, v_a_6451_, v_a_6452_, v_a_6453_, v_a_6454_, v_a_6455_, v_a_6456_, v_a_6457_);
v_res_6459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6459_, 0, _res.v0);
}
lean_dec(v_a_6457_);
lean_dec_ref(v_a_6456_);
lean_dec(v_a_6455_);
lean_dec_ref(v_a_6454_);
lean_dec(v_a_6453_);
lean_dec_ref(v_a_6452_);
lean_dec_ref(v_a_6451_);
return v_res_6459_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1(){
_start:
{
lean_object* v___x_6467_; lean_object* v___x_6468_; lean_object* v___x_6469_; lean_object* v___x_6470_; 
v___x_6467_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_6468_ = ((lean_object*)(l_Lean_Elab_Do_elabDoReassignArrow___closed__1));
v___x_6469_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___closed__1));
v___x_6470_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoReassignArrow___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_6467_, v___x_6468_, v___x_6469_, v___x_6470_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___boxed(lean_object* v_a_6473_){
_start:
{
lean_object* v_res_6474_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1();
v_res_6474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6474_, 0, _res.v0);
}
return v_res_6474_;
}
}
lean_object* runtime_initialize_Lean_Elab_Do_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Do_PatternVar(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_BuiltinDo_Let(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinDo_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_PatternVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLet___regBuiltin_Lean_Elab_Do_elabDoLet__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoErased___regBuiltin_Lean_Elab_Do_elabDoErased__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_expandDoErasedArrow___regBuiltin_Lean_Elab_Do_expandDoErasedArrow__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoHave___regBuiltin_Lean_Elab_Do_elabDoHave__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetRec___regBuiltin_Lean_Elab_Do_elabDoLetRec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassign___regBuiltin_Lean_Elab_Do_elabDoReassign__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetElse___regBuiltin_Lean_Elab_Do_elabDoLetElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoLetArrow___regBuiltin_Lean_Elab_Do_elabDoLetArrow__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_Let_0__Lean_Elab_Do_elabDoReassignArrow___regBuiltin_Lean_Elab_Do_elabDoReassignArrow__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_Erased(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_BuiltinDo_Let(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_Erased(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Erased(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Do(uint8_t builtin);
lean_object* initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_PatternVar(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_BuiltinDo_Let(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Erased(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_BuiltinDo_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_PatternVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinDo_Let(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_BuiltinDo_Let(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_BuiltinDo_Let(builtin);
}
#ifdef __cplusplus
}
#endif
