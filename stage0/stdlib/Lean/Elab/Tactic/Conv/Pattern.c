// Lean compiler output
// Module: Lean.Elab.Tactic.Conv.Pattern
// Imports: public import Lean.Elab.Tactic.Simp public import Lean.Elab.Tactic.Conv.Basic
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
struct lean_results_1 l_Lean_Elab_Tactic_Conv_getRhs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Context_setMemoize(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_openAbstractMVarsResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Expr_toHeadIndex(lean_object*);
uint8_t l_Lean_instBEqHeadIndex_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Conv_mkConvGoalFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_List_getLast_x3f___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_getSimpCongrTheorems___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Simp_neutralConfig;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_abstractMVars(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorryImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withoutModifyingElabMetaStateWithInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Conv_getLhs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_TSyntax_getNat(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_matchPattern_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_matchPattern_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_matchPattern_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_matchPattern_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_all_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_all_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_occs_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_occs_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_PatternMatchState_isDone(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_isDone___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_PatternMatchState_isReady(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_isReady___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_skip(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_accept(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "positive integer expected"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8___boxed(lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__4;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__5;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "`pattern` conv tactic failed, pattern was not found"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`pattern` conv tactic failed, pattern was found only "};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__9_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__10;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " times but "};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__11_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__12;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " expected"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__13_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__14;
static const lean_array_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__15_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "occurrence list is not distinct"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__16 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__16_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__17;
static const lean_closure_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Conv_evalPattern___lam__4___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__18_value;
static const lean_closure_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Conv_evalPattern___lam__5___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__19 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__19_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__20_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__21 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__21_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__21_value)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__22 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__22_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "occsWildcard"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__23 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__23_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "occsIndexed"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__24 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__24_value;
static const lean_array_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__25 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__25_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__25_value)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__26 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__26_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "occs"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__27 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__27_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__8(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___boxed(lean_object**);
static const lean_closure_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Conv_evalPattern___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Conv_evalPattern___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Conv_evalPattern___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Conv"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "pattern"};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__5_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__6_value),LEAN_SCALAR_PTR_LITERAL(51, 212, 92, 235, 115, 8, 100, 36)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__7_value),LEAN_SCALAR_PTR_LITERAL(59, 139, 144, 223, 221, 17, 152, 53)}};
static const lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "evalPattern"};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__5_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Conv_evalPattern___closed__6_value),LEAN_SCALAR_PTR_LITERAL(32, 213, 99, 98, 130, 128, 15, 129)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(91, 226, 241, 79, 162, 140, 83, 90)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(105) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(142) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__0_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(105) << 1) | 1)),((lean_object*)(((size_t)(54) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(105) << 1) | 1)),((lean_object*)(((size_t)(65) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__3_value),((lean_object*)(((size_t)(54) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__4_value),((lean_object*)(((size_t)(65) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg(lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___y_7_; uint8_t v___y_8_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpCongrTheorems___redArg(v_a_5_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
if (v___y_8_ == 0)
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = l_Lean_Meta_Simp_neutralConfig;
v___x_10_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg___closed__0));
v___x_11_ = l_Lean_Options_empty;
return l_Lean_Meta_Simp_mkContext___redArg(v___x_9_, v___x_10_, v___y_7_, v___x_11_, v_a_3_, v_a_4_, v_a_5_);
}
else
{
uint8_t v_tag_14_; 
v_tag_14_ = 1;
struct lean_results_1 _res = {v___y_7_, v_tag_14_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg___boxed(lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg(v_a_15_, v_a_16_, v_a_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v_a_17_);
lean_dec_ref(v_a_16_);
lean_dec_ref(v_a_15_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext(lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
return l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg(v_a_20_, v_a_22_, v_a_23_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___boxed(lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext(v_a_27_, v_a_28_, v_a_29_, v_a_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v_a_30_);
lean_dec_ref(v_a_29_);
lean_dec(v_a_28_);
lean_dec_ref(v_a_27_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f(lean_object* v_pattern_35_, lean_object* v_e_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
lean_inc_ref(v_e_36_);
v___x_42_ = l_Lean_Expr_toHeadIndex(v_e_36_);
lean_inc_ref(v_pattern_35_);
v___x_43_ = l_Lean_Expr_toHeadIndex(v_pattern_35_);
v___x_44_ = l_Lean_instBEqHeadIndex_beq(v___x_42_, v___x_43_);
lean_dec(v___x_43_);
lean_dec(v___x_42_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; uint8_t v_tag_46_; 
lean_dec_ref(v_e_36_);
lean_dec_ref(v_pattern_35_);
v___x_45_ = lean_box(0);
v_tag_46_ = 0;
struct lean_results_1 _res = {v___x_45_, v_tag_46_};
return _res;
}
else
{
lean_object* v___y_47_; uint8_t v___y_48_; 
lean_inc_ref(v_e_36_);
lean_inc_ref(v_pattern_35_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_pattern_35_, v_e_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
uint8_t v___x_49_; 
v___x_49_ = lean_unbox(v___y_47_);
lean_dec(v___y_47_);
if (v___x_49_ == 0)
{
uint8_t v___x_50_; 
v___x_50_ = l_Lean_Expr_isApp(v_e_36_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; uint8_t v_tag_52_; 
lean_dec_ref(v_e_36_);
lean_dec_ref(v_pattern_35_);
v___x_51_ = lean_box(0);
v_tag_52_ = 0;
struct lean_results_1 _res = {v___x_51_, v_tag_52_};
return _res;
}
else
{
lean_object* v___x_53_; lean_object* v___y_54_; uint8_t v___y_55_; 
v___x_53_ = l_Lean_Expr_appFn_x21(v_e_36_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f(v_pattern_35_, v___x_53_, v_a_37_, v_a_38_, v_a_39_, v_a_40_);
v___y_54_ = _res.v0;
v___y_55_ = _res.v1;
}
if (v___y_55_ == 0)
{
if (!lean_is_scalar(v___y_54_))
{
lean_object* v_val_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_75_; 
v_val_56_ = lean_ctor_get(v___y_54_, 0);
v_isSharedCheck_75_ = !lean_is_exclusive(v___y_54_);
if (v_isSharedCheck_75_ == 0)
{
v___x_58_ = v___y_54_;
v_isShared_59_ = v_isSharedCheck_75_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_val_56_);
lean_dec(v___y_54_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_75_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v_fst_60_; lean_object* v_snd_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_74_; 
v_fst_60_ = lean_ctor_get(v_val_56_, 0);
v_snd_61_ = lean_ctor_get(v_val_56_, 1);
v_isSharedCheck_74_ = !lean_is_exclusive(v_val_56_);
if (v_isSharedCheck_74_ == 0)
{
v___x_63_ = v_val_56_;
v_isShared_64_ = v_isSharedCheck_74_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_snd_61_);
lean_inc(v_fst_60_);
lean_dec(v_val_56_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_74_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_68_; 
v___x_65_ = l_Lean_Expr_appArg_x21(v_e_36_);
lean_dec_ref(v_e_36_);
v___x_66_ = lean_array_push(v_snd_61_, v___x_65_);
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v___x_66_);
v___x_68_ = v___x_63_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_fst_60_);
lean_ctor_set(v_reuseFailAlloc_73_, 1, v___x_66_);
v___x_68_ = v_reuseFailAlloc_73_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
lean_object* v___x_70_; 
if (v_isShared_59_ == 0)
{
lean_ctor_set(v___x_58_, 0, v___x_68_);
v___x_70_ = v___x_58_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v___x_68_);
v___x_70_ = v_reuseFailAlloc_72_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
uint8_t v_tag_71_; 
v_tag_71_ = 0;
struct lean_results_1 _res = {v___x_70_, v_tag_71_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_36_);
struct lean_results_1 _res = {v___y_54_, v___y_55_};
return _res;
}
}
else
{
lean_dec_ref(v_e_36_);
struct lean_results_1 _res = {v___y_54_, v___y_55_};
return _res;
}
}
}
else
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
lean_dec_ref(v_pattern_35_);
v___x_76_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f___closed__0));
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v_e_36_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
else
{
uint8_t v_tag_80_; 
lean_dec_ref(v_e_36_);
lean_dec_ref(v_pattern_35_);
v_tag_80_ = 1;
struct lean_results_1 _res = {v___y_47_, v_tag_80_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f___boxed(lean_object* v_pattern_81_, lean_object* v_e_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f(v_pattern_81_, v_e_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg(lean_object* v_k_89_, uint8_t v_allowLevelAssignments_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
lean_object* v___y_96_; uint8_t v___y_97_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_90_, v_k_89_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
uint8_t v_tag_98_; 
v_tag_98_ = 0;
struct lean_results_1 _res = {v___y_96_, v_tag_98_};
return _res;
}
else
{
uint8_t v_tag_99_; 
v_tag_99_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_99_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg___boxed(lean_object* v_k_100_, lean_object* v_allowLevelAssignments_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_107_; lean_object* v_res_108_; 
v_allowLevelAssignments_boxed_107_ = lean_unbox(v_allowLevelAssignments_101_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg(v_k_100_, v_allowLevelAssignments_boxed_107_, v___y_102_, v___y_103_, v___y_104_, v___y_105_);
v_res_108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_108_, 0, _res.v0);
}
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
return v_res_108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0(lean_object* v_00_u03b1_109_, lean_object* v_k_110_, uint8_t v_allowLevelAssignments_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg(v_k_110_, v_allowLevelAssignments_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___boxed(lean_object* v_00_u03b1_119_, lean_object* v_k_120_, lean_object* v_allowLevelAssignments_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_127_; lean_object* v_res_128_; 
v_allowLevelAssignments_boxed_127_ = lean_unbox(v_allowLevelAssignments_121_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0(v_00_u03b1_119_, v_k_120_, v_allowLevelAssignments_boxed_127_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_matchPattern_x3f___lam__0(lean_object* v_pattern_129_, lean_object* v_e_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v___y_137_; lean_object* v___y_142_; uint8_t v___y_143_; 
{
struct lean_results_1 _res = l_Lean_Meta_openAbstractMVarsResult(v_pattern_129_, v___y_131_, v___y_132_, v___y_133_, v___y_134_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
lean_object* v_snd_144_; lean_object* v_snd_145_; lean_object* v___x_146_; uint8_t v_transparency_147_; uint8_t v___x_148_; uint8_t v___x_149_; 
v_snd_144_ = lean_ctor_get(v___y_142_, 1);
lean_inc(v_snd_144_);
lean_dec(v___y_142_);
v_snd_145_ = lean_ctor_get(v_snd_144_, 1);
lean_inc(v_snd_145_);
lean_dec(v_snd_144_);
v___x_146_ = l_Lean_Meta_Context_config(v___y_131_);
v_transparency_147_ = lean_ctor_get_uint8(v___x_146_, 9);
lean_dec_ref(v___x_146_);
v___x_148_ = 2;
v___x_149_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_object* v_keyedConfig_150_; uint8_t v_trackZetaDelta_151_; lean_object* v_zetaDeltaSet_152_; lean_object* v_lctx_153_; lean_object* v_localInstances_154_; lean_object* v_defEqCtx_x3f_155_; lean_object* v_synthPendingDepth_156_; lean_object* v_customCanUnfoldPredicate_x3f_157_; uint8_t v_univApprox_158_; uint8_t v_inTypeClassResolution_159_; uint8_t v_cacheInferType_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_169_; 
v_keyedConfig_150_ = lean_ctor_get(v___y_131_, 0);
v_trackZetaDelta_151_ = lean_ctor_get_uint8(v___y_131_, sizeof(void*)*7);
v_zetaDeltaSet_152_ = lean_ctor_get(v___y_131_, 1);
v_lctx_153_ = lean_ctor_get(v___y_131_, 2);
v_localInstances_154_ = lean_ctor_get(v___y_131_, 3);
v_defEqCtx_x3f_155_ = lean_ctor_get(v___y_131_, 4);
v_synthPendingDepth_156_ = lean_ctor_get(v___y_131_, 5);
v_customCanUnfoldPredicate_x3f_157_ = lean_ctor_get(v___y_131_, 6);
v_univApprox_158_ = lean_ctor_get_uint8(v___y_131_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_159_ = lean_ctor_get_uint8(v___y_131_, sizeof(void*)*7 + 2);
v_cacheInferType_160_ = lean_ctor_get_uint8(v___y_131_, sizeof(void*)*7 + 3);
v_isSharedCheck_169_ = !lean_is_exclusive(v___y_131_);
if (v_isSharedCheck_169_ == 0)
{
v___x_162_ = v___y_131_;
v_isShared_163_ = v_isSharedCheck_169_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_157_);
lean_inc(v_synthPendingDepth_156_);
lean_inc(v_defEqCtx_x3f_155_);
lean_inc(v_localInstances_154_);
lean_inc(v_lctx_153_);
lean_inc(v_zetaDeltaSet_152_);
lean_inc(v_keyedConfig_150_);
lean_dec(v___y_131_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_169_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_164_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_148_, v_keyedConfig_150_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 0, v___x_164_);
v___x_166_ = v___x_162_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_zetaDeltaSet_152_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v_lctx_153_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_localInstances_154_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v_defEqCtx_x3f_155_);
lean_ctor_set(v_reuseFailAlloc_168_, 5, v_synthPendingDepth_156_);
lean_ctor_set(v_reuseFailAlloc_168_, 6, v_customCanUnfoldPredicate_x3f_157_);
lean_ctor_set_uint8(v_reuseFailAlloc_168_, sizeof(void*)*7, v_trackZetaDelta_151_);
lean_ctor_set_uint8(v_reuseFailAlloc_168_, sizeof(void*)*7 + 1, v_univApprox_158_);
lean_ctor_set_uint8(v_reuseFailAlloc_168_, sizeof(void*)*7 + 2, v_inTypeClassResolution_159_);
lean_ctor_set_uint8(v_reuseFailAlloc_168_, sizeof(void*)*7 + 3, v_cacheInferType_160_);
v___x_166_ = v_reuseFailAlloc_168_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_167_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f(v_snd_145_, v_e_130_, v___x_166_, v___y_132_, v___y_133_, v___y_134_);
v___x_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_167_, 0, _res.v0);
}
lean_dec_ref(v___x_166_);
v___y_137_ = v___x_167_;
goto v___jp_136_;
}
}
}
else
{
lean_object* v___x_170_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_matchPattern_x3f_go_x3f(v_snd_145_, v_e_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_);
v___x_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_170_, 0, _res.v0);
}
lean_dec_ref(v___y_131_);
v___y_137_ = v___x_170_;
goto v___jp_136_;
}
}
else
{
uint8_t v_tag_171_; 
lean_dec_ref(v___y_131_);
lean_dec_ref(v_e_130_);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_171_};
return _res;
}
v___jp_136_:
{
if (lean_ptr_tag(v___y_137_) == 0)
{
lean_object* v_a_138_; uint8_t v_tag_139_; 
v_a_138_ = lean_ctor_get(v___y_137_, 0);
lean_inc(v_a_138_);
lean_dec_ref_known(v___y_137_, 1);
v_tag_139_ = 0;
struct lean_results_1 _res = {v_a_138_, v_tag_139_};
return _res;
}
else
{
lean_object* v_a_140_; uint8_t v_tag_141_; 
v_a_140_ = lean_ctor_get(v___y_137_, 0);
lean_inc(v_a_140_);
lean_dec_ref_known(v___y_137_, 1);
v_tag_141_ = 1;
struct lean_results_1 _res = {v_a_140_, v_tag_141_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_matchPattern_x3f___lam__0___boxed(lean_object* v_pattern_172_, lean_object* v_e_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_matchPattern_x3f___lam__0(v_pattern_172_, v_e_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_matchPattern_x3f(lean_object* v_pattern_180_, lean_object* v_e_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
lean_object* v___f_187_; uint8_t v___x_188_; 
v___f_187_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_matchPattern_x3f___lam__0___boxed), 7, 2);
lean_closure_set(v___f_187_, 0, v_pattern_180_);
lean_closure_set(v___f_187_, 1, v_e_181_);
v___x_188_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Elab_Tactic_Conv_matchPattern_x3f_spec__0___redArg(v___f_187_, v___x_188_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_matchPattern_x3f___boxed(lean_object* v_pattern_191_, lean_object* v_e_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_matchPattern_x3f(v_pattern_191_, v_e_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec_ref(v_a_193_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorIdx___impl(lean_object* v_x_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = lean_obj_tag_nat(v_x_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorIdx___impl___boxed(lean_object* v_x_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorIdx___impl(v_x_201_);
lean_dec_ref(v_x_201_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(lean_object* v_t_203_, lean_object* v_k_204_){
_start:
{
if (lean_ptr_tag(v_t_203_) == 0)
{
lean_object* v_subgoals_205_; lean_object* v___x_206_; 
v_subgoals_205_ = lean_ctor_get(v_t_203_, 0);
lean_inc_ref(v_subgoals_205_);
lean_dec_ref_known(v_t_203_, 1);
v___x_206_ = lean_apply_1(v_k_204_, v_subgoals_205_);
return v___x_206_;
}
else
{
lean_object* v_subgoals_207_; lean_object* v_idx_208_; lean_object* v_remaining_209_; lean_object* v___x_210_; 
v_subgoals_207_ = lean_ctor_get(v_t_203_, 0);
lean_inc_ref(v_subgoals_207_);
v_idx_208_ = lean_ctor_get(v_t_203_, 1);
lean_inc(v_idx_208_);
v_remaining_209_ = lean_ctor_get(v_t_203_, 2);
lean_inc(v_remaining_209_);
lean_dec_ref_known(v_t_203_, 3);
v___x_210_ = lean_apply_3(v_k_204_, v_subgoals_207_, v_idx_208_, v_remaining_209_);
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim(lean_object* v_motive_211_, lean_object* v_ctorIdx_212_, lean_object* v_t_213_, lean_object* v_h_214_, lean_object* v_k_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(v_t_213_, v_k_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___boxed(lean_object* v_motive_217_, lean_object* v_ctorIdx_218_, lean_object* v_t_219_, lean_object* v_h_220_, lean_object* v_k_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim(v_motive_217_, v_ctorIdx_218_, v_t_219_, v_h_220_, v_k_221_);
lean_dec(v_ctorIdx_218_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_all_elim___redArg(lean_object* v_t_223_, lean_object* v_all_224_){
_start:
{
lean_object* v___x_225_; 
v___x_225_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(v_t_223_, v_all_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_all_elim(lean_object* v_motive_226_, lean_object* v_t_227_, lean_object* v_h_228_, lean_object* v_all_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(v_t_227_, v_all_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_occs_elim___redArg(lean_object* v_t_231_, lean_object* v_occs_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(v_t_231_, v_occs_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_occs_elim(lean_object* v_motive_234_, lean_object* v_t_235_, lean_object* v_h_236_, lean_object* v_occs_237_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_ctorElim___redArg(v_t_235_, v_occs_237_);
return v___x_238_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_PatternMatchState_isDone(lean_object* v_x_239_){
_start:
{
if (lean_ptr_tag(v_x_239_) == 0)
{
uint8_t v___x_240_; 
v___x_240_ = 0;
return v___x_240_;
}
else
{
lean_object* v_remaining_241_; uint8_t v___x_242_; 
v_remaining_241_ = lean_ctor_get(v_x_239_, 2);
v___x_242_ = l_List_isEmpty___redArg(v_remaining_241_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_isDone___boxed(lean_object* v_x_243_){
_start:
{
uint8_t v_res_244_; lean_object* v_r_245_; 
v_res_244_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_isDone(v_x_243_);
lean_dec_ref(v_x_243_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_PatternMatchState_isReady(lean_object* v_x_246_){
_start:
{
if (lean_ptr_tag(v_x_246_) == 0)
{
uint8_t v___x_247_; 
v___x_247_ = 1;
return v___x_247_;
}
else
{
lean_object* v_remaining_248_; 
v_remaining_248_ = lean_ctor_get(v_x_246_, 2);
if (lean_obj_tag(v_remaining_248_) == 1)
{
lean_object* v_head_249_; lean_object* v_idx_250_; lean_object* v_fst_251_; uint8_t v___x_252_; 
v_head_249_ = lean_ctor_get(v_remaining_248_, 0);
v_idx_250_ = lean_ctor_get(v_x_246_, 1);
v_fst_251_ = lean_ctor_get(v_head_249_, 0);
v___x_252_ = lean_nat_dec_eq(v_idx_250_, v_fst_251_);
return v___x_252_;
}
else
{
uint8_t v___x_253_; 
v___x_253_ = 0;
return v___x_253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_isReady___boxed(lean_object* v_x_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_isReady(v_x_254_);
lean_dec_ref(v_x_254_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_skip(lean_object* v_x_257_){
_start:
{
if (lean_ptr_tag(v_x_257_) == 1)
{
lean_object* v_subgoals_258_; lean_object* v_idx_259_; lean_object* v_remaining_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_269_; 
v_subgoals_258_ = lean_ctor_get(v_x_257_, 0);
v_idx_259_ = lean_ctor_get(v_x_257_, 1);
v_remaining_260_ = lean_ctor_get(v_x_257_, 2);
v_isSharedCheck_269_ = !lean_is_exclusive(v_x_257_);
if (v_isSharedCheck_269_ == 0)
{
v___x_262_ = v_x_257_;
v_isShared_263_ = v_isSharedCheck_269_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_remaining_260_);
lean_inc(v_idx_259_);
lean_inc(v_subgoals_258_);
lean_dec(v_x_257_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_269_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
v___x_264_ = lean_unsigned_to_nat(1u);
v___x_265_ = lean_nat_add(v_idx_259_, v___x_264_);
lean_dec(v_idx_259_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_265_);
v___x_267_ = v___x_262_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_subgoals_258_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v_remaining_260_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
else
{
return v_x_257_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_PatternMatchState_accept(lean_object* v_mvarId_270_, lean_object* v_x_271_){
_start:
{
if (lean_ptr_tag(v_x_271_) == 0)
{
lean_object* v_subgoals_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_280_; 
v_subgoals_272_ = lean_ctor_get(v_x_271_, 0);
v_isSharedCheck_280_ = !lean_is_exclusive(v_x_271_);
if (v_isSharedCheck_280_ == 0)
{
v___x_274_ = v_x_271_;
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_subgoals_272_);
lean_dec(v_x_271_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_278_; 
v___x_276_ = lean_array_push(v_subgoals_272_, v_mvarId_270_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 0, v___x_276_);
v___x_278_ = v___x_274_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_276_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
else
{
lean_object* v_remaining_281_; 
v_remaining_281_ = lean_ctor_get(v_x_271_, 2);
if (lean_obj_tag(v_remaining_281_) == 1)
{
lean_object* v_head_282_; lean_object* v_subgoals_283_; lean_object* v_idx_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_304_; 
lean_inc_ref(v_remaining_281_);
v_head_282_ = lean_ctor_get(v_remaining_281_, 0);
lean_inc(v_head_282_);
v_subgoals_283_ = lean_ctor_get(v_x_271_, 0);
v_idx_284_ = lean_ctor_get(v_x_271_, 1);
v_isSharedCheck_304_ = !lean_is_exclusive(v_x_271_);
if (v_isSharedCheck_304_ == 0)
{
lean_object* v_unused_305_; 
v_unused_305_ = lean_ctor_get(v_x_271_, 2);
lean_dec(v_unused_305_);
v___x_286_ = v_x_271_;
v_isShared_287_ = v_isSharedCheck_304_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_idx_284_);
lean_inc(v_subgoals_283_);
lean_dec(v_x_271_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_304_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v_tail_288_; lean_object* v_snd_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_302_; 
v_tail_288_ = lean_ctor_get(v_remaining_281_, 1);
lean_inc(v_tail_288_);
lean_dec_ref_known(v_remaining_281_, 2);
v_snd_289_ = lean_ctor_get(v_head_282_, 1);
v_isSharedCheck_302_ = !lean_is_exclusive(v_head_282_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; 
v_unused_303_ = lean_ctor_get(v_head_282_, 0);
lean_dec(v_unused_303_);
v___x_291_ = v_head_282_;
v_isShared_292_ = v_isSharedCheck_302_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_snd_289_);
lean_dec(v_head_282_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_302_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_294_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v_mvarId_270_);
lean_ctor_set(v___x_291_, 0, v_snd_289_);
v___x_294_ = v___x_291_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_snd_289_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_mvarId_270_);
v___x_294_ = v_reuseFailAlloc_301_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_295_ = lean_array_push(v_subgoals_283_, v___x_294_);
v___x_296_ = lean_unsigned_to_nat(1u);
v___x_297_ = lean_nat_add(v_idx_284_, v___x_296_);
lean_dec(v_idx_284_);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 2, v_tail_288_);
lean_ctor_set(v___x_286_, 1, v___x_297_);
lean_ctor_set(v___x_286_, 0, v___x_295_);
v___x_299_ = v___x_286_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_295_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v_tail_288_);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
return v___x_299_;
}
}
}
}
}
else
{
lean_dec(v_mvarId_270_);
return v_x_271_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg(lean_object* v_as_306_, size_t v_sz_307_, size_t v_i_308_, lean_object* v_b_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
uint8_t v___x_315_; 
v___x_315_ = lean_usize_dec_lt(v_i_308_, v_sz_307_);
if (v___x_315_ == 0)
{
uint8_t v_tag_316_; 
v_tag_316_ = 0;
struct lean_results_1 _res = {v_b_309_, v_tag_316_};
return _res;
}
else
{
lean_object* v_a_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
v_a_317_ = lean_array_uget_borrowed(v_as_306_, v_i_308_);
lean_inc(v_a_317_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_b_309_, v_a_317_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
size_t v___x_320_; size_t v___x_321_; 
v___x_320_ = ((size_t)1ULL);
v___x_321_ = lean_usize_add(v_i_308_, v___x_320_);
v_i_308_ = v___x_321_;
v_b_309_ = v___y_318_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg___boxed(lean_object* v_as_324_, lean_object* v_sz_325_, lean_object* v_i_326_, lean_object* v_b_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_){
_start:
{
size_t v_sz_boxed_333_; size_t v_i_boxed_334_; lean_object* v_res_335_; 
v_sz_boxed_333_ = lean_unbox_usize(v_sz_325_);
lean_dec(v_sz_325_);
v_i_boxed_334_ = lean_unbox_usize(v_i_326_);
lean_dec(v_i_326_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg(v_as_324_, v_sz_boxed_333_, v_i_boxed_334_, v_b_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec_ref(v_as_324_);
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre(lean_object* v_pattern_338_, lean_object* v_state_339_, lean_object* v_e_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_349_; uint8_t v___x_350_; uint8_t v___x_351_; 
v___x_349_ = lean_st_ref_get(v_state_339_);
v___x_350_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_isDone(v___x_349_);
lean_dec(v___x_349_);
v___x_351_ = 1;
if (v___x_350_ == 0)
{
lean_object* v___y_352_; uint8_t v___y_353_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_matchPattern_x3f(v_pattern_338_, v_e_340_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
if (v___y_353_ == 0)
{
if (lean_obj_tag(v___y_352_) == 1)
{
lean_object* v_val_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_389_; 
v_val_354_ = lean_ctor_get(v___y_352_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___y_352_);
if (v_isSharedCheck_389_ == 0)
{
v___x_356_ = v___y_352_;
v_isShared_357_ = v_isSharedCheck_389_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_val_354_);
lean_dec(v___y_352_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_389_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v_fst_358_; lean_object* v_snd_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v_fst_358_ = lean_ctor_get(v_val_354_, 0);
lean_inc(v_fst_358_);
v_snd_359_ = lean_ctor_get(v_val_354_, 1);
lean_inc(v_snd_359_);
lean_dec(v_val_354_);
v___x_360_ = lean_st_ref_get(v_state_339_);
v___x_361_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_isReady(v___x_360_);
lean_dec(v___x_360_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v_tag_366_; 
lean_dec(v_snd_359_);
lean_dec(v_fst_358_);
lean_del_object(v___x_356_);
v___x_362_ = lean_st_ref_take(v_state_339_);
v___x_363_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_skip(v___x_362_);
v___x_364_ = lean_st_ref_put(v_state_339_, v___x_363_);
v___x_365_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___closed__0));
v_tag_366_ = 0;
struct lean_results_1 _res = {v___x_365_, v_tag_366_};
return _res;
}
else
{
lean_object* v___x_367_; lean_object* v___y_368_; uint8_t v___y_369_; 
v___x_367_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_mkConvGoalFor(v_fst_358_, v___x_367_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
v___y_368_ = _res.v0;
v___y_369_ = _res.v1;
}
if (v___y_369_ == 0)
{
lean_object* v_fst_370_; lean_object* v_snd_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; size_t v_sz_376_; size_t v___x_377_; lean_object* v___y_378_; uint8_t v___y_379_; 
v_fst_370_ = lean_ctor_get(v___y_368_, 0);
lean_inc(v_fst_370_);
v_snd_371_ = lean_ctor_get(v___y_368_, 1);
lean_inc(v_snd_371_);
lean_dec(v___y_368_);
v___x_372_ = lean_st_ref_take(v_state_339_);
v___x_373_ = l_Lean_Expr_mvarId_x21(v_snd_371_);
v___x_374_ = l_Lean_Elab_Tactic_Conv_PatternMatchState_accept(v___x_373_, v___x_372_);
v___x_375_ = lean_st_ref_put(v_state_339_, v___x_374_);
v_sz_376_ = lean_array_size(v_snd_359_);
v___x_377_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg(v_snd_359_, v_sz_376_, v___x_377_, v_snd_371_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
v___y_378_ = _res.v0;
v___y_379_ = _res.v1;
}
if (v___y_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_380_ = l_Lean_mkAppN(v_fst_370_, v_snd_359_);
lean_dec(v_snd_359_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___y_378_);
v___x_382_ = v___x_356_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v___y_378_);
v___x_382_ = v_reuseFailAlloc_386_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v_tag_385_; 
v___x_383_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_383_, 0, v___x_380_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
lean_ctor_set_uint8(v___x_383_, sizeof(void*)*2, v___x_351_);
v___x_384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
v_tag_385_ = 0;
struct lean_results_1 _res = {v___x_384_, v_tag_385_};
return _res;
}
}
else
{
uint8_t v_tag_387_; 
lean_dec(v_fst_370_);
lean_dec(v_snd_359_);
lean_del_object(v___x_356_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_378_, v_tag_387_};
return _res;
}
}
else
{
uint8_t v_tag_388_; 
lean_dec(v_snd_359_);
lean_del_object(v___x_356_);
v_tag_388_ = 1;
struct lean_results_1 _res = {v___y_368_, v_tag_388_};
return _res;
}
}
}
}
else
{
lean_object* v___x_390_; uint8_t v_tag_391_; 
lean_dec(v___y_352_);
v___x_390_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___closed__0));
v_tag_391_ = 0;
struct lean_results_1 _res = {v___x_390_, v_tag_391_};
return _res;
}
}
else
{
uint8_t v_tag_392_; 
v_tag_392_ = 1;
struct lean_results_1 _res = {v___y_352_, v_tag_392_};
return _res;
}
}
else
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v_tag_396_; 
lean_dec_ref(v_pattern_338_);
v___x_393_ = lean_box(0);
v___x_394_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_394_, 0, v_e_340_);
lean_ctor_set(v___x_394_, 1, v___x_393_);
lean_ctor_set_uint8(v___x_394_, sizeof(void*)*2, v___x_351_);
v___x_395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_395_, 0, v___x_394_);
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___boxed(lean_object* v_pattern_397_, lean_object* v_state_398_, lean_object* v_e_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre(v_pattern_397_, v_state_398_, v_e_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
lean_dec(v_state_398_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0(lean_object* v_as_409_, size_t v_sz_410_, size_t v_i_411_, lean_object* v_b_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___redArg(v_as_409_, v_sz_410_, v_i_411_, v_b_412_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0___boxed(lean_object* v_as_423_, lean_object* v_sz_424_, lean_object* v_i_425_, lean_object* v_b_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
size_t v_sz_boxed_435_; size_t v_i_boxed_436_; lean_object* v_res_437_; 
v_sz_boxed_435_ = lean_unbox_usize(v_sz_424_);
lean_dec(v_sz_424_);
v_i_boxed_436_ = lean_unbox_usize(v_i_425_);
lean_dec(v_i_425_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre_spec__0(v_as_423_, v_sz_boxed_435_, v_i_boxed_436_, v_b_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v_res_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_437_, 0, _res.v0);
}
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v_as_423_);
return v_res_437_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_438_ = lean_box(0);
v___x_439_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v___x_438_);
return v___x_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg(){
_start:
{
lean_object* v___x_442_; uint8_t v_tag_443_; 
v___x_442_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___closed__0);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___x_442_, v_tag_443_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg___boxed(lean_object* v___y_444_){
_start:
{
lean_object* v_res_445_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
v_res_445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_445_, 0, _res.v0);
}
return v_res_445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1(lean_object* v_00_u03b1_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___boxed(lean_object* v_00_u03b1_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
lean_object* v_res_468_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1(v_00_u03b1_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_);
v_res_468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_468_, 0, _res.v0);
}
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
return v_res_468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___redArg(lean_object* v_a_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v_a_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___redArg___boxed(lean_object* v_a_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
lean_object* v_res_487_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___redArg(v_a_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_);
v_res_487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_487_, 0, _res.v0);
}
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
return v_res_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2(lean_object* v_00_u03b1_488_, lean_object* v_a_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
return l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v_a_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2___boxed(lean_object* v_00_u03b1_499_, lean_object* v_a_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v_res_508_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorry___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__2(v_00_u03b1_499_, v_a_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v_res_508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_508_, 0, _res.v0);
}
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
return v_res_508_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(lean_object* v_x1_509_, lean_object* v_x2_510_){
_start:
{
lean_object* v_fst_511_; lean_object* v_fst_512_; uint8_t v___x_513_; 
v_fst_511_ = lean_ctor_get(v_x1_509_, 0);
v_fst_512_ = lean_ctor_get(v_x2_510_, 0);
v___x_513_ = lean_nat_dec_lt(v_fst_511_, v_fst_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__0___boxed(lean_object* v_x1_514_, lean_object* v_x2_515_){
_start:
{
uint8_t v_res_516_; lean_object* v_r_517_; 
v_res_516_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(v_x1_514_, v_x2_515_);
lean_dec_ref(v_x2_515_);
lean_dec_ref(v_x1_514_);
v_r_517_ = lean_box(v_res_516_);
return v_r_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__1(lean_object* v_e_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_){
_start:
{
lean_object* v___x_527_; uint8_t v_tag_528_; 
v___x_527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_527_, 0, v_e_518_);
v_tag_528_ = 0;
struct lean_results_1 _res = {v___x_527_, v_tag_528_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__1___boxed(lean_object* v_e_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__1(v_e_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
return v_res_538_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(lean_object* v_x1_539_, lean_object* v_x2_540_){
_start:
{
lean_object* v_fst_541_; lean_object* v_fst_542_; uint8_t v___x_543_; 
v_fst_541_ = lean_ctor_get(v_x1_539_, 0);
v_fst_542_ = lean_ctor_get(v_x2_540_, 0);
v___x_543_ = lean_nat_dec_lt(v_fst_541_, v_fst_542_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__2___boxed(lean_object* v_x1_544_, lean_object* v_x2_545_){
_start:
{
uint8_t v_res_546_; lean_object* v_r_547_; 
v_res_546_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(v_x1_544_, v_x2_545_);
lean_dec_ref(v_x2_545_);
lean_dec_ref(v_x1_544_);
v_r_547_ = lean_box(v_res_546_);
return v_r_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__3(lean_object* v___x_548_, uint8_t v___x_549_, lean_object* v_e_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v_tag_561_; 
v___x_559_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_559_, 0, v_e_550_);
lean_ctor_set(v___x_559_, 1, v___x_548_);
lean_ctor_set_uint8(v___x_559_, sizeof(void*)*2, v___x_549_);
v___x_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
v_tag_561_ = 0;
struct lean_results_1 _res = {v___x_560_, v_tag_561_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__3___boxed(lean_object* v___x_562_, lean_object* v___x_563_, lean_object* v_e_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_){
_start:
{
uint8_t v___x_13323__boxed_573_; lean_object* v_res_574_; 
v___x_13323__boxed_573_ = lean_unbox(v___x_563_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__3(v___x_562_, v___x_13323__boxed_573_, v_e_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v___y_571_);
lean_dec_ref(v___y_570_);
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec(v___y_565_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__4(lean_object* v___x_575_, lean_object* v_x_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_){
_start:
{
lean_object* v___x_585_; uint8_t v_tag_586_; 
v___x_585_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_585_, 0, v___x_575_);
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__4___boxed(lean_object* v___x_587_, lean_object* v_x_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v_res_597_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__4(v___x_587_, v_x_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v_res_597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_597_, 0, _res.v0);
}
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
lean_dec(v___y_591_);
lean_dec_ref(v___y_590_);
lean_dec(v___y_589_);
lean_dec_ref(v_x_588_);
return v_res_597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__5(lean_object* v___x_598_, lean_object* v_x_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
uint8_t v_tag_608_; 
v_tag_608_ = 0;
struct lean_results_1 _res = {v___x_598_, v_tag_608_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__5___boxed(lean_object* v___x_609_, lean_object* v_x_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__5(v___x_609_, v_x_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v_x_610_);
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__6(lean_object* v___x_620_, lean_object* v___x_621_, uint8_t v___x_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v___y_630_; uint8_t v___y_631_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTerm(v___x_620_, v___x_621_, v___x_622_, v___x_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
return l_Lean_Meta_abstractMVars(v___y_630_, v___x_622_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
}
else
{
uint8_t v_tag_634_; 
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_634_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__6___boxed(lean_object* v___x_635_, lean_object* v___x_636_, lean_object* v___x_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
uint8_t v___x_13433__boxed_645_; lean_object* v_res_646_; 
v___x_13433__boxed_645_ = lean_unbox(v___x_637_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__6(v___x_635_, v___x_636_, v___x_13433__boxed_645_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__7(lean_object* v___x_647_, lean_object* v___f_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v_toCold_656_; lean_object* v_currRecDepth_657_; lean_object* v_ref_658_; uint16_t v_optionFlags_659_; uint8_t v_suppressElabErrors_660_; uint8_t v_checkDeprecated_661_; uint8_t v_isRecordingDeps_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_672_; 
v_toCold_656_ = lean_ctor_get(v___y_653_, 0);
v_currRecDepth_657_ = lean_ctor_get(v___y_653_, 1);
v_ref_658_ = lean_ctor_get(v___y_653_, 2);
v_optionFlags_659_ = lean_ctor_get_uint16(v___y_653_, sizeof(void*)*3);
v_suppressElabErrors_660_ = lean_ctor_get_uint8(v___y_653_, sizeof(void*)*3 + 2);
v_checkDeprecated_661_ = lean_ctor_get_uint8(v___y_653_, sizeof(void*)*3 + 3);
v_isRecordingDeps_662_ = lean_ctor_get_uint8(v___y_653_, sizeof(void*)*3 + 4);
v_isSharedCheck_672_ = !lean_is_exclusive(v___y_653_);
if (v_isSharedCheck_672_ == 0)
{
v___x_664_ = v___y_653_;
v_isShared_665_ = v_isSharedCheck_672_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_ref_658_);
lean_inc(v_currRecDepth_657_);
lean_inc(v_toCold_656_);
lean_dec(v___y_653_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_672_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v_ref_666_; lean_object* v___x_668_; 
v_ref_666_ = l_Lean_replaceRef(v___x_647_, v_ref_658_);
lean_dec(v_ref_658_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 2, v_ref_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_toCold_656_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_currRecDepth_657_);
lean_ctor_set(v_reuseFailAlloc_671_, 2, v_ref_666_);
lean_ctor_set_uint16(v_reuseFailAlloc_671_, sizeof(void*)*3, v_optionFlags_659_);
lean_ctor_set_uint8(v_reuseFailAlloc_671_, sizeof(void*)*3 + 2, v_suppressElabErrors_660_);
lean_ctor_set_uint8(v_reuseFailAlloc_671_, sizeof(void*)*3 + 3, v_checkDeprecated_661_);
lean_ctor_set_uint8(v_reuseFailAlloc_671_, sizeof(void*)*3 + 4, v_isRecordingDeps_662_);
v___x_668_ = v_reuseFailAlloc_671_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___y_669_; uint8_t v___y_670_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutErrToSorryImp___redArg(v___f_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___x_668_, v___y_654_);
v___y_669_ = _res.v0;
v___y_670_ = _res.v1;
}
lean_dec_ref(v___x_668_);
struct lean_results_1 _res = {v___y_669_, v___y_670_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__7___boxed(lean_object* v___x_673_, lean_object* v___f_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
lean_object* v_res_682_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__7(v___x_673_, v___f_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v_res_682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_682_, 0, _res.v0);
}
lean_dec(v___y_680_);
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___x_673_);
return v_res_682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__5(size_t v_sz_683_, size_t v_i_684_, lean_object* v_bs_685_){
_start:
{
uint8_t v___x_686_; 
v___x_686_ = lean_usize_dec_lt(v_i_684_, v_sz_683_);
if (v___x_686_ == 0)
{
return v_bs_685_;
}
else
{
lean_object* v_v_687_; lean_object* v_snd_688_; lean_object* v___x_689_; lean_object* v_bs_x27_690_; size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; 
v_v_687_ = lean_array_uget_borrowed(v_bs_685_, v_i_684_);
v_snd_688_ = lean_ctor_get(v_v_687_, 1);
lean_inc(v_snd_688_);
v___x_689_ = lean_unsigned_to_nat(0u);
v_bs_x27_690_ = lean_array_uset(v_bs_685_, v_i_684_, v___x_689_);
v___x_691_ = ((size_t)1ULL);
v___x_692_ = lean_usize_add(v_i_684_, v___x_691_);
v___x_693_ = lean_array_uset(v_bs_x27_690_, v_i_684_, v_snd_688_);
v_i_684_ = v___x_692_;
v_bs_685_ = v___x_693_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__5___boxed(lean_object* v_sz_695_, lean_object* v_i_696_, lean_object* v_bs_697_){
_start:
{
size_t v_sz_boxed_698_; size_t v_i_boxed_699_; lean_object* v_res_700_; 
v_sz_boxed_698_ = lean_unbox_usize(v_sz_695_);
lean_dec(v_sz_695_);
v_i_boxed_699_ = lean_unbox_usize(v_i_696_);
lean_dec(v_i_696_);
v_res_700_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__5(v_sz_boxed_698_, v_i_boxed_699_, v_bs_697_);
return v_res_700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4_spec__5(lean_object* v_msgData_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
lean_object* v___x_707_; lean_object* v_env_708_; uint8_t v___x_709_; lean_object* v_env_710_; lean_object* v___x_711_; lean_object* v_toCold_712_; lean_object* v_mctx_713_; lean_object* v_lctx_714_; lean_object* v_options_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v_tag_718_; 
v___x_707_ = lean_st_ref_get(v___y_705_);
v_env_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc_ref(v_env_708_);
lean_dec(v___x_707_);
v___x_709_ = 0;
v_env_710_ = l_Lean_Environment_setRecordingDeps(v_env_708_, v___x_709_);
v___x_711_ = lean_st_ref_get(v___y_703_);
v_toCold_712_ = lean_ctor_get(v___y_704_, 0);
v_mctx_713_ = lean_ctor_get(v___x_711_, 0);
lean_inc_ref(v_mctx_713_);
lean_dec(v___x_711_);
v_lctx_714_ = lean_ctor_get(v___y_702_, 2);
v_options_715_ = lean_ctor_get(v_toCold_712_, 2);
lean_inc_ref(v_options_715_);
lean_inc_ref(v_lctx_714_);
v___x_716_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_716_, 0, v_env_710_);
lean_ctor_set(v___x_716_, 1, v_mctx_713_);
lean_ctor_set(v___x_716_, 2, v_lctx_714_);
lean_ctor_set(v___x_716_, 3, v_options_715_);
v___x_717_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v_msgData_701_);
v_tag_718_ = 0;
struct lean_results_1 _res = {v___x_717_, v_tag_718_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4_spec__5___boxed(lean_object* v_msgData_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v_res_725_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4_spec__5(v_msgData_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
v_res_725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_725_, 0, _res.v0);
}
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
return v_res_725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(lean_object* v_msg_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_){
_start:
{
lean_object* v_ref_732_; lean_object* v___y_733_; uint8_t v___y_734_; lean_object* v___x_735_; uint8_t v_tag_736_; 
v_ref_732_ = lean_ctor_get(v___y_729_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4_spec__5(v_msg_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
lean_inc(v_ref_732_);
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v_ref_732_);
lean_ctor_set(v___x_735_, 1, v___y_733_);
v_tag_736_ = 1;
struct lean_results_1 _res = {v___x_735_, v_tag_736_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg___boxed(lean_object* v_msg_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v_res_743_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v_msg_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v_res_743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_743_, 0, _res.v0);
}
lean_dec(v___y_741_);
lean_dec_ref(v___y_740_);
lean_dec(v___y_739_);
lean_dec_ref(v___y_738_);
return v_res_743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg(lean_object* v_ref_744_, lean_object* v_msg_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
lean_object* v_toCold_755_; lean_object* v_currRecDepth_756_; lean_object* v_ref_757_; uint16_t v_optionFlags_758_; uint8_t v_suppressElabErrors_759_; uint8_t v_checkDeprecated_760_; uint8_t v_isRecordingDeps_761_; lean_object* v_ref_762_; lean_object* v___x_763_; lean_object* v___y_764_; uint8_t v___y_765_; 
v_toCold_755_ = lean_ctor_get(v___y_752_, 0);
v_currRecDepth_756_ = lean_ctor_get(v___y_752_, 1);
v_ref_757_ = lean_ctor_get(v___y_752_, 2);
v_optionFlags_758_ = lean_ctor_get_uint16(v___y_752_, sizeof(void*)*3);
v_suppressElabErrors_759_ = lean_ctor_get_uint8(v___y_752_, sizeof(void*)*3 + 2);
v_checkDeprecated_760_ = lean_ctor_get_uint8(v___y_752_, sizeof(void*)*3 + 3);
v_isRecordingDeps_761_ = lean_ctor_get_uint8(v___y_752_, sizeof(void*)*3 + 4);
v_ref_762_ = l_Lean_replaceRef(v_ref_744_, v_ref_757_);
lean_inc(v_currRecDepth_756_);
lean_inc_ref(v_toCold_755_);
v___x_763_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_763_, 0, v_toCold_755_);
lean_ctor_set(v___x_763_, 1, v_currRecDepth_756_);
lean_ctor_set(v___x_763_, 2, v_ref_762_);
lean_ctor_set_uint16(v___x_763_, sizeof(void*)*3, v_optionFlags_758_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*3 + 2, v_suppressElabErrors_759_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*3 + 3, v_checkDeprecated_760_);
lean_ctor_set_uint8(v___x_763_, sizeof(void*)*3 + 4, v_isRecordingDeps_761_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v_msg_745_, v___y_750_, v___y_751_, v___x_763_, v___y_753_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
lean_dec_ref_known(v___x_763_, 3);
struct lean_results_1 _res = {v___y_764_, v___y_765_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg___boxed(lean_object* v_ref_766_, lean_object* v_msg_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg(v_ref_766_, v_msg_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec(v_ref_766_);
return v_res_777_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__0));
v___x_780_ = l_Lean_stringToMessageData(v___x_779_);
return v___x_780_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg(size_t v_sz_781_, size_t v_i_782_, lean_object* v_bs_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
uint8_t v___x_793_; 
v___x_793_ = lean_usize_dec_lt(v_i_782_, v_sz_781_);
if (v___x_793_ == 0)
{
uint8_t v_tag_794_; 
v_tag_794_ = 0;
struct lean_results_1 _res = {v_bs_783_, v_tag_794_};
return _res;
}
else
{
lean_object* v_v_795_; lean_object* v___x_796_; lean_object* v_bs_x27_797_; lean_object* v_a_799_; lean_object* v___x_805_; uint8_t v_isZero_806_; 
v_v_795_ = lean_array_uget(v_bs_783_, v_i_782_);
v___x_796_ = lean_unsigned_to_nat(0u);
v_bs_x27_797_ = lean_array_uset(v_bs_783_, v_i_782_, v___x_796_);
v___x_805_ = l_Lean_TSyntax_getNat(v_v_795_);
v_isZero_806_ = lean_nat_dec_eq(v___x_805_, v___x_796_);
if (v_isZero_806_ == 1)
{
lean_object* v___x_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
lean_dec(v___x_805_);
v___x_807_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___closed__1);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg(v_v_795_, v___x_807_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
lean_dec(v_v_795_);
if (v___y_809_ == 0)
{
v_a_799_ = v___y_808_;
goto v___jp_798_;
}
else
{
uint8_t v_tag_810_; 
lean_dec_ref(v_bs_x27_797_);
v_tag_810_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_810_};
return _res;
}
}
else
{
lean_object* v___x_811_; lean_object* v_one_812_; lean_object* v_n_813_; lean_object* v___x_814_; 
lean_dec(v_v_795_);
v___x_811_ = lean_usize_to_nat(v_i_782_);
v_one_812_ = lean_unsigned_to_nat(1u);
v_n_813_ = lean_nat_sub(v___x_805_, v_one_812_);
lean_dec(v___x_805_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v_n_813_);
lean_ctor_set(v___x_814_, 1, v___x_811_);
v_a_799_ = v___x_814_;
goto v___jp_798_;
}
v___jp_798_:
{
size_t v___x_800_; size_t v___x_801_; lean_object* v___x_802_; 
v___x_800_ = ((size_t)1ULL);
v___x_801_ = lean_usize_add(v_i_782_, v___x_800_);
v___x_802_ = lean_array_uset(v_bs_x27_797_, v_i_782_, v_a_799_);
v_i_782_ = v___x_801_;
v_bs_783_ = v___x_802_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg___boxed(lean_object* v_sz_815_, lean_object* v_i_816_, lean_object* v_bs_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
size_t v_sz_boxed_827_; size_t v_i_boxed_828_; lean_object* v_res_829_; 
v_sz_boxed_827_ = lean_unbox_usize(v_sz_815_);
lean_dec(v_sz_815_);
v_i_boxed_828_ = lean_unbox_usize(v_i_816_);
lean_dec(v_i_816_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg(v_sz_boxed_827_, v_i_boxed_828_, v_bs_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg(lean_object* v_as_830_, size_t v_lo_831_, size_t v_hi_832_, size_t v_i_833_, size_t v_k_834_){
_start:
{
uint8_t v___x_835_; 
v___x_835_ = lean_usize_dec_lt(v_k_834_, v_hi_832_);
if (v___x_835_ == 0)
{
uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_eq(v_lo_831_, v_hi_832_);
if (v___x_836_ == 0)
{
lean_object* v_as_837_; uint8_t v___x_838_; 
v_as_837_ = lean_array_uswap(v_as_830_, v_i_833_, v_hi_832_);
v___x_838_ = lean_usize_dec_le(v_hi_832_, v_i_833_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; size_t v___x_840_; size_t v___x_841_; 
v___x_839_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg(v_as_837_, v_lo_831_, v_i_833_, v_lo_831_, v_lo_831_);
v___x_840_ = ((size_t)1ULL);
v___x_841_ = lean_usize_add(v_i_833_, v___x_840_);
v_as_830_ = v___x_839_;
v_lo_831_ = v___x_841_;
v_i_833_ = v___x_841_;
v_k_834_ = v___x_841_;
goto _start;
}
else
{
return v_as_837_;
}
}
else
{
return v_as_830_;
}
}
else
{
lean_object* v___y_844_; uint8_t v___x_856_; 
v___x_856_ = lean_usize_dec_eq(v_k_834_, v_lo_831_);
if (v___x_856_ == 0)
{
v___y_844_ = v_as_830_;
goto v___jp_843_;
}
else
{
size_t v___x_857_; size_t v___x_858_; size_t v___x_859_; size_t v_mid_860_; lean_object* v___y_862_; lean_object* v___y_868_; lean_object* v___x_873_; lean_object* v___x_874_; uint8_t v___x_875_; 
v___x_857_ = lean_usize_sub(v_hi_832_, v_lo_831_);
v___x_858_ = ((size_t)1ULL);
v___x_859_ = lean_usize_shift_right(v___x_857_, v___x_858_);
v_mid_860_ = lean_usize_add(v_lo_831_, v___x_859_);
v___x_873_ = lean_array_uget_borrowed(v_as_830_, v_mid_860_);
v___x_874_ = lean_array_uget_borrowed(v_as_830_, v_lo_831_);
v___x_875_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(v___x_873_, v___x_874_);
if (v___x_875_ == 0)
{
v___y_868_ = v_as_830_;
goto v___jp_867_;
}
else
{
lean_object* v___x_876_; 
v___x_876_ = lean_array_uswap(v_as_830_, v_lo_831_, v_mid_860_);
v___y_868_ = v___x_876_;
goto v___jp_867_;
}
v___jp_861_:
{
lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_863_ = lean_array_uget_borrowed(v___y_862_, v_mid_860_);
v___x_864_ = lean_array_uget_borrowed(v___y_862_, v_hi_832_);
v___x_865_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(v___x_863_, v___x_864_);
if (v___x_865_ == 0)
{
v___y_844_ = v___y_862_;
goto v___jp_843_;
}
else
{
lean_object* v___x_866_; 
v___x_866_ = lean_array_uswap(v___y_862_, v_mid_860_, v_hi_832_);
v___y_844_ = v___x_866_;
goto v___jp_843_;
}
}
v___jp_867_:
{
lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v___x_869_ = lean_array_uget_borrowed(v___y_868_, v_hi_832_);
v___x_870_ = lean_array_uget_borrowed(v___y_868_, v_lo_831_);
v___x_871_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(v___x_869_, v___x_870_);
if (v___x_871_ == 0)
{
v___y_862_ = v___y_868_;
goto v___jp_861_;
}
else
{
lean_object* v___x_872_; 
v___x_872_ = lean_array_uswap(v___y_868_, v_lo_831_, v_hi_832_);
v___y_862_ = v___x_872_;
goto v___jp_861_;
}
}
}
v___jp_843_:
{
lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_845_ = lean_array_uget_borrowed(v___y_844_, v_k_834_);
v___x_846_ = lean_array_uget_borrowed(v___y_844_, v_hi_832_);
v___x_847_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__0(v___x_845_, v___x_846_);
if (v___x_847_ == 0)
{
size_t v___x_848_; size_t v___x_849_; 
v___x_848_ = ((size_t)1ULL);
v___x_849_ = lean_usize_add(v_k_834_, v___x_848_);
v_as_830_ = v___y_844_;
v_k_834_ = v___x_849_;
goto _start;
}
else
{
lean_object* v___x_851_; size_t v___x_852_; size_t v___x_853_; size_t v___x_854_; 
v___x_851_ = lean_array_uswap(v___y_844_, v_i_833_, v_k_834_);
v___x_852_ = ((size_t)1ULL);
v___x_853_ = lean_usize_add(v_i_833_, v___x_852_);
v___x_854_ = lean_usize_add(v_k_834_, v___x_852_);
v_as_830_ = v___x_851_;
v_i_833_ = v___x_853_;
v_k_834_ = v___x_854_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg___boxed(lean_object* v_as_877_, lean_object* v_lo_878_, lean_object* v_hi_879_, lean_object* v_i_880_, lean_object* v_k_881_){
_start:
{
size_t v_lo_boxed_882_; size_t v_hi_boxed_883_; size_t v_i_boxed_884_; size_t v_k_boxed_885_; lean_object* v_res_886_; 
v_lo_boxed_882_ = lean_unbox_usize(v_lo_878_);
lean_dec(v_lo_878_);
v_hi_boxed_883_ = lean_unbox_usize(v_hi_879_);
lean_dec(v_hi_879_);
v_i_boxed_884_ = lean_unbox_usize(v_i_880_);
lean_dec(v_i_880_);
v_k_boxed_885_ = lean_unbox_usize(v_k_881_);
lean_dec(v_k_881_);
v_res_886_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg(v_as_877_, v_lo_boxed_882_, v_hi_boxed_883_, v_i_boxed_884_, v_k_boxed_885_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg(lean_object* v_as_887_, size_t v_lo_888_, size_t v_hi_889_, size_t v_i_890_, size_t v_k_891_){
_start:
{
uint8_t v___x_892_; 
v___x_892_ = lean_usize_dec_lt(v_k_891_, v_hi_889_);
if (v___x_892_ == 0)
{
uint8_t v___x_893_; 
v___x_893_ = lean_usize_dec_eq(v_lo_888_, v_hi_889_);
if (v___x_893_ == 0)
{
lean_object* v_as_894_; uint8_t v___x_895_; 
v_as_894_ = lean_array_uswap(v_as_887_, v_i_890_, v_hi_889_);
v___x_895_ = lean_usize_dec_le(v_hi_889_, v_i_890_);
if (v___x_895_ == 0)
{
lean_object* v___x_896_; size_t v___x_897_; size_t v___x_898_; 
v___x_896_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg(v_as_894_, v_lo_888_, v_i_890_, v_lo_888_, v_lo_888_);
v___x_897_ = ((size_t)1ULL);
v___x_898_ = lean_usize_add(v_i_890_, v___x_897_);
v_as_887_ = v___x_896_;
v_lo_888_ = v___x_898_;
v_i_890_ = v___x_898_;
v_k_891_ = v___x_898_;
goto _start;
}
else
{
return v_as_894_;
}
}
else
{
return v_as_887_;
}
}
else
{
lean_object* v___y_901_; uint8_t v___x_913_; 
v___x_913_ = lean_usize_dec_eq(v_k_891_, v_lo_888_);
if (v___x_913_ == 0)
{
v___y_901_ = v_as_887_;
goto v___jp_900_;
}
else
{
size_t v___x_914_; size_t v___x_915_; size_t v___x_916_; size_t v_mid_917_; lean_object* v___y_919_; lean_object* v___y_925_; lean_object* v___x_930_; lean_object* v___x_931_; uint8_t v___x_932_; 
v___x_914_ = lean_usize_sub(v_hi_889_, v_lo_888_);
v___x_915_ = ((size_t)1ULL);
v___x_916_ = lean_usize_shift_right(v___x_914_, v___x_915_);
v_mid_917_ = lean_usize_add(v_lo_888_, v___x_916_);
v___x_930_ = lean_array_uget_borrowed(v_as_887_, v_mid_917_);
v___x_931_ = lean_array_uget_borrowed(v_as_887_, v_lo_888_);
v___x_932_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(v___x_930_, v___x_931_);
if (v___x_932_ == 0)
{
v___y_925_ = v_as_887_;
goto v___jp_924_;
}
else
{
lean_object* v___x_933_; 
v___x_933_ = lean_array_uswap(v_as_887_, v_lo_888_, v_mid_917_);
v___y_925_ = v___x_933_;
goto v___jp_924_;
}
v___jp_918_:
{
lean_object* v___x_920_; lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_920_ = lean_array_uget_borrowed(v___y_919_, v_mid_917_);
v___x_921_ = lean_array_uget_borrowed(v___y_919_, v_hi_889_);
v___x_922_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(v___x_920_, v___x_921_);
if (v___x_922_ == 0)
{
v___y_901_ = v___y_919_;
goto v___jp_900_;
}
else
{
lean_object* v___x_923_; 
v___x_923_ = lean_array_uswap(v___y_919_, v_mid_917_, v_hi_889_);
v___y_901_ = v___x_923_;
goto v___jp_900_;
}
}
v___jp_924_:
{
lean_object* v___x_926_; lean_object* v___x_927_; uint8_t v___x_928_; 
v___x_926_ = lean_array_uget_borrowed(v___y_925_, v_hi_889_);
v___x_927_ = lean_array_uget_borrowed(v___y_925_, v_lo_888_);
v___x_928_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(v___x_926_, v___x_927_);
if (v___x_928_ == 0)
{
v___y_919_ = v___y_925_;
goto v___jp_918_;
}
else
{
lean_object* v___x_929_; 
v___x_929_ = lean_array_uswap(v___y_925_, v_lo_888_, v_hi_889_);
v___y_919_ = v___x_929_;
goto v___jp_918_;
}
}
}
v___jp_900_:
{
lean_object* v___x_902_; lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_902_ = lean_array_uget_borrowed(v___y_901_, v_k_891_);
v___x_903_ = lean_array_uget_borrowed(v___y_901_, v_hi_889_);
v___x_904_ = l_Lean_Elab_Tactic_Conv_evalPattern___lam__2(v___x_902_, v___x_903_);
if (v___x_904_ == 0)
{
size_t v___x_905_; size_t v___x_906_; 
v___x_905_ = ((size_t)1ULL);
v___x_906_ = lean_usize_add(v_k_891_, v___x_905_);
v_as_887_ = v___y_901_;
v_k_891_ = v___x_906_;
goto _start;
}
else
{
lean_object* v___x_908_; size_t v___x_909_; size_t v___x_910_; size_t v___x_911_; 
v___x_908_ = lean_array_uswap(v___y_901_, v_i_890_, v_k_891_);
v___x_909_ = ((size_t)1ULL);
v___x_910_ = lean_usize_add(v_i_890_, v___x_909_);
v___x_911_ = lean_usize_add(v_k_891_, v___x_909_);
v_as_887_ = v___x_908_;
v_i_890_ = v___x_910_;
v_k_891_ = v___x_911_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg___boxed(lean_object* v_as_934_, lean_object* v_lo_935_, lean_object* v_hi_936_, lean_object* v_i_937_, lean_object* v_k_938_){
_start:
{
size_t v_lo_boxed_939_; size_t v_hi_boxed_940_; size_t v_i_boxed_941_; size_t v_k_boxed_942_; lean_object* v_res_943_; 
v_lo_boxed_939_ = lean_unbox_usize(v_lo_935_);
lean_dec(v_lo_935_);
v_hi_boxed_940_ = lean_unbox_usize(v_hi_936_);
lean_dec(v_hi_936_);
v_i_boxed_941_ = lean_unbox_usize(v_i_937_);
lean_dec(v_i_937_);
v_k_boxed_942_ = lean_unbox_usize(v_k_938_);
lean_dec(v_k_938_);
v_res_943_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg(v_as_934_, v_lo_boxed_939_, v_hi_boxed_940_, v_i_boxed_941_, v_k_boxed_942_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12_spec__14___redArg(lean_object* v_x_944_, lean_object* v_x_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
lean_object* v_ks_948_; lean_object* v_vs_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_973_; 
v_ks_948_ = lean_ctor_get(v_x_944_, 0);
v_vs_949_ = lean_ctor_get(v_x_944_, 1);
v_isSharedCheck_973_ = !lean_is_exclusive(v_x_944_);
if (v_isSharedCheck_973_ == 0)
{
v___x_951_ = v_x_944_;
v_isShared_952_ = v_isSharedCheck_973_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_vs_949_);
lean_inc(v_ks_948_);
lean_dec(v_x_944_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_973_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_953_; uint8_t v___x_954_; 
v___x_953_ = lean_array_get_size(v_ks_948_);
v___x_954_ = lean_nat_dec_lt(v_x_945_, v___x_953_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_958_; 
lean_dec(v_x_945_);
v___x_955_ = lean_array_push(v_ks_948_, v_x_946_);
v___x_956_ = lean_array_push(v_vs_949_, v_x_947_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 1, v___x_956_);
lean_ctor_set(v___x_951_, 0, v___x_955_);
v___x_958_ = v___x_951_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_955_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v___x_956_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
else
{
lean_object* v_k_x27_960_; uint8_t v___x_961_; 
v_k_x27_960_ = lean_array_fget_borrowed(v_ks_948_, v_x_945_);
v___x_961_ = l_Lean_instBEqMVarId_beq(v_x_946_, v_k_x27_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_963_; 
if (v_isShared_952_ == 0)
{
v___x_963_ = v___x_951_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_ks_948_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_vs_949_);
v___x_963_ = v_reuseFailAlloc_967_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = lean_unsigned_to_nat(1u);
v___x_965_ = lean_nat_add(v_x_945_, v___x_964_);
lean_dec(v_x_945_);
v_x_944_ = v___x_963_;
v_x_945_ = v___x_965_;
goto _start;
}
}
else
{
lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_971_; 
v___x_968_ = lean_array_fset(v_ks_948_, v_x_945_, v_x_946_);
v___x_969_ = lean_array_fset(v_vs_949_, v_x_945_, v_x_947_);
lean_dec(v_x_945_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 1, v___x_969_);
lean_ctor_set(v___x_951_, 0, v___x_968_);
v___x_971_ = v___x_951_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v___x_968_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v___x_969_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12___redArg(lean_object* v_n_974_, lean_object* v_k_975_, lean_object* v_v_976_){
_start:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = lean_unsigned_to_nat(0u);
v___x_978_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12_spec__14___redArg(v_n_974_, v___x_977_, v_k_975_, v_v_976_);
return v___x_978_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_979_; 
v___x_979_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(lean_object* v_x_980_, size_t v_x_981_, size_t v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
if (lean_ptr_tag(v_x_980_) == 0)
{
lean_object* v_es_985_; size_t v___x_986_; size_t v___x_987_; lean_object* v_j_988_; lean_object* v___x_989_; uint8_t v___x_990_; 
v_es_985_ = lean_ctor_get(v_x_980_, 0);
v___x_986_ = ((size_t)31ULL);
v___x_987_ = lean_usize_land(v_x_981_, v___x_986_);
v_j_988_ = lean_usize_to_nat(v___x_987_);
v___x_989_ = lean_array_get_size(v_es_985_);
v___x_990_ = lean_nat_dec_lt(v_j_988_, v___x_989_);
if (v___x_990_ == 0)
{
lean_dec(v_j_988_);
lean_dec(v_x_984_);
lean_dec(v_x_983_);
return v_x_980_;
}
else
{
lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1030_; 
lean_inc_ref(v_es_985_);
v_isSharedCheck_1030_ = !lean_is_exclusive(v_x_980_);
if (v_isSharedCheck_1030_ == 0)
{
lean_object* v_unused_1031_; 
v_unused_1031_ = lean_ctor_get(v_x_980_, 0);
lean_dec(v_unused_1031_);
v___x_992_ = v_x_980_;
v_isShared_993_ = v_isSharedCheck_1030_;
goto v_resetjp_991_;
}
else
{
lean_dec(v_x_980_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1030_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v_xs_994_; lean_object* v_v_995_; lean_object* v___x_996_; lean_object* v_xs_x27_997_; lean_object* v___y_999_; 
v_xs_994_ = lean_ensure_exclusive_array(v_es_985_);
v_v_995_ = lean_array_fget_borrowed(v_xs_994_, v_j_988_);
v___x_996_ = lean_box(0);
v_xs_x27_997_ = lean_array_fset_exclusive_no_dec(v_xs_994_, v_j_988_, v___x_996_);
switch(lean_obj_tag(v_v_995_))
{
case 0:
{
lean_object* v_key_1004_; lean_object* v_val_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1015_; 
v_key_1004_ = lean_ctor_get(v_v_995_, 0);
v_val_1005_ = lean_ctor_get(v_v_995_, 1);
v_isSharedCheck_1015_ = !lean_is_exclusive(v_v_995_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_1007_ = v_v_995_;
v_isShared_1008_ = v_isSharedCheck_1015_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_val_1005_);
lean_inc(v_key_1004_);
lean_dec(v_v_995_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1015_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
uint8_t v___x_1009_; 
v___x_1009_ = l_Lean_instBEqMVarId_beq(v_x_983_, v_key_1004_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_del_object(v___x_1007_);
v___x_1010_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1004_, v_val_1005_, v_x_983_, v_x_984_);
v___x_1011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
v___y_999_ = v___x_1011_;
goto v___jp_998_;
}
else
{
lean_object* v___x_1013_; 
lean_dec(v_val_1005_);
lean_dec(v_key_1004_);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 1, v_x_984_);
lean_ctor_set(v___x_1007_, 0, v_x_983_);
v___x_1013_ = v___x_1007_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v_x_983_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v_x_984_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
v___y_999_ = v___x_1013_;
goto v___jp_998_;
}
}
}
}
case 1:
{
lean_object* v_node_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1028_; 
v_node_1016_ = lean_ctor_get(v_v_995_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v_v_995_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1018_ = v_v_995_;
v_isShared_1019_ = v_isSharedCheck_1028_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_node_1016_);
lean_dec(v_v_995_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1028_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
size_t v___x_1020_; size_t v___x_1021_; size_t v___x_1022_; size_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1026_; 
v___x_1020_ = ((size_t)5ULL);
v___x_1021_ = lean_usize_shift_right(v_x_981_, v___x_1020_);
v___x_1022_ = ((size_t)1ULL);
v___x_1023_ = lean_usize_add(v_x_982_, v___x_1022_);
v___x_1024_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(v_node_1016_, v___x_1021_, v___x_1023_, v_x_983_, v_x_984_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 0, v___x_1024_);
v___x_1026_ = v___x_1018_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1024_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
v___y_999_ = v___x_1026_;
goto v___jp_998_;
}
}
}
case 2:
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v_x_983_);
lean_ctor_set(v___x_1029_, 1, v_x_984_);
v___y_999_ = v___x_1029_;
goto v___jp_998_;
}
default: LEAN_UNREACHABLE();
}
v___jp_998_:
{
lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_1000_ = lean_array_fset(v_xs_x27_997_, v_j_988_, v___y_999_);
lean_dec(v_j_988_);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 0, v___x_1000_);
v___x_1002_ = v___x_992_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_1000_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
else
{
lean_object* v_ks_1032_; lean_object* v_vs_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1051_; 
v_ks_1032_ = lean_ctor_get(v_x_980_, 0);
v_vs_1033_ = lean_ctor_get(v_x_980_, 1);
v_isSharedCheck_1051_ = !lean_is_exclusive(v_x_980_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1035_ = v_x_980_;
v_isShared_1036_ = v_isSharedCheck_1051_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_vs_1033_);
lean_inc(v_ks_1032_);
lean_dec(v_x_980_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1051_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1038_; 
if (v_isShared_1036_ == 0)
{
v___x_1038_ = v___x_1035_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_ks_1032_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_vs_1033_);
v___x_1038_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
lean_object* v_newNode_1039_; size_t v___x_1040_; uint8_t v___x_1041_; 
v_newNode_1039_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12___redArg(v___x_1038_, v_x_983_, v_x_984_);
v___x_1040_ = ((size_t)7ULL);
v___x_1041_ = lean_usize_dec_le(v___x_1040_, v_x_982_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v___x_1042_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1039_);
v___x_1043_ = lean_unsigned_to_nat(4u);
v___x_1044_ = lean_nat_dec_lt(v___x_1042_, v___x_1043_);
lean_dec(v___x_1042_);
if (v___x_1044_ == 0)
{
lean_object* v_ks_1045_; lean_object* v_vs_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v_ks_1045_ = lean_ctor_get(v_newNode_1039_, 0);
lean_inc_ref(v_ks_1045_);
v_vs_1046_ = lean_ctor_get(v_newNode_1039_, 1);
lean_inc_ref(v_vs_1046_);
lean_dec_ref(v_newNode_1039_);
v___x_1047_ = lean_unsigned_to_nat(0u);
v___x_1048_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___closed__0);
v___x_1049_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg(v_x_982_, v_ks_1045_, v_vs_1046_, v___x_1047_, v___x_1048_);
lean_dec_ref(v_vs_1046_);
lean_dec_ref(v_ks_1045_);
return v___x_1049_;
}
else
{
return v_newNode_1039_;
}
}
else
{
return v_newNode_1039_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg(size_t v_depth_1052_, lean_object* v_keys_1053_, lean_object* v_vals_1054_, lean_object* v_i_1055_, lean_object* v_entries_1056_){
_start:
{
lean_object* v___x_1057_; uint8_t v___x_1058_; 
v___x_1057_ = lean_array_get_size(v_keys_1053_);
v___x_1058_ = lean_nat_dec_lt(v_i_1055_, v___x_1057_);
if (v___x_1058_ == 0)
{
lean_dec(v_i_1055_);
return v_entries_1056_;
}
else
{
lean_object* v_k_1059_; lean_object* v_v_1060_; uint64_t v___x_1061_; size_t v_h_1062_; size_t v___x_1063_; lean_object* v___x_1064_; size_t v___x_1065_; size_t v___x_1066_; size_t v___x_1067_; size_t v_h_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v_k_1059_ = lean_array_fget_borrowed(v_keys_1053_, v_i_1055_);
v_v_1060_ = lean_array_fget_borrowed(v_vals_1054_, v_i_1055_);
v___x_1061_ = l_Lean_instHashableMVarId_hash(v_k_1059_);
v_h_1062_ = lean_uint64_to_usize(v___x_1061_);
v___x_1063_ = ((size_t)5ULL);
v___x_1064_ = lean_unsigned_to_nat(1u);
v___x_1065_ = ((size_t)1ULL);
v___x_1066_ = lean_usize_sub(v_depth_1052_, v___x_1065_);
v___x_1067_ = lean_usize_mul(v___x_1063_, v___x_1066_);
v_h_1068_ = lean_usize_shift_right(v_h_1062_, v___x_1067_);
v___x_1069_ = lean_nat_add(v_i_1055_, v___x_1064_);
lean_dec(v_i_1055_);
lean_inc(v_v_1060_);
lean_inc(v_k_1059_);
v___x_1070_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(v_entries_1056_, v_h_1068_, v_depth_1052_, v_k_1059_, v_v_1060_);
v_i_1055_ = v___x_1069_;
v_entries_1056_ = v___x_1070_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg___boxed(lean_object* v_depth_1072_, lean_object* v_keys_1073_, lean_object* v_vals_1074_, lean_object* v_i_1075_, lean_object* v_entries_1076_){
_start:
{
size_t v_depth_boxed_1077_; lean_object* v_res_1078_; 
v_depth_boxed_1077_ = lean_unbox_usize(v_depth_1072_);
lean_dec(v_depth_1072_);
v_res_1078_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg(v_depth_boxed_1077_, v_keys_1073_, v_vals_1074_, v_i_1075_, v_entries_1076_);
lean_dec_ref(v_vals_1074_);
lean_dec_ref(v_keys_1073_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_x_1079_, lean_object* v_x_1080_, lean_object* v_x_1081_, lean_object* v_x_1082_, lean_object* v_x_1083_){
_start:
{
size_t v_x_13934__boxed_1084_; size_t v_x_13935__boxed_1085_; lean_object* v_res_1086_; 
v_x_13934__boxed_1084_ = lean_unbox_usize(v_x_1080_);
lean_dec(v_x_1080_);
v_x_13935__boxed_1085_ = lean_unbox_usize(v_x_1081_);
lean_dec(v_x_1081_);
v_res_1086_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(v_x_1079_, v_x_13934__boxed_1084_, v_x_13935__boxed_1085_, v_x_1082_, v_x_1083_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3___redArg(lean_object* v_x_1087_, lean_object* v_x_1088_, lean_object* v_x_1089_){
_start:
{
uint64_t v___x_1090_; size_t v___x_1091_; size_t v___x_1092_; lean_object* v___x_1093_; 
v___x_1090_ = l_Lean_instHashableMVarId_hash(v_x_1088_);
v___x_1091_ = lean_uint64_to_usize(v___x_1090_);
v___x_1092_ = ((size_t)1ULL);
v___x_1093_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(v_x_1087_, v___x_1091_, v___x_1092_, v_x_1088_, v_x_1089_);
return v___x_1093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg(lean_object* v_mvarId_1094_, lean_object* v_val_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v___x_1098_; lean_object* v_mctx_1099_; lean_object* v_cache_1100_; lean_object* v_zetaDeltaFVarIds_1101_; lean_object* v_postponed_1102_; lean_object* v_diag_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1132_; 
v___x_1098_ = lean_st_ref_take(v___y_1096_);
v_mctx_1099_ = lean_ctor_get(v___x_1098_, 0);
v_cache_1100_ = lean_ctor_get(v___x_1098_, 1);
v_zetaDeltaFVarIds_1101_ = lean_ctor_get(v___x_1098_, 2);
v_postponed_1102_ = lean_ctor_get(v___x_1098_, 3);
v_diag_1103_ = lean_ctor_get(v___x_1098_, 4);
v_isSharedCheck_1132_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1132_ == 0)
{
v___x_1105_ = v___x_1098_;
v_isShared_1106_ = v_isSharedCheck_1132_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_diag_1103_);
lean_inc(v_postponed_1102_);
lean_inc(v_zetaDeltaFVarIds_1101_);
lean_inc(v_cache_1100_);
lean_inc(v_mctx_1099_);
lean_dec(v___x_1098_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1132_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
lean_object* v_depth_1107_; lean_object* v_levelAssignDepth_1108_; lean_object* v_lmvarCounter_1109_; lean_object* v_mvarCounter_1110_; lean_object* v_lDecls_1111_; lean_object* v_decls_1112_; lean_object* v_userNames_1113_; lean_object* v_lAssignment_1114_; lean_object* v_eAssignment_1115_; lean_object* v_dAssignment_1116_; lean_object* v_instanceTypedMVars_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1131_; 
v_depth_1107_ = lean_ctor_get(v_mctx_1099_, 0);
v_levelAssignDepth_1108_ = lean_ctor_get(v_mctx_1099_, 1);
v_lmvarCounter_1109_ = lean_ctor_get(v_mctx_1099_, 2);
v_mvarCounter_1110_ = lean_ctor_get(v_mctx_1099_, 3);
v_lDecls_1111_ = lean_ctor_get(v_mctx_1099_, 4);
v_decls_1112_ = lean_ctor_get(v_mctx_1099_, 5);
v_userNames_1113_ = lean_ctor_get(v_mctx_1099_, 6);
v_lAssignment_1114_ = lean_ctor_get(v_mctx_1099_, 7);
v_eAssignment_1115_ = lean_ctor_get(v_mctx_1099_, 8);
v_dAssignment_1116_ = lean_ctor_get(v_mctx_1099_, 9);
v_instanceTypedMVars_1117_ = lean_ctor_get(v_mctx_1099_, 10);
v_isSharedCheck_1131_ = !lean_is_exclusive(v_mctx_1099_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1119_ = v_mctx_1099_;
v_isShared_1120_ = v_isSharedCheck_1131_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_instanceTypedMVars_1117_);
lean_inc(v_dAssignment_1116_);
lean_inc(v_eAssignment_1115_);
lean_inc(v_lAssignment_1114_);
lean_inc(v_userNames_1113_);
lean_inc(v_decls_1112_);
lean_inc(v_lDecls_1111_);
lean_inc(v_mvarCounter_1110_);
lean_inc(v_lmvarCounter_1109_);
lean_inc(v_levelAssignDepth_1108_);
lean_inc(v_depth_1107_);
lean_dec(v_mctx_1099_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1131_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1124_; 
v___x_1121_ = lean_box(0);
v___x_1122_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3___redArg(v_eAssignment_1115_, v_mvarId_1094_, v_val_1095_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 8, v___x_1122_);
v___x_1124_ = v___x_1119_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v_depth_1107_);
lean_ctor_set(v_reuseFailAlloc_1130_, 1, v_levelAssignDepth_1108_);
lean_ctor_set(v_reuseFailAlloc_1130_, 2, v_lmvarCounter_1109_);
lean_ctor_set(v_reuseFailAlloc_1130_, 3, v_mvarCounter_1110_);
lean_ctor_set(v_reuseFailAlloc_1130_, 4, v_lDecls_1111_);
lean_ctor_set(v_reuseFailAlloc_1130_, 5, v_decls_1112_);
lean_ctor_set(v_reuseFailAlloc_1130_, 6, v_userNames_1113_);
lean_ctor_set(v_reuseFailAlloc_1130_, 7, v_lAssignment_1114_);
lean_ctor_set(v_reuseFailAlloc_1130_, 8, v___x_1122_);
lean_ctor_set(v_reuseFailAlloc_1130_, 9, v_dAssignment_1116_);
lean_ctor_set(v_reuseFailAlloc_1130_, 10, v_instanceTypedMVars_1117_);
v___x_1124_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
lean_object* v___x_1126_; 
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 0, v___x_1124_);
v___x_1126_ = v___x_1105_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___x_1124_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v_cache_1100_);
lean_ctor_set(v_reuseFailAlloc_1129_, 2, v_zetaDeltaFVarIds_1101_);
lean_ctor_set(v_reuseFailAlloc_1129_, 3, v_postponed_1102_);
lean_ctor_set(v_reuseFailAlloc_1129_, 4, v_diag_1103_);
v___x_1126_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1127_; uint8_t v_tag_1128_; 
v___x_1127_ = lean_st_ref_put(v___y_1096_, v___x_1126_);
v_tag_1128_ = 0;
struct lean_results_1 _res = {v___x_1121_, v_tag_1128_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg___boxed(lean_object* v_mvarId_1133_, lean_object* v_val_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v_res_1137_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg(v_mvarId_1133_, v_val_1134_, v___y_1135_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v___y_1135_);
return v_res_1137_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg(lean_object* v_as_1138_, lean_object* v_a_1139_, lean_object* v_x_1140_){
_start:
{
lean_object* v_zero_1141_; uint8_t v_isZero_1142_; 
v_zero_1141_ = lean_unsigned_to_nat(0u);
v_isZero_1142_ = lean_nat_dec_eq(v_x_1140_, v_zero_1141_);
if (v_isZero_1142_ == 1)
{
lean_dec(v_x_1140_);
return v_isZero_1142_;
}
else
{
lean_object* v_fst_1143_; lean_object* v_one_1144_; lean_object* v_n_1145_; lean_object* v___x_1146_; lean_object* v_fst_1147_; uint8_t v___x_1148_; 
v_fst_1143_ = lean_ctor_get(v_a_1139_, 0);
v_one_1144_ = lean_unsigned_to_nat(1u);
v_n_1145_ = lean_nat_sub(v_x_1140_, v_one_1144_);
lean_dec(v_x_1140_);
v___x_1146_ = lean_array_fget_borrowed(v_as_1138_, v_n_1145_);
v_fst_1147_ = lean_ctor_get(v___x_1146_, 0);
v___x_1148_ = lean_nat_dec_eq(v_fst_1143_, v_fst_1147_);
if (v___x_1148_ == 0)
{
v_x_1140_ = v_n_1145_;
goto _start;
}
else
{
lean_dec(v_n_1145_);
return v_isZero_1142_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg___boxed(lean_object* v_as_1150_, lean_object* v_a_1151_, lean_object* v_x_1152_){
_start:
{
uint8_t v_res_1153_; lean_object* v_r_1154_; 
v_res_1153_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg(v_as_1150_, v_a_1151_, v_x_1152_);
lean_dec_ref(v_a_1151_);
lean_dec_ref(v_as_1150_);
v_r_1154_ = lean_box(v_res_1153_);
return v_r_1154_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10(lean_object* v_as_1155_, lean_object* v_i_1156_){
_start:
{
lean_object* v___x_1157_; uint8_t v___x_1158_; 
v___x_1157_ = lean_array_get_size(v_as_1155_);
v___x_1158_ = lean_nat_dec_lt(v_i_1156_, v___x_1157_);
if (v___x_1158_ == 0)
{
uint8_t v___x_1159_; 
lean_dec(v_i_1156_);
v___x_1159_ = 1;
return v___x_1159_;
}
else
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
v___x_1160_ = lean_array_fget_borrowed(v_as_1155_, v_i_1156_);
lean_inc(v_i_1156_);
v___x_1161_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg(v_as_1155_, v___x_1160_, v_i_1156_);
if (v___x_1161_ == 0)
{
lean_dec(v_i_1156_);
return v___x_1161_;
}
else
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1162_ = lean_unsigned_to_nat(1u);
v___x_1163_ = lean_nat_add(v_i_1156_, v___x_1162_);
lean_dec(v_i_1156_);
v_i_1156_ = v___x_1163_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10___boxed(lean_object* v_as_1165_, lean_object* v_i_1166_){
_start:
{
uint8_t v_res_1167_; lean_object* v_r_1168_; 
v_res_1167_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10(v_as_1165_, v_i_1166_);
lean_dec_ref(v_as_1165_);
v_r_1168_ = lean_box(v_res_1167_);
return v_r_1168_;
}
}
LEAN_EXPORT uint8_t l_Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8(lean_object* v_as_1169_){
_start:
{
lean_object* v___x_1170_; uint8_t v___x_1171_; 
v___x_1170_ = lean_unsigned_to_nat(0u);
v___x_1171_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10(v_as_1169_, v___x_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8___boxed(lean_object* v_as_1172_){
_start:
{
uint8_t v_res_1173_; lean_object* v_r_1174_; 
v_res_1173_ = l_Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8(v_as_1172_);
lean_dec_ref(v_as_1172_);
v_r_1174_ = lean_box(v_res_1173_);
return v_r_1174_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__0(void){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1175_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1(void){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1176_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__0, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__0_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__0);
v___x_1177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
return v___x_1177_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__2(void){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1178_ = lean_unsigned_to_nat(0u);
v___x_1179_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1);
v___x_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
lean_ctor_set(v___x_1180_, 1, v___x_1178_);
return v___x_1180_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__3(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1181_ = lean_unsigned_to_nat(32u);
v___x_1182_ = lean_mk_empty_array_with_capacity(v___x_1181_);
v___x_1183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
return v___x_1183_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__4(void){
_start:
{
size_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1184_ = ((size_t)5ULL);
v___x_1185_ = lean_unsigned_to_nat(0u);
v___x_1186_ = lean_unsigned_to_nat(32u);
v___x_1187_ = lean_mk_empty_array_with_capacity(v___x_1186_);
v___x_1188_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__3, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__3_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__3);
v___x_1189_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v___x_1187_);
lean_ctor_set(v___x_1189_, 2, v___x_1185_);
lean_ctor_set(v___x_1189_, 3, v___x_1185_);
lean_ctor_set_usize(v___x_1189_, 4, v___x_1184_);
return v___x_1189_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__5(void){
_start:
{
lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1190_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__4, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__4_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__4);
v___x_1191_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__1);
v___x_1192_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
lean_ctor_set(v___x_1192_, 2, v___x_1191_);
lean_ctor_set(v___x_1192_, 3, v___x_1190_);
return v___x_1192_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__6(void){
_start:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1193_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__5, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__5_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__5);
v___x_1194_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__2, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__2_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__2);
v___x_1195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v___x_1193_);
return v___x_1195_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__7));
v___x_1198_ = l_Lean_stringToMessageData(v___x_1197_);
return v___x_1198_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__10(void){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__9));
v___x_1201_ = l_Lean_stringToMessageData(v___x_1200_);
return v___x_1201_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__12(void){
_start:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1203_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__11));
v___x_1204_ = l_Lean_stringToMessageData(v___x_1203_);
return v___x_1204_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__14(void){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1206_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__13));
v___x_1207_ = l_Lean_stringToMessageData(v___x_1206_);
return v___x_1207_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__17(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__16));
v___x_1212_ = l_Lean_stringToMessageData(v___x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern___lam__8(uint8_t v___x_1233_, lean_object* v___f_1234_, lean_object* v___f_1235_, uint8_t v___x_1236_, lean_object* v___f_1237_, lean_object* v_stx_1238_, lean_object* v___x_1239_, lean_object* v___x_1240_, lean_object* v___x_1241_, lean_object* v___x_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v___y_1253_; lean_object* v_subgoals_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1291_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v___y_1304_; lean_object* v___y_1305_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; 
if (v___x_1233_ == 0)
{
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
}
else
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___y_1360_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v_occs_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v___y_1463_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v___y_1484_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1489_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v_occs_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1546_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1333_ = lean_unsigned_to_nat(0u);
v___x_1334_ = lean_unsigned_to_nat(1u);
v___x_1608_ = l_Lean_Syntax_getArg(v_stx_1238_, v___x_1334_);
v___x_1609_ = l_Lean_Syntax_isNone(v___x_1608_);
if (v___x_1609_ == 0)
{
uint8_t v___x_1610_; 
lean_inc(v___x_1608_);
v___x_1610_ = l_Lean_Syntax_matchesNull(v___x_1608_, v___x_1334_);
if (v___x_1610_ == 0)
{
lean_dec(v___x_1608_);
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
}
else
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
v___x_1613_ = l_Lean_Syntax_getArg(v___x_1608_, v___x_1333_);
lean_dec(v___x_1608_);
v___x_1614_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__27));
lean_inc_ref(v___x_1242_);
lean_inc_ref(v___x_1241_);
lean_inc_ref(v___x_1240_);
lean_inc_ref(v___x_1239_);
v___x_1615_ = l_Lean_Name_mkStr5(v___x_1239_, v___x_1240_, v___x_1241_, v___x_1242_, v___x_1614_);
lean_inc(v___x_1613_);
v___x_1616_ = l_Lean_Syntax_isOfKind(v___x_1613_, v___x_1615_);
lean_dec(v___x_1615_);
if (v___x_1616_ == 0)
{
lean_dec(v___x_1613_);
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
}
else
{
lean_object* v___x_1619_; lean_object* v_occs_1620_; lean_object* v___x_1621_; 
v___x_1619_ = lean_unsigned_to_nat(3u);
v_occs_1620_ = l_Lean_Syntax_getArg(v___x_1613_, v___x_1619_);
lean_dec(v___x_1613_);
v___x_1621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1621_, 0, v_occs_1620_);
v_occs_1542_ = v___x_1621_;
v___y_1543_ = v___y_1243_;
v___y_1544_ = v___y_1244_;
v___y_1545_ = v___y_1245_;
v___y_1546_ = v___y_1246_;
v___y_1547_ = v___y_1247_;
v___y_1548_ = v___y_1248_;
v___y_1549_ = v___y_1249_;
v___y_1550_ = v___y_1250_;
goto v___jp_1541_;
}
}
}
else
{
lean_object* v___x_1622_; 
lean_dec(v___x_1608_);
v___x_1622_ = lean_box(0);
v_occs_1542_ = v___x_1622_;
v___y_1543_ = v___y_1243_;
v___y_1544_ = v___y_1244_;
v___y_1545_ = v___y_1245_;
v___y_1546_ = v___y_1246_;
v___y_1547_ = v___y_1247_;
v___y_1548_ = v___y_1248_;
v___y_1549_ = v___y_1249_;
v___y_1550_ = v___y_1250_;
goto v___jp_1541_;
}
v___jp_1335_:
{
lean_object* v___x_1346_; uint8_t v___x_1347_; 
v___x_1346_ = lean_array_get_size(v___y_1337_);
v___x_1347_ = lean_nat_dec_eq(v___x_1346_, v___x_1333_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = lean_nat_sub(v___x_1346_, v___x_1334_);
v___x_1349_ = lean_nat_dec_le(v___x_1333_, v___x_1348_);
if (v___x_1349_ == 0)
{
lean_inc(v___x_1348_);
v___y_1317_ = v___x_1346_;
v___y_1318_ = v___y_1342_;
v___y_1319_ = v___y_1344_;
v___y_1320_ = v___y_1343_;
v___y_1321_ = v___y_1338_;
v___y_1322_ = v___y_1341_;
v___y_1323_ = v___y_1336_;
v___y_1324_ = v___y_1345_;
v___y_1325_ = v___y_1337_;
v___y_1326_ = v___y_1340_;
v___y_1327_ = v___y_1339_;
v___y_1328_ = v___x_1348_;
v___y_1329_ = v___x_1348_;
goto v___jp_1316_;
}
else
{
v___y_1317_ = v___x_1346_;
v___y_1318_ = v___y_1342_;
v___y_1319_ = v___y_1344_;
v___y_1320_ = v___y_1343_;
v___y_1321_ = v___y_1338_;
v___y_1322_ = v___y_1341_;
v___y_1323_ = v___y_1336_;
v___y_1324_ = v___y_1345_;
v___y_1325_ = v___y_1337_;
v___y_1326_ = v___y_1340_;
v___y_1327_ = v___y_1339_;
v___y_1328_ = v___x_1348_;
v___y_1329_ = v___x_1333_;
goto v___jp_1316_;
}
}
else
{
lean_dec_ref(v___f_1234_);
v___y_1282_ = v___y_1336_;
v___y_1283_ = v___y_1345_;
v___y_1284_ = v___y_1342_;
v___y_1285_ = v___y_1344_;
v___y_1286_ = v___y_1343_;
v___y_1287_ = v___y_1338_;
v___y_1288_ = v___y_1341_;
v___y_1289_ = v___y_1340_;
v___y_1290_ = v___y_1339_;
v___y_1291_ = v___y_1337_;
goto v___jp_1281_;
}
}
v___jp_1350_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___y_1371_; uint8_t v___y_1372_; 
v___x_1367_ = l_Lean_Meta_Simp_Context_setMemoize(v___y_1365_, v___y_1366_);
v___x_1368_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__6, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__6_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__6);
lean_inc(v___y_1353_);
lean_inc_ref(v___y_1363_);
v___x_1369_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_pre___boxed), 11, 2);
lean_closure_set(v___x_1369_, 0, v___y_1363_);
lean_closure_set(v___x_1369_, 1, v___y_1353_);
lean_inc_ref(v___y_1358_);
lean_inc_ref(v___y_1355_);
v___x_1370_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v___y_1360_);
lean_ctor_set(v___x_1370_, 2, v___y_1355_);
lean_ctor_set(v___x_1370_, 3, v___f_1235_);
lean_ctor_set(v___x_1370_, 4, v___y_1358_);
lean_ctor_set_uint8(v___x_1370_, sizeof(void*)*5, v___x_1236_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_main(v___y_1357_, v___x_1367_, v___x_1368_, v___x_1370_, v___y_1351_, v___y_1356_, v___y_1354_, v___y_1361_);
v___y_1371_ = _res.v0;
v___y_1372_ = _res.v1;
}
if (v___y_1372_ == 0)
{
lean_object* v_fst_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1437_; 
v_fst_1373_ = lean_ctor_get(v___y_1371_, 0);
v_isSharedCheck_1437_ = !lean_is_exclusive(v___y_1371_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; 
v_unused_1438_ = lean_ctor_get(v___y_1371_, 1);
lean_dec(v_unused_1438_);
v___x_1375_ = v___y_1371_;
v_isShared_1376_ = v_isSharedCheck_1437_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_fst_1373_);
lean_dec(v___y_1371_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1437_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_st_ref_get(v___y_1353_);
lean_dec(v___y_1353_);
if (lean_obj_tag(v___x_1377_) == 0)
{
lean_object* v_subgoals_1378_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
lean_dec_ref(v___f_1234_);
v_subgoals_1378_ = lean_ctor_get(v___x_1377_, 0);
lean_inc_ref(v_subgoals_1378_);
lean_dec_ref_known(v___x_1377_, 1);
v___x_1379_ = lean_array_get_size(v_subgoals_1378_);
v___x_1380_ = lean_nat_dec_eq(v___x_1379_, v___x_1333_);
if (v___x_1380_ == 0)
{
lean_del_object(v___x_1375_);
lean_dec_ref(v___y_1363_);
v___y_1253_ = v_fst_1373_;
v_subgoals_1254_ = v_subgoals_1378_;
v___y_1255_ = v___y_1359_;
v___y_1256_ = v___y_1364_;
v___y_1257_ = v___y_1362_;
v___y_1258_ = v___y_1352_;
v___y_1259_ = v___y_1351_;
v___y_1260_ = v___y_1356_;
v___y_1261_ = v___y_1354_;
v___y_1262_ = v___y_1361_;
goto v___jp_1252_;
}
else
{
lean_object* v_expr_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1385_; 
lean_dec_ref(v_subgoals_1378_);
lean_dec(v_fst_1373_);
v_expr_1381_ = lean_ctor_get(v___y_1363_, 2);
lean_inc_ref(v_expr_1381_);
lean_dec_ref(v___y_1363_);
v___x_1382_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8);
v___x_1383_ = l_Lean_indentExpr(v_expr_1381_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set_tag(v___x_1375_, 8);
lean_ctor_set(v___x_1375_, 1, v___x_1383_);
lean_ctor_set(v___x_1375_, 0, v___x_1382_);
v___x_1385_ = v___x_1375_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1389_, 1, v___x_1383_);
v___x_1385_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
lean_object* v___y_1386_; uint8_t v___y_1387_; uint8_t v_tag_1388_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v___x_1385_, v___y_1351_, v___y_1356_, v___y_1354_, v___y_1361_);
v___y_1386_ = _res.v0;
v___y_1387_ = _res.v1;
}
v_tag_1388_ = 1;
struct lean_results_1 _res = {v___y_1386_, v_tag_1388_};
return _res;
}
}
}
else
{
lean_object* v_subgoals_1390_; lean_object* v_idx_1391_; lean_object* v_remaining_1392_; uint8_t v___x_1393_; 
v_subgoals_1390_ = lean_ctor_get(v___x_1377_, 0);
lean_inc_ref(v_subgoals_1390_);
v_idx_1391_ = lean_ctor_get(v___x_1377_, 1);
lean_inc(v_idx_1391_);
v_remaining_1392_ = lean_ctor_get(v___x_1377_, 2);
lean_inc(v_remaining_1392_);
lean_dec_ref_known(v___x_1377_, 3);
v___x_1393_ = lean_nat_dec_eq(v_idx_1391_, v___x_1333_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; 
lean_dec_ref(v___y_1363_);
v___x_1394_ = l_List_getLast_x3f___redArg(v_remaining_1392_);
lean_dec(v_remaining_1392_);
if (lean_obj_tag(v___x_1394_) == 1)
{
lean_object* v_val_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1427_; 
lean_dec_ref(v_subgoals_1390_);
lean_dec(v_fst_1373_);
lean_dec_ref(v___f_1234_);
v_val_1395_ = lean_ctor_get(v___x_1394_, 0);
v_isSharedCheck_1427_ = !lean_is_exclusive(v___x_1394_);
if (v_isSharedCheck_1427_ == 0)
{
v___x_1397_ = v___x_1394_;
v_isShared_1398_ = v_isSharedCheck_1427_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_val_1395_);
lean_dec(v___x_1394_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1427_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v_fst_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1425_; 
v_fst_1399_ = lean_ctor_get(v_val_1395_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_val_1395_);
if (v_isSharedCheck_1425_ == 0)
{
lean_object* v_unused_1426_; 
v_unused_1426_ = lean_ctor_get(v_val_1395_, 1);
lean_dec(v_unused_1426_);
v___x_1401_ = v_val_1395_;
v_isShared_1402_ = v_isSharedCheck_1425_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_fst_1399_);
lean_dec(v_val_1395_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1425_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1406_; 
v___x_1403_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__10, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__10_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__10);
v___x_1404_ = l_Nat_reprFast(v_idx_1391_);
lean_dec(v_idx_1391_);
if (v_isShared_1398_ == 0)
{
lean_ctor_set_tag(v___x_1397_, 3);
lean_ctor_set(v___x_1397_, 0, v___x_1404_);
v___x_1406_ = v___x_1397_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1404_);
v___x_1406_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1407_; lean_object* v___x_1409_; 
v___x_1407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set_tag(v___x_1401_, 8);
lean_ctor_set(v___x_1401_, 1, v___x_1407_);
lean_ctor_set(v___x_1401_, 0, v___x_1403_);
v___x_1409_ = v___x_1401_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v___x_1403_);
lean_ctor_set(v_reuseFailAlloc_1423_, 1, v___x_1407_);
v___x_1409_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; lean_object* v___x_1412_; 
v___x_1410_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__12, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__12_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__12);
if (v_isShared_1376_ == 0)
{
lean_ctor_set_tag(v___x_1375_, 8);
lean_ctor_set(v___x_1375_, 1, v___x_1410_);
lean_ctor_set(v___x_1375_, 0, v___x_1409_);
v___x_1412_ = v___x_1375_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1422_, 1, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1413_ = lean_nat_add(v_fst_1399_, v___x_1334_);
lean_dec(v_fst_1399_);
v___x_1414_ = l_Nat_reprFast(v___x_1413_);
lean_dec(v___x_1413_);
v___x_1415_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
v___x_1416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
v___x_1417_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1417_, 0, v___x_1412_);
lean_ctor_set(v___x_1417_, 1, v___x_1416_);
v___x_1418_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__14, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__14_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__14);
v___x_1419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1417_);
lean_ctor_set(v___x_1419_, 1, v___x_1418_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v___x_1419_, v___y_1351_, v___y_1356_, v___y_1354_, v___y_1361_);
}
}
}
}
}
}
else
{
lean_dec(v___x_1394_);
lean_dec(v_idx_1391_);
lean_del_object(v___x_1375_);
v___y_1336_ = v_fst_1373_;
v___y_1337_ = v_subgoals_1390_;
v___y_1338_ = v___y_1359_;
v___y_1339_ = v___y_1364_;
v___y_1340_ = v___y_1362_;
v___y_1341_ = v___y_1352_;
v___y_1342_ = v___y_1351_;
v___y_1343_ = v___y_1356_;
v___y_1344_ = v___y_1354_;
v___y_1345_ = v___y_1361_;
goto v___jp_1335_;
}
}
else
{
lean_object* v_expr_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
lean_dec(v_remaining_1392_);
lean_dec(v_idx_1391_);
lean_dec_ref(v_subgoals_1390_);
lean_dec(v_fst_1373_);
lean_dec_ref(v___f_1234_);
v_expr_1428_ = lean_ctor_get(v___y_1363_, 2);
lean_inc_ref(v_expr_1428_);
lean_dec_ref(v___y_1363_);
v___x_1429_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__8);
v___x_1430_ = l_Lean_indentExpr(v_expr_1428_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set_tag(v___x_1375_, 8);
lean_ctor_set(v___x_1375_, 1, v___x_1430_);
lean_ctor_set(v___x_1375_, 0, v___x_1429_);
v___x_1432_ = v___x_1375_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_object* v___y_1433_; uint8_t v___y_1434_; uint8_t v_tag_1435_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v___x_1432_, v___y_1351_, v___y_1356_, v___y_1354_, v___y_1361_);
v___y_1433_ = _res.v0;
v___y_1434_ = _res.v1;
}
v_tag_1435_ = 1;
struct lean_results_1 _res = {v___y_1433_, v_tag_1435_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1439_; 
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1353_);
lean_dec_ref(v___f_1234_);
v_tag_1439_ = 1;
struct lean_results_1 _res = {v___y_1371_, v_tag_1439_};
return _res;
}
}
v___jp_1440_:
{
lean_object* v___x_1455_; lean_object* v___y_1456_; uint8_t v___y_1457_; 
lean_inc_ref(v_occs_1446_);
v___x_1455_ = lean_st_mk_ref(v_occs_1446_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_getContext___redArg(v___y_1451_, v___y_1453_, v___y_1454_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
if (v___y_1457_ == 0)
{
if (lean_ptr_tag(v_occs_1446_) == 0)
{
lean_dec_ref_known(v_occs_1446_, 1);
v___y_1351_ = v___y_1451_;
v___y_1352_ = v___y_1450_;
v___y_1353_ = v___x_1455_;
v___y_1354_ = v___y_1453_;
v___y_1355_ = v___y_1442_;
v___y_1356_ = v___y_1452_;
v___y_1357_ = v___y_1443_;
v___y_1358_ = v___y_1444_;
v___y_1359_ = v___y_1447_;
v___y_1360_ = v___y_1445_;
v___y_1361_ = v___y_1454_;
v___y_1362_ = v___y_1449_;
v___y_1363_ = v___y_1441_;
v___y_1364_ = v___y_1448_;
v___y_1365_ = v___y_1456_;
v___y_1366_ = v___x_1236_;
goto v___jp_1350_;
}
else
{
uint8_t v___x_1458_; 
lean_dec_ref(v_occs_1446_);
v___x_1458_ = 0;
v___y_1351_ = v___y_1451_;
v___y_1352_ = v___y_1450_;
v___y_1353_ = v___x_1455_;
v___y_1354_ = v___y_1453_;
v___y_1355_ = v___y_1442_;
v___y_1356_ = v___y_1452_;
v___y_1357_ = v___y_1443_;
v___y_1358_ = v___y_1444_;
v___y_1359_ = v___y_1447_;
v___y_1360_ = v___y_1445_;
v___y_1361_ = v___y_1454_;
v___y_1362_ = v___y_1449_;
v___y_1363_ = v___y_1441_;
v___y_1364_ = v___y_1448_;
v___y_1365_ = v___y_1456_;
v___y_1366_ = v___x_1458_;
goto v___jp_1350_;
}
}
else
{
uint8_t v_tag_1459_; 
lean_dec(v___x_1455_);
lean_dec_ref(v_occs_1446_);
lean_dec_ref(v___y_1445_);
lean_dec_ref(v___y_1443_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1459_};
return _res;
}
}
v___jp_1460_:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1475_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__15));
v___x_1476_ = lean_array_to_list(v___y_1461_);
v___x_1477_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1475_);
lean_ctor_set(v___x_1477_, 1, v___x_1333_);
lean_ctor_set(v___x_1477_, 2, v___x_1476_);
v___y_1441_ = v___y_1463_;
v___y_1442_ = v___y_1462_;
v___y_1443_ = v___y_1464_;
v___y_1444_ = v___y_1465_;
v___y_1445_ = v___y_1466_;
v_occs_1446_ = v___x_1477_;
v___y_1447_ = v___y_1467_;
v___y_1448_ = v___y_1468_;
v___y_1449_ = v___y_1469_;
v___y_1450_ = v___y_1470_;
v___y_1451_ = v___y_1471_;
v___y_1452_ = v___y_1472_;
v___y_1453_ = v___y_1473_;
v___y_1454_ = v___y_1474_;
goto v___jp_1440_;
}
v___jp_1478_:
{
uint8_t v___x_1493_; 
v___x_1493_ = l_Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8(v___y_1492_);
if (v___x_1493_ == 0)
{
lean_object* v___x_1494_; 
lean_dec_ref(v___y_1492_);
lean_dec_ref(v___y_1488_);
lean_dec_ref(v___y_1486_);
lean_dec_ref(v___y_1483_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
v___x_1494_ = lean_obj_once(&l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__17, &l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__17_once, _init_l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__17);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v___x_1494_, v___y_1479_, v___y_1480_, v___y_1482_, v___y_1487_);
}
else
{
v___y_1461_ = v___y_1492_;
v___y_1462_ = v___y_1481_;
v___y_1463_ = v___y_1488_;
v___y_1464_ = v___y_1483_;
v___y_1465_ = v___y_1484_;
v___y_1466_ = v___y_1486_;
v___y_1467_ = v___y_1485_;
v___y_1468_ = v___y_1490_;
v___y_1469_ = v___y_1491_;
v___y_1470_ = v___y_1489_;
v___y_1471_ = v___y_1479_;
v___y_1472_ = v___y_1480_;
v___y_1473_ = v___y_1482_;
v___y_1474_ = v___y_1487_;
goto v___jp_1460_;
}
}
v___jp_1497_:
{
size_t v___x_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; 
v___x_1515_ = lean_usize_of_nat(v___y_1510_);
v___x_1516_ = lean_usize_to_nat(v___x_1515_);
v___x_1517_ = lean_nat_dec_eq(v___x_1516_, v___y_1510_);
lean_dec(v___x_1516_);
if (v___x_1517_ == 0)
{
lean_object* v___x_1518_; 
v___x_1518_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1237_, v___y_1510_, v___y_1507_, v___y_1504_, v___y_1514_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1514_);
lean_dec(v___y_1510_);
v___y_1479_ = v___y_1498_;
v___y_1480_ = v___y_1499_;
v___y_1481_ = v___y_1500_;
v___y_1482_ = v___y_1501_;
v___y_1483_ = v___y_1502_;
v___y_1484_ = v___y_1503_;
v___y_1485_ = v___y_1505_;
v___y_1486_ = v___y_1506_;
v___y_1487_ = v___y_1508_;
v___y_1488_ = v___y_1509_;
v___y_1489_ = v___y_1511_;
v___y_1490_ = v___y_1512_;
v___y_1491_ = v___y_1513_;
v___y_1492_ = v___x_1518_;
goto v___jp_1478_;
}
else
{
size_t v_lo_1519_; size_t v_hi_1520_; lean_object* v___x_1521_; 
lean_dec(v___y_1510_);
lean_dec_ref(v___f_1237_);
v_lo_1519_ = lean_usize_of_nat(v___y_1504_);
lean_dec(v___y_1504_);
v_hi_1520_ = lean_usize_of_nat(v___y_1514_);
lean_dec(v___y_1514_);
v___x_1521_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg(v___y_1507_, v_lo_1519_, v_hi_1520_, v_lo_1519_, v_lo_1519_);
v___y_1479_ = v___y_1498_;
v___y_1480_ = v___y_1499_;
v___y_1481_ = v___y_1500_;
v___y_1482_ = v___y_1501_;
v___y_1483_ = v___y_1502_;
v___y_1484_ = v___y_1503_;
v___y_1485_ = v___y_1505_;
v___y_1486_ = v___y_1506_;
v___y_1487_ = v___y_1508_;
v___y_1488_ = v___y_1509_;
v___y_1489_ = v___y_1511_;
v___y_1490_ = v___y_1512_;
v___y_1491_ = v___y_1513_;
v___y_1492_ = v___x_1521_;
goto v___jp_1478_;
}
}
v___jp_1522_:
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_nat_dec_le(v___y_1539_, v___y_1531_);
if (v___x_1540_ == 0)
{
lean_dec(v___y_1531_);
lean_inc(v___y_1539_);
v___y_1498_ = v___y_1523_;
v___y_1499_ = v___y_1524_;
v___y_1500_ = v___y_1525_;
v___y_1501_ = v___y_1526_;
v___y_1502_ = v___y_1527_;
v___y_1503_ = v___y_1528_;
v___y_1504_ = v___y_1539_;
v___y_1505_ = v___y_1529_;
v___y_1506_ = v___y_1530_;
v___y_1507_ = v___y_1532_;
v___y_1508_ = v___y_1533_;
v___y_1509_ = v___y_1534_;
v___y_1510_ = v___y_1535_;
v___y_1511_ = v___y_1536_;
v___y_1512_ = v___y_1537_;
v___y_1513_ = v___y_1538_;
v___y_1514_ = v___y_1539_;
goto v___jp_1497_;
}
else
{
v___y_1498_ = v___y_1523_;
v___y_1499_ = v___y_1524_;
v___y_1500_ = v___y_1525_;
v___y_1501_ = v___y_1526_;
v___y_1502_ = v___y_1527_;
v___y_1503_ = v___y_1528_;
v___y_1504_ = v___y_1539_;
v___y_1505_ = v___y_1529_;
v___y_1506_ = v___y_1530_;
v___y_1507_ = v___y_1532_;
v___y_1508_ = v___y_1533_;
v___y_1509_ = v___y_1534_;
v___y_1510_ = v___y_1535_;
v___y_1511_ = v___y_1536_;
v___y_1512_ = v___y_1537_;
v___y_1513_ = v___y_1538_;
v___y_1514_ = v___y_1531_;
goto v___jp_1497_;
}
}
v___jp_1541_:
{
lean_object* v_declName_x3f_1551_; lean_object* v_macroStack_1552_; uint8_t v_mayPostpone_1553_; uint8_t v_errToSorry_1554_; lean_object* v_autoBoundImplicitContext_1555_; lean_object* v_autoBoundImplicitForbidden_1556_; lean_object* v_sectionVars_1557_; lean_object* v_sectionFVars_1558_; uint8_t v_implicitLambda_1559_; uint8_t v_heedElabAsElim_1560_; uint8_t v_isNoncomputableSection_1561_; uint8_t v_isMetaSection_1562_; uint8_t v_inPattern_1563_; lean_object* v_tacSnap_x3f_1564_; uint8_t v_saveRecAppSyntax_1565_; uint8_t v_holesAsSyntheticOpaque_1566_; lean_object* v_fixedTermElabs_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___f_1572_; lean_object* v___f_1573_; lean_object* v___f_1574_; lean_object* v___x_1575_; lean_object* v___f_1576_; lean_object* v___f_1577_; lean_object* v___x_1578_; lean_object* v___y_1579_; uint8_t v___y_1580_; 
v_declName_x3f_1551_ = lean_ctor_get(v___y_1545_, 0);
v_macroStack_1552_ = lean_ctor_get(v___y_1545_, 1);
v_mayPostpone_1553_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8);
v_errToSorry_1554_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 1);
v_autoBoundImplicitContext_1555_ = lean_ctor_get(v___y_1545_, 2);
v_autoBoundImplicitForbidden_1556_ = lean_ctor_get(v___y_1545_, 3);
v_sectionVars_1557_ = lean_ctor_get(v___y_1545_, 4);
v_sectionFVars_1558_ = lean_ctor_get(v___y_1545_, 5);
v_implicitLambda_1559_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 2);
v_heedElabAsElim_1560_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 3);
v_isNoncomputableSection_1561_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 4);
v_isMetaSection_1562_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 5);
v_inPattern_1563_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 7);
v_tacSnap_x3f_1564_ = lean_ctor_get(v___y_1545_, 6);
v_saveRecAppSyntax_1565_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 8);
v_holesAsSyntheticOpaque_1566_ = lean_ctor_get_uint8(v___y_1545_, sizeof(void*)*8 + 9);
v_fixedTermElabs_1567_ = lean_ctor_get(v___y_1545_, 7);
v___x_1568_ = lean_unsigned_to_nat(2u);
v___x_1569_ = l_Lean_Syntax_getArg(v_stx_1238_, v___x_1568_);
v___x_1570_ = lean_box(0);
v___x_1571_ = lean_box(v___x_1236_);
v___f_1572_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__3___boxed), 11, 2);
lean_closure_set(v___f_1572_, 0, v___x_1570_);
lean_closure_set(v___f_1572_, 1, v___x_1571_);
v___f_1573_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__18));
v___f_1574_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__19));
v___x_1575_ = lean_box(v___x_1236_);
lean_inc(v___x_1569_);
v___f_1576_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__6___boxed), 10, 3);
lean_closure_set(v___f_1576_, 0, v___x_1569_);
lean_closure_set(v___f_1576_, 1, v___x_1570_);
lean_closure_set(v___f_1576_, 2, v___x_1575_);
v___f_1577_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__7___boxed), 9, 2);
lean_closure_set(v___f_1577_, 0, v___x_1569_);
lean_closure_set(v___f_1577_, 1, v___f_1576_);
lean_inc_ref(v_fixedTermElabs_1567_);
lean_inc(v_tacSnap_x3f_1564_);
lean_inc(v_sectionFVars_1558_);
lean_inc(v_sectionVars_1557_);
lean_inc_ref(v_autoBoundImplicitForbidden_1556_);
lean_inc(v_autoBoundImplicitContext_1555_);
lean_inc(v_macroStack_1552_);
lean_inc(v_declName_x3f_1551_);
v___x_1578_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_1578_, 0, v_declName_x3f_1551_);
lean_ctor_set(v___x_1578_, 1, v_macroStack_1552_);
lean_ctor_set(v___x_1578_, 2, v_autoBoundImplicitContext_1555_);
lean_ctor_set(v___x_1578_, 3, v_autoBoundImplicitForbidden_1556_);
lean_ctor_set(v___x_1578_, 4, v_sectionVars_1557_);
lean_ctor_set(v___x_1578_, 5, v_sectionFVars_1558_);
lean_ctor_set(v___x_1578_, 6, v_tacSnap_x3f_1564_);
lean_ctor_set(v___x_1578_, 7, v_fixedTermElabs_1567_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8, v_mayPostpone_1553_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 1, v_errToSorry_1554_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 2, v_implicitLambda_1559_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 3, v_heedElabAsElim_1560_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 4, v_isNoncomputableSection_1561_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 5, v_isMetaSection_1562_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 6, v___x_1236_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 7, v_inPattern_1563_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 8, v_saveRecAppSyntax_1565_);
lean_ctor_set_uint8(v___x_1578_, sizeof(void*)*8 + 9, v_holesAsSyntheticOpaque_1566_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_withoutModifyingElabMetaStateWithInfo___redArg(v___f_1577_, v___x_1578_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_);
v___y_1579_ = _res.v0;
v___y_1580_ = _res.v1;
}
lean_dec_ref_known(v___x_1578_, 8);
if (v___y_1580_ == 0)
{
lean_object* v___y_1581_; uint8_t v___y_1582_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getLhs___redArg(v___y_1544_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_);
v___y_1581_ = _res.v0;
v___y_1582_ = _res.v1;
}
if (v___y_1582_ == 0)
{
if (!lean_is_scalar(v_occs_1542_))
{
lean_object* v_val_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; uint8_t v___x_1587_; 
v_val_1584_ = lean_ctor_get(v_occs_1542_, 0);
lean_inc_n(v_val_1584_, 2);
lean_dec_ref_known(v_occs_1542_, 1);
v___x_1585_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__23));
lean_inc_ref(v___x_1242_);
lean_inc_ref(v___x_1241_);
lean_inc_ref(v___x_1240_);
lean_inc_ref(v___x_1239_);
v___x_1586_ = l_Lean_Name_mkStr5(v___x_1239_, v___x_1240_, v___x_1241_, v___x_1242_, v___x_1585_);
v___x_1587_ = l_Lean_Syntax_isOfKind(v_val_1584_, v___x_1586_);
lean_dec(v___x_1586_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1588_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__24));
v___x_1589_ = l_Lean_Name_mkStr5(v___x_1239_, v___x_1240_, v___x_1241_, v___x_1242_, v___x_1588_);
lean_inc(v_val_1584_);
v___x_1590_ = l_Lean_Syntax_isOfKind(v_val_1584_, v___x_1589_);
lean_dec(v___x_1589_);
if (v___x_1590_ == 0)
{
lean_object* v___y_1591_; uint8_t v___y_1592_; uint8_t v_tag_1593_; 
lean_dec(v_val_1584_);
lean_dec(v___y_1581_);
lean_dec(v___y_1579_);
lean_dec_ref(v___f_1572_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__1___redArg();
v___y_1591_ = _res.v0;
v___y_1592_ = _res.v1;
}
v_tag_1593_ = 1;
struct lean_results_1 _res = {v___y_1591_, v_tag_1593_};
return _res;
}
else
{
lean_object* v___x_1594_; lean_object* v___x_1595_; size_t v_sz_1596_; size_t v___x_1597_; lean_object* v___y_1598_; uint8_t v___y_1599_; 
v___x_1594_ = l_Lean_Syntax_getArg(v_val_1584_, v___x_1333_);
lean_dec(v_val_1584_);
v___x_1595_ = l_Lean_Syntax_getArgs(v___x_1594_);
lean_dec(v___x_1594_);
v_sz_1596_ = lean_array_size(v___x_1595_);
v___x_1597_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg(v_sz_1596_, v___x_1597_, v___x_1595_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_);
v___y_1598_ = _res.v0;
v___y_1599_ = _res.v1;
}
if (v___y_1599_ == 0)
{
lean_object* v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = lean_array_get_size(v___y_1598_);
v___x_1601_ = lean_nat_dec_eq(v___x_1600_, v___x_1333_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; uint8_t v___x_1603_; 
v___x_1602_ = lean_nat_sub(v___x_1600_, v___x_1334_);
v___x_1603_ = lean_nat_dec_le(v___x_1333_, v___x_1602_);
if (v___x_1603_ == 0)
{
lean_inc(v___x_1602_);
v___y_1523_ = v___y_1547_;
v___y_1524_ = v___y_1548_;
v___y_1525_ = v___f_1573_;
v___y_1526_ = v___y_1549_;
v___y_1527_ = v___y_1581_;
v___y_1528_ = v___f_1574_;
v___y_1529_ = v___y_1543_;
v___y_1530_ = v___f_1572_;
v___y_1531_ = v___x_1602_;
v___y_1532_ = v___y_1598_;
v___y_1533_ = v___y_1550_;
v___y_1534_ = v___y_1579_;
v___y_1535_ = v___x_1600_;
v___y_1536_ = v___y_1546_;
v___y_1537_ = v___y_1544_;
v___y_1538_ = v___y_1545_;
v___y_1539_ = v___x_1602_;
goto v___jp_1522_;
}
else
{
v___y_1523_ = v___y_1547_;
v___y_1524_ = v___y_1548_;
v___y_1525_ = v___f_1573_;
v___y_1526_ = v___y_1549_;
v___y_1527_ = v___y_1581_;
v___y_1528_ = v___f_1574_;
v___y_1529_ = v___y_1543_;
v___y_1530_ = v___f_1572_;
v___y_1531_ = v___x_1602_;
v___y_1532_ = v___y_1598_;
v___y_1533_ = v___y_1550_;
v___y_1534_ = v___y_1579_;
v___y_1535_ = v___x_1600_;
v___y_1536_ = v___y_1546_;
v___y_1537_ = v___y_1544_;
v___y_1538_ = v___y_1545_;
v___y_1539_ = v___x_1333_;
goto v___jp_1522_;
}
}
else
{
lean_dec_ref(v___f_1237_);
v___y_1479_ = v___y_1547_;
v___y_1480_ = v___y_1548_;
v___y_1481_ = v___f_1573_;
v___y_1482_ = v___y_1549_;
v___y_1483_ = v___y_1581_;
v___y_1484_ = v___f_1574_;
v___y_1485_ = v___y_1543_;
v___y_1486_ = v___f_1572_;
v___y_1487_ = v___y_1550_;
v___y_1488_ = v___y_1579_;
v___y_1489_ = v___y_1546_;
v___y_1490_ = v___y_1544_;
v___y_1491_ = v___y_1545_;
v___y_1492_ = v___y_1598_;
goto v___jp_1478_;
}
}
else
{
uint8_t v_tag_1604_; 
lean_dec(v___y_1581_);
lean_dec(v___y_1579_);
lean_dec_ref(v___f_1572_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
v_tag_1604_ = 1;
struct lean_results_1 _res = {v___y_1598_, v_tag_1604_};
return _res;
}
}
}
else
{
lean_object* v___x_1605_; 
lean_dec(v_val_1584_);
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
v___x_1605_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__26));
v___y_1441_ = v___y_1579_;
v___y_1442_ = v___f_1573_;
v___y_1443_ = v___y_1581_;
v___y_1444_ = v___f_1574_;
v___y_1445_ = v___f_1572_;
v_occs_1446_ = v___x_1605_;
v___y_1447_ = v___y_1543_;
v___y_1448_ = v___y_1544_;
v___y_1449_ = v___y_1545_;
v___y_1450_ = v___y_1546_;
v___y_1451_ = v___y_1547_;
v___y_1452_ = v___y_1548_;
v___y_1453_ = v___y_1549_;
v___y_1454_ = v___y_1550_;
goto v___jp_1440_;
}
}
else
{
lean_object* v___x_1583_; 
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
v___x_1583_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___closed__22));
v___y_1441_ = v___y_1579_;
v___y_1442_ = v___f_1573_;
v___y_1443_ = v___y_1581_;
v___y_1444_ = v___f_1574_;
v___y_1445_ = v___f_1572_;
v_occs_1446_ = v___x_1583_;
v___y_1447_ = v___y_1543_;
v___y_1448_ = v___y_1544_;
v___y_1449_ = v___y_1545_;
v___y_1450_ = v___y_1546_;
v___y_1451_ = v___y_1547_;
v___y_1452_ = v___y_1548_;
v___y_1453_ = v___y_1549_;
v___y_1454_ = v___y_1550_;
goto v___jp_1440_;
}
}
else
{
uint8_t v_tag_1606_; 
lean_dec(v___y_1579_);
lean_dec_ref(v___f_1572_);
lean_dec(v_occs_1542_);
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
v_tag_1606_ = 1;
struct lean_results_1 _res = {v___y_1581_, v_tag_1606_};
return _res;
}
}
else
{
uint8_t v_tag_1607_; 
lean_dec_ref(v___f_1572_);
lean_dec(v_occs_1542_);
lean_dec_ref(v___x_1242_);
lean_dec_ref(v___x_1241_);
lean_dec_ref(v___x_1240_);
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___f_1237_);
lean_dec_ref(v___f_1235_);
lean_dec_ref(v___f_1234_);
v_tag_1607_ = 1;
struct lean_results_1 _res = {v___y_1579_, v_tag_1607_};
return _res;
}
}
}
v___jp_1252_:
{
lean_object* v___y_1263_; uint8_t v___y_1264_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_getRhs___redArg(v___y_1256_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_);
v___y_1263_ = _res.v0;
v___y_1264_ = _res.v1;
}
if (v___y_1264_ == 0)
{
lean_object* v_expr_1265_; lean_object* v___x_1266_; lean_object* v___y_1267_; uint8_t v___y_1268_; lean_object* v___y_1269_; uint8_t v___y_1270_; 
v_expr_1265_ = lean_ctor_get(v___y_1253_, 0);
v___x_1266_ = l_Lean_Expr_mvarId_x21(v___y_1263_);
lean_dec(v___y_1263_);
lean_inc_ref(v_expr_1265_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg(v___x_1266_, v_expr_1265_, v___y_1260_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
lean_dec(v___y_1267_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_1256_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_);
v___y_1269_ = _res.v0;
v___y_1270_ = _res.v1;
}
if (v___y_1270_ == 0)
{
lean_object* v___y_1271_; uint8_t v___y_1272_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v___y_1253_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
lean_object* v___y_1273_; uint8_t v___y_1274_; lean_object* v___x_1275_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg(v___y_1269_, v___y_1271_, v___y_1260_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
lean_dec(v___y_1273_);
v___x_1275_ = lean_array_to_list(v_subgoals_1254_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1275_, v___y_1256_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_);
}
else
{
uint8_t v_tag_1278_; 
lean_dec(v___y_1269_);
lean_dec_ref(v_subgoals_1254_);
v_tag_1278_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1278_};
return _res;
}
}
else
{
uint8_t v_tag_1279_; 
lean_dec_ref(v_subgoals_1254_);
lean_dec_ref(v___y_1253_);
v_tag_1279_ = 1;
struct lean_results_1 _res = {v___y_1269_, v_tag_1279_};
return _res;
}
}
else
{
uint8_t v_tag_1280_; 
lean_dec_ref(v_subgoals_1254_);
lean_dec_ref(v___y_1253_);
v_tag_1280_ = 1;
struct lean_results_1 _res = {v___y_1263_, v_tag_1280_};
return _res;
}
}
v___jp_1281_:
{
size_t v_sz_1292_; size_t v___x_1293_; lean_object* v___x_1294_; 
v_sz_1292_ = lean_array_size(v___y_1291_);
v___x_1293_ = ((size_t)0ULL);
v___x_1294_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__5(v_sz_1292_, v___x_1293_, v___y_1291_);
v___y_1253_ = v___y_1282_;
v_subgoals_1254_ = v___x_1294_;
v___y_1255_ = v___y_1287_;
v___y_1256_ = v___y_1290_;
v___y_1257_ = v___y_1289_;
v___y_1258_ = v___y_1288_;
v___y_1259_ = v___y_1284_;
v___y_1260_ = v___y_1286_;
v___y_1261_ = v___y_1285_;
v___y_1262_ = v___y_1283_;
goto v___jp_1252_;
}
v___jp_1295_:
{
size_t v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v___x_1309_ = lean_usize_of_nat(v___y_1296_);
v___x_1310_ = lean_usize_to_nat(v___x_1309_);
v___x_1311_ = lean_nat_dec_eq(v___x_1310_, v___y_1296_);
lean_dec(v___x_1310_);
if (v___x_1311_ == 0)
{
lean_object* v___x_1312_; 
v___x_1312_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1234_, v___y_1296_, v___y_1304_, v___y_1305_, v___y_1308_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1308_);
lean_dec(v___y_1296_);
v___y_1282_ = v___y_1302_;
v___y_1283_ = v___y_1303_;
v___y_1284_ = v___y_1297_;
v___y_1285_ = v___y_1298_;
v___y_1286_ = v___y_1299_;
v___y_1287_ = v___y_1300_;
v___y_1288_ = v___y_1301_;
v___y_1289_ = v___y_1306_;
v___y_1290_ = v___y_1307_;
v___y_1291_ = v___x_1312_;
goto v___jp_1281_;
}
else
{
size_t v_lo_1313_; size_t v_hi_1314_; lean_object* v___x_1315_; 
lean_dec(v___y_1296_);
lean_dec_ref(v___f_1234_);
v_lo_1313_ = lean_usize_of_nat(v___y_1305_);
lean_dec(v___y_1305_);
v_hi_1314_ = lean_usize_of_nat(v___y_1308_);
lean_dec(v___y_1308_);
v___x_1315_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg(v___y_1304_, v_lo_1313_, v_hi_1314_, v_lo_1313_, v_lo_1313_);
v___y_1282_ = v___y_1302_;
v___y_1283_ = v___y_1303_;
v___y_1284_ = v___y_1297_;
v___y_1285_ = v___y_1298_;
v___y_1286_ = v___y_1299_;
v___y_1287_ = v___y_1300_;
v___y_1288_ = v___y_1301_;
v___y_1289_ = v___y_1306_;
v___y_1290_ = v___y_1307_;
v___y_1291_ = v___x_1315_;
goto v___jp_1281_;
}
}
v___jp_1316_:
{
uint8_t v___x_1330_; 
v___x_1330_ = lean_nat_dec_le(v___y_1329_, v___y_1328_);
if (v___x_1330_ == 0)
{
lean_dec(v___y_1328_);
lean_inc(v___y_1329_);
v___y_1296_ = v___y_1317_;
v___y_1297_ = v___y_1318_;
v___y_1298_ = v___y_1319_;
v___y_1299_ = v___y_1320_;
v___y_1300_ = v___y_1321_;
v___y_1301_ = v___y_1322_;
v___y_1302_ = v___y_1323_;
v___y_1303_ = v___y_1324_;
v___y_1304_ = v___y_1325_;
v___y_1305_ = v___y_1329_;
v___y_1306_ = v___y_1326_;
v___y_1307_ = v___y_1327_;
v___y_1308_ = v___y_1329_;
goto v___jp_1295_;
}
else
{
v___y_1296_ = v___y_1317_;
v___y_1297_ = v___y_1318_;
v___y_1298_ = v___y_1319_;
v___y_1299_ = v___y_1320_;
v___y_1300_ = v___y_1321_;
v___y_1301_ = v___y_1322_;
v___y_1302_ = v___y_1323_;
v___y_1303_ = v___y_1324_;
v___y_1304_ = v___y_1325_;
v___y_1305_ = v___y_1329_;
v___y_1306_ = v___y_1326_;
v___y_1307_ = v___y_1327_;
v___y_1308_ = v___y_1328_;
goto v___jp_1295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___boxed(lean_object** _args){
lean_object* v___x_1623_ = _args[0];
lean_object* v___f_1624_ = _args[1];
lean_object* v___f_1625_ = _args[2];
lean_object* v___x_1626_ = _args[3];
lean_object* v___f_1627_ = _args[4];
lean_object* v_stx_1628_ = _args[5];
lean_object* v___x_1629_ = _args[6];
lean_object* v___x_1630_ = _args[7];
lean_object* v___x_1631_ = _args[8];
lean_object* v___x_1632_ = _args[9];
lean_object* v___y_1633_ = _args[10];
lean_object* v___y_1634_ = _args[11];
lean_object* v___y_1635_ = _args[12];
lean_object* v___y_1636_ = _args[13];
lean_object* v___y_1637_ = _args[14];
lean_object* v___y_1638_ = _args[15];
lean_object* v___y_1639_ = _args[16];
lean_object* v___y_1640_ = _args[17];
lean_object* v___y_1641_ = _args[18];
_start:
{
uint8_t v___x_14355__boxed_1642_; uint8_t v___x_14358__boxed_1643_; lean_object* v_res_1644_; 
v___x_14355__boxed_1642_ = lean_unbox(v___x_1623_);
v___x_14358__boxed_1643_ = lean_unbox(v___x_1626_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern___lam__8(v___x_14355__boxed_1642_, v___f_1624_, v___f_1625_, v___x_14358__boxed_1643_, v___f_1627_, v_stx_1628_, v___x_1629_, v___x_1630_, v___x_1631_, v___x_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v_res_1644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1644_, 0, _res.v0);
}
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v_stx_1628_);
return v_res_1644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Conv_evalPattern(lean_object* v_stx_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v___f_1669_; lean_object* v___f_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; uint8_t v___x_1677_; uint8_t v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___y_1681_; 
v___f_1669_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__0));
v___f_1670_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__1));
v___f_1671_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__2));
v___x_1672_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__3));
v___x_1673_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__4));
v___x_1674_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__5));
v___x_1675_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__6));
v___x_1676_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__8));
lean_inc(v_stx_1659_);
v___x_1677_ = l_Lean_Syntax_isOfKind(v_stx_1659_, v___x_1676_);
v___x_1678_ = 1;
v___x_1679_ = lean_box(v___x_1677_);
v___x_1680_ = lean_box(v___x_1678_);
v___y_1681_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalPattern___lam__8___boxed), 19, 10);
lean_closure_set(v___y_1681_, 0, v___x_1679_);
lean_closure_set(v___y_1681_, 1, v___f_1671_);
lean_closure_set(v___y_1681_, 2, v___f_1670_);
lean_closure_set(v___y_1681_, 3, v___x_1680_);
lean_closure_set(v___y_1681_, 4, v___f_1669_);
lean_closure_set(v___y_1681_, 5, v_stx_1659_);
lean_closure_set(v___y_1681_, 6, v___x_1672_);
lean_closure_set(v___y_1681_, 7, v___x_1673_);
lean_closure_set(v___y_1681_, 8, v___x_1674_);
lean_closure_set(v___y_1681_, 9, v___x_1675_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___y_1681_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_, v_a_1667_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Conv_evalPattern___boxed(lean_object* v_stx_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v_res_1694_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Conv_evalPattern(v_stx_1684_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_);
v_res_1694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1694_, 0, _res.v0);
}
lean_dec(v_a_1692_);
lean_dec_ref(v_a_1691_);
lean_dec(v_a_1690_);
lean_dec_ref(v_a_1689_);
lean_dec(v_a_1688_);
lean_dec_ref(v_a_1687_);
lean_dec(v_a_1686_);
lean_dec_ref(v_a_1685_);
return v_res_1694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0(lean_object* v_00_u03b1_1695_, lean_object* v_ref_1696_, lean_object* v_msg_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___redArg(v_ref_1696_, v_msg_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0___boxed(lean_object* v_00_u03b1_1709_, lean_object* v_ref_1710_, lean_object* v_msg_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__0(v_00_u03b1_1709_, v_ref_1710_, v_msg_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
v_res_1721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1721_, 0, _res.v0);
}
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
lean_dec(v_ref_1710_);
return v_res_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3(lean_object* v_mvarId_1722_, lean_object* v_val_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___redArg(v_mvarId_1722_, v_val_1723_, v___y_1729_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3___boxed(lean_object* v_mvarId_1735_, lean_object* v_val_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v_res_1746_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3(v_mvarId_1735_, v_val_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v_res_1746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1746_, 0, _res.v0);
}
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
return v_res_1746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4(lean_object* v_00_u03b1_1747_, lean_object* v_msg_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___redArg(v_msg_1748_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4___boxed(lean_object* v_00_u03b1_1760_, lean_object* v_msg_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__4(v_00_u03b1_1760_, v_msg_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec(v___y_1765_);
lean_dec_ref(v___y_1764_);
lean_dec(v___y_1763_);
lean_dec_ref(v___y_1762_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6(lean_object* v_n_1772_, lean_object* v_as_1773_, size_t v_lo_1774_, size_t v_hi_1775_, size_t v_i_1776_, size_t v_k_1777_, lean_object* v_hli_1778_, lean_object* v_hik_1779_, lean_object* v_hkh_1780_, lean_object* v_hhn_1781_){
_start:
{
lean_object* v___x_1782_; 
v___x_1782_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___redArg(v_as_1773_, v_lo_1774_, v_hi_1775_, v_i_1776_, v_k_1777_);
return v___x_1782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6___boxed(lean_object* v_n_1783_, lean_object* v_as_1784_, lean_object* v_lo_1785_, lean_object* v_hi_1786_, lean_object* v_i_1787_, lean_object* v_k_1788_, lean_object* v_hli_1789_, lean_object* v_hik_1790_, lean_object* v_hkh_1791_, lean_object* v_hhn_1792_){
_start:
{
size_t v_lo_boxed_1793_; size_t v_hi_boxed_1794_; size_t v_i_boxed_1795_; size_t v_k_boxed_1796_; lean_object* v_res_1797_; 
v_lo_boxed_1793_ = lean_unbox_usize(v_lo_1785_);
lean_dec(v_lo_1785_);
v_hi_boxed_1794_ = lean_unbox_usize(v_hi_1786_);
lean_dec(v_hi_1786_);
v_i_boxed_1795_ = lean_unbox_usize(v_i_1787_);
lean_dec(v_i_1787_);
v_k_boxed_1796_ = lean_unbox_usize(v_k_1788_);
lean_dec(v_k_1788_);
v_res_1797_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__6(v_n_1783_, v_as_1784_, v_lo_boxed_1793_, v_hi_boxed_1794_, v_i_boxed_1795_, v_k_boxed_1796_, v_hli_1789_, v_hik_1790_, v_hkh_1791_, v_hhn_1792_);
lean_dec(v_n_1783_);
return v_res_1797_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7(lean_object* v_as_1798_, size_t v_sz_1799_, size_t v_i_1800_, lean_object* v_bs_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___redArg(v_sz_1799_, v_i_1800_, v_bs_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7___boxed(lean_object* v_as_1813_, lean_object* v_sz_1814_, lean_object* v_i_1815_, lean_object* v_bs_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
size_t v_sz_boxed_1826_; size_t v_i_boxed_1827_; lean_object* v_res_1828_; 
v_sz_boxed_1826_ = lean_unbox_usize(v_sz_1814_);
lean_dec(v_sz_1814_);
v_i_boxed_1827_ = lean_unbox_usize(v_i_1815_);
lean_dec(v_i_1815_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__7(v_as_1813_, v_sz_boxed_1826_, v_i_boxed_1827_, v_bs_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
v_res_1828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1828_, 0, _res.v0);
}
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec(v___y_1820_);
lean_dec_ref(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec_ref(v_as_1813_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9(lean_object* v_n_1829_, lean_object* v_as_1830_, size_t v_lo_1831_, size_t v_hi_1832_, size_t v_i_1833_, size_t v_k_1834_, lean_object* v_hli_1835_, lean_object* v_hik_1836_, lean_object* v_hkh_1837_, lean_object* v_hhn_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___redArg(v_as_1830_, v_lo_1831_, v_hi_1832_, v_i_1833_, v_k_1834_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9___boxed(lean_object* v_n_1840_, lean_object* v_as_1841_, lean_object* v_lo_1842_, lean_object* v_hi_1843_, lean_object* v_i_1844_, lean_object* v_k_1845_, lean_object* v_hli_1846_, lean_object* v_hik_1847_, lean_object* v_hkh_1848_, lean_object* v_hhn_1849_){
_start:
{
size_t v_lo_boxed_1850_; size_t v_hi_boxed_1851_; size_t v_i_boxed_1852_; size_t v_k_boxed_1853_; lean_object* v_res_1854_; 
v_lo_boxed_1850_ = lean_unbox_usize(v_lo_1842_);
lean_dec(v_lo_1842_);
v_hi_boxed_1851_ = lean_unbox_usize(v_hi_1843_);
lean_dec(v_hi_1843_);
v_i_boxed_1852_ = lean_unbox_usize(v_i_1844_);
lean_dec(v_i_1844_);
v_k_boxed_1853_ = lean_unbox_usize(v_k_1845_);
lean_dec(v_k_1845_);
v_res_1854_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__9(v_n_1840_, v_as_1841_, v_lo_boxed_1850_, v_hi_boxed_1851_, v_i_boxed_1852_, v_k_boxed_1853_, v_hli_1846_, v_hik_1847_, v_hkh_1848_, v_hhn_1849_);
lean_dec(v_n_1840_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3(lean_object* v_00_u03b2_1855_, lean_object* v_x_1856_, lean_object* v_x_1857_, lean_object* v_x_1858_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3___redArg(v_x_1856_, v_x_1857_, v_x_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4(lean_object* v_00_u03b2_1860_, lean_object* v_x_1861_, size_t v_x_1862_, size_t v_x_1863_, lean_object* v_x_1864_, lean_object* v_x_1865_){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___redArg(v_x_1861_, v_x_1862_, v_x_1863_, v_x_1864_, v_x_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4___boxed(lean_object* v_00_u03b2_1867_, lean_object* v_x_1868_, lean_object* v_x_1869_, lean_object* v_x_1870_, lean_object* v_x_1871_, lean_object* v_x_1872_){
_start:
{
size_t v_x_15374__boxed_1873_; size_t v_x_15375__boxed_1874_; lean_object* v_res_1875_; 
v_x_15374__boxed_1873_ = lean_unbox_usize(v_x_1869_);
lean_dec(v_x_1869_);
v_x_15375__boxed_1874_ = lean_unbox_usize(v_x_1870_);
lean_dec(v_x_1870_);
v_res_1875_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4(v_00_u03b2_1867_, v_x_1868_, v_x_15374__boxed_1873_, v_x_15375__boxed_1874_, v_x_1871_, v_x_1872_);
return v_res_1875_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12(lean_object* v_as_1876_, lean_object* v_a_1877_, lean_object* v_x_1878_, lean_object* v_x_1879_){
_start:
{
uint8_t v___x_1880_; 
v___x_1880_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___redArg(v_as_1876_, v_a_1877_, v_x_1878_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12___boxed(lean_object* v_as_1881_, lean_object* v_a_1882_, lean_object* v_x_1883_, lean_object* v_x_1884_){
_start:
{
uint8_t v_res_1885_; lean_object* v_r_1886_; 
v_res_1885_ = l___private_Init_Data_Array_Basic_0__Array_allDiffAuxAux___at___00__private_Init_Data_Array_Basic_0__Array_allDiffAux___at___00Array_allDiff___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__8_spec__10_spec__12(v_as_1881_, v_a_1882_, v_x_1883_, v_x_1884_);
lean_dec_ref(v_a_1882_);
lean_dec_ref(v_as_1881_);
v_r_1886_ = lean_box(v_res_1885_);
return v_r_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12(lean_object* v_00_u03b2_1887_, lean_object* v_n_1888_, lean_object* v_k_1889_, lean_object* v_v_1890_){
_start:
{
lean_object* v___x_1891_; 
v___x_1891_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12___redArg(v_n_1888_, v_k_1889_, v_v_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13(lean_object* v_00_u03b2_1892_, size_t v_depth_1893_, lean_object* v_keys_1894_, lean_object* v_vals_1895_, lean_object* v_heq_1896_, lean_object* v_i_1897_, lean_object* v_entries_1898_){
_start:
{
lean_object* v___x_1899_; 
v___x_1899_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___redArg(v_depth_1893_, v_keys_1894_, v_vals_1895_, v_i_1897_, v_entries_1898_);
return v___x_1899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13___boxed(lean_object* v_00_u03b2_1900_, lean_object* v_depth_1901_, lean_object* v_keys_1902_, lean_object* v_vals_1903_, lean_object* v_heq_1904_, lean_object* v_i_1905_, lean_object* v_entries_1906_){
_start:
{
size_t v_depth_boxed_1907_; lean_object* v_res_1908_; 
v_depth_boxed_1907_ = lean_unbox_usize(v_depth_1901_);
lean_dec(v_depth_1901_);
v_res_1908_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__13(v_00_u03b2_1900_, v_depth_boxed_1907_, v_keys_1902_, v_vals_1903_, v_heq_1904_, v_i_1905_, v_entries_1906_);
lean_dec_ref(v_vals_1903_);
lean_dec_ref(v_keys_1902_);
return v_res_1908_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12_spec__14(lean_object* v_00_u03b2_1909_, lean_object* v_x_1910_, lean_object* v_x_1911_, lean_object* v_x_1912_, lean_object* v_x_1913_){
_start:
{
lean_object* v___x_1914_; 
v___x_1914_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Conv_evalPattern_spec__3_spec__3_spec__4_spec__12_spec__14___redArg(v_x_1910_, v_x_1911_, v_x_1912_, v_x_1913_);
return v___x_1914_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1(){
_start:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1924_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1925_ = ((lean_object*)(l_Lean_Elab_Tactic_Conv_evalPattern___closed__8));
v___x_1926_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2));
v___x_1927_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Conv_evalPattern___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1924_, v___x_1925_, v___x_1926_, v___x_1927_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___boxed(lean_object* v_a_1930_){
_start:
{
lean_object* v_res_1931_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1();
v_res_1931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1931_, 0, _res.v0);
}
return v_res_1931_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3(){
_start:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1958_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___closed__2));
v___x_1959_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1958_, v___x_1959_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___boxed(lean_object* v_a_1962_){
_start:
{
lean_object* v_res_1963_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3();
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
return v_res_1963_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Conv_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Conv_Pattern(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Conv_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Conv_Pattern_0__Lean_Elab_Tactic_Conv_evalPattern___regBuiltin_Lean_Elab_Tactic_Conv_evalPattern_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Conv_Pattern(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Conv_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Conv_Pattern(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Conv_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Conv_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Conv_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Conv_Pattern(builtin);
}
#ifdef __cplusplus
}
#endif
