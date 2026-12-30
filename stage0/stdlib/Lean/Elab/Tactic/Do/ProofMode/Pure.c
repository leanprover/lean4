// Lean compiler output
// Module: Lean.Elab.Tactic.Do.ProofMode.Pure
// Imports: public import Lean.Elab.Tactic.Do.ProofMode.MGoal import Lean.Elab.Tactic.Meta import Lean.Elab.Tactic.Do.ProofMode.Basic import Lean.Elab.Tactic.Do.ProofMode.Focus import Lean.Meta.Tactic.Rfl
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
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_synthInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_setType___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_applyRfl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mStartMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHypWithInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_FocusResult_restGoal(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_FocusResult_rewriteHyps(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshLevelMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
struct lean_results_1 l_Lean_Elab_runTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Pure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "thm"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__7___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__8___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "SPred"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "IsPure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__4_value),LEAN_SCALAR_PTR_LITERAL(237, 27, 197, 114, 200, 2, 153, 253)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_mkFreshLevelMVar___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "binderIdent"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mpure"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__2_value),LEAN_SCALAR_PTR_LITERAL(99, 40, 78, 170, 57, 132, 109, 163)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ProofMode"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabMPure"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 32, 90, 224, 99, 186, 132, 74)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(167, 48, 44, 122, 88, 53, 63, 251)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 186, 166, 18, 114, 151, 126, 123)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value_aux_4),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 69, 55, 193, 136, 208, 207, 117)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mpureIntro"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 145, 131, 67, 32, 11, 101, 202)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabMPureIntro"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 186, 47, 90, 191, 89, 235, 189)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ULift"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "down"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 162, 24, 1, 186, 170, 9, 57)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(8, 0, 133, 161, 22, 18, 91, 229)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pure"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(83, 183, 133, 62, 214, 202, 136, 98)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4_value;
static const lean_array_object l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_applyRflAndAndIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__0 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__1 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__1_value;
static const lean_string_object l_Lean_MVarId_applyRflAndAndIntro___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__2 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__3 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__3_value;
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 46, 244, 208, 18, 71, 77, 162)}};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__4 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__4_value;
static lean_once_cell_t l_Lean_MVarId_applyRflAndAndIntro___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__5;
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__6 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__6_value;
static lean_once_cell_t l_Lean_MVarId_applyRflAndAndIntro___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__7;
static const lean_string_object l_Lean_MVarId_applyRflAndAndIntro___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "spec"};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__8 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__8_value;
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(180, 190, 140, 210, 253, 78, 130, 238)}};
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 104, 229, 54, 179, 197, 12, 87)}};
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__9_value_aux_2),((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__8_value),LEAN_SCALAR_PTR_LITERAL(155, 14, 123, 28, 194, 252, 167, 244)}};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__9 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__9_value;
static const lean_string_object l_Lean_MVarId_applyRflAndAndIntro___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__10 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__10_value;
static const lean_ctor_object l_Lean_MVarId_applyRflAndAndIntro___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__10_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__11 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__11_value;
static lean_once_cell_t l_Lean_MVarId_applyRflAndAndIntro___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__12;
static const lean_string_object l_Lean_MVarId_applyRflAndAndIntro___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "pure Prop: "};
static const lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__13 = (const lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__13_value;
static lean_once_cell_t l_Lean_MVarId_applyRflAndAndIntro___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyRflAndAndIntro___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyRflAndAndIntro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_applyRflAndAndIntro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "discharged: "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "discharge\? "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__9_value)} };
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___boxed, .m_arity = 8, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_MVarId_applyRflAndAndIntro___closed__9_value),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__0_value)} };
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "pureRflAndAndIntro: "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tacticTrivial"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 113, 211, 1, 53, 106, 100, 38)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__2_value;
static const lean_array_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__0(lean_object* v___y_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_){
_start:
{
lean_object* v_lctx_6_; uint8_t v_tag_7_; 
v_lctx_6_ = lean_ctor_get(v___y_1_, 2);
v_tag_7_ = 0;
lean_inc_ref(v_lctx_6_);
struct lean_results_1 _res = {v_lctx_6_, v_tag_7_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__0___boxed(lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
lean_object* v_res_13_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__0(v___y_8_, v___y_9_, v___y_10_, v___y_11_);
v_res_13_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_13_, 0, _res.v0);
}
lean_dec(v___y_11_);
lean_dec_ref(v___y_10_);
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
return v_res_13_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__1(lean_object* v_name_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
return l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName(v_name_14_, v___y_17_, v___y_18_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__1___boxed(lean_object* v_name_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__1(v_name_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
lean_dec(v___y_24_);
lean_dec_ref(v___y_23_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2(lean_object* v_fst_31_, lean_object* v___x_32_, lean_object* v___x_33_, lean_object* v___x_34_, lean_object* v___x_35_, lean_object* v___x_36_, lean_object* v_00_u03c3s_37_, lean_object* v_hyp_38_, lean_object* v_00_u03c6_39_, lean_object* v_inst_40_, lean_object* v_u_41_, lean_object* v_fst_42_, lean_object* v_toPure_43_, lean_object* v_prf_44_){
_start:
{
lean_object* v_u_45_; lean_object* v_00_u03c3s_46_; lean_object* v_hyps_47_; lean_object* v_target_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_64_; 
v_u_45_ = lean_ctor_get(v_fst_31_, 0);
v_00_u03c3s_46_ = lean_ctor_get(v_fst_31_, 1);
v_hyps_47_ = lean_ctor_get(v_fst_31_, 2);
v_target_48_ = lean_ctor_get(v_fst_31_, 3);
v_isSharedCheck_64_ = !lean_is_exclusive(v_fst_31_);
if (v_isSharedCheck_64_ == 0)
{
v___x_50_ = v_fst_31_;
v_isShared_51_ = v_isSharedCheck_64_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_target_48_);
lean_inc(v_hyps_47_);
lean_inc(v_00_u03c3s_46_);
lean_inc(v_u_45_);
lean_dec(v_fst_31_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_64_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v_prf_56_; lean_object* v___x_57_; lean_object* v_goal_59_; 
v___x_52_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0));
v___x_53_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__1));
v___x_54_ = l_Lean_Name_mkStr6(v___x_32_, v___x_33_, v___x_34_, v___x_35_, v___x_52_, v___x_53_);
v___x_55_ = l_Lean_mkConst(v___x_54_, v___x_36_);
lean_inc_ref(v_target_48_);
lean_inc_ref(v_hyp_38_);
lean_inc_ref(v_hyps_47_);
lean_inc_ref(v_00_u03c3s_37_);
v_prf_56_ = l_Lean_mkApp7(v___x_55_, v_00_u03c3s_37_, v_hyps_47_, v_hyp_38_, v_target_48_, v_00_u03c6_39_, v_inst_40_, v_prf_44_);
v___x_57_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_u_41_, v_00_u03c3s_37_, v_hyps_47_, v_hyp_38_);
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 2, v___x_57_);
v_goal_59_ = v___x_50_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v_u_45_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_00_u03c3s_46_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_63_, 3, v_target_48_);
v_goal_59_ = v_reuseFailAlloc_63_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_60_, 0, v_goal_59_);
lean_ctor_set(v___x_60_, 1, v_prf_56_);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v_fst_42_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
v___x_62_ = lean_apply_2(v_toPure_43_, lean_box(0), v___x_61_);
return v___x_62_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__3(lean_object* v___x_65_, lean_object* v___x_66_, lean_object* v___x_67_, lean_object* v___x_68_, lean_object* v___x_69_, lean_object* v_00_u03c3s_70_, lean_object* v_hyp_71_, lean_object* v_00_u03c6_72_, lean_object* v_inst_73_, lean_object* v_u_74_, lean_object* v_toPure_75_, lean_object* v_h_76_, uint8_t v___x_77_, lean_object* v_inst_78_, lean_object* v_toBind_79_, lean_object* v_____x_80_){
_start:
{
lean_object* v_snd_81_; lean_object* v_fst_82_; lean_object* v_fst_83_; lean_object* v_snd_84_; lean_object* v___f_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v___x_89_; uint8_t v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_snd_81_ = lean_ctor_get(v_____x_80_, 1);
lean_inc(v_snd_81_);
v_fst_82_ = lean_ctor_get(v_____x_80_, 0);
lean_inc(v_fst_82_);
lean_dec_ref(v_____x_80_);
v_fst_83_ = lean_ctor_get(v_snd_81_, 0);
lean_inc(v_fst_83_);
v_snd_84_ = lean_ctor_get(v_snd_81_, 1);
lean_inc(v_snd_84_);
lean_dec(v_snd_81_);
v___f_85_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2), 14, 13);
lean_closure_set(v___f_85_, 0, v_fst_83_);
lean_closure_set(v___f_85_, 1, v___x_65_);
lean_closure_set(v___f_85_, 2, v___x_66_);
lean_closure_set(v___f_85_, 3, v___x_67_);
lean_closure_set(v___f_85_, 4, v___x_68_);
lean_closure_set(v___f_85_, 5, v___x_69_);
lean_closure_set(v___f_85_, 6, v_00_u03c3s_70_);
lean_closure_set(v___f_85_, 7, v_hyp_71_);
lean_closure_set(v___f_85_, 8, v_00_u03c6_72_);
lean_closure_set(v___f_85_, 9, v_inst_73_);
lean_closure_set(v___f_85_, 10, v_u_74_);
lean_closure_set(v___f_85_, 11, v_fst_82_);
lean_closure_set(v___f_85_, 12, v_toPure_75_);
v___x_86_ = lean_unsigned_to_nat(1u);
v___x_87_ = lean_mk_empty_array_with_capacity(v___x_86_);
v___x_88_ = lean_array_push(v___x_87_, v_h_76_);
v___x_89_ = 1;
v___x_90_ = 1;
v___x_91_ = lean_box(v___x_77_);
v___x_92_ = lean_box(v___x_89_);
v___x_93_ = lean_box(v___x_77_);
v___x_94_ = lean_box(v___x_89_);
v___x_95_ = lean_box(v___x_90_);
v___x_96_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_96_, 0, v___x_88_);
lean_closure_set(v___x_96_, 1, v_snd_84_);
lean_closure_set(v___x_96_, 2, v___x_91_);
lean_closure_set(v___x_96_, 3, v___x_92_);
lean_closure_set(v___x_96_, 4, v___x_93_);
lean_closure_set(v___x_96_, 5, v___x_94_);
lean_closure_set(v___x_96_, 6, v___x_95_);
v___x_97_ = lean_apply_2(v_inst_78_, lean_box(0), v___x_96_);
v___x_98_ = lean_apply_4(v_toBind_79_, lean_box(0), lean_box(0), v___x_97_, v___f_85_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__3___boxed(lean_object* v___x_99_, lean_object* v___x_100_, lean_object* v___x_101_, lean_object* v___x_102_, lean_object* v___x_103_, lean_object* v_00_u03c3s_104_, lean_object* v_hyp_105_, lean_object* v_00_u03c6_106_, lean_object* v_inst_107_, lean_object* v_u_108_, lean_object* v_toPure_109_, lean_object* v_h_110_, lean_object* v___x_111_, lean_object* v_inst_112_, lean_object* v_toBind_113_, lean_object* v_____x_114_){
_start:
{
uint8_t v___x_492__boxed_115_; lean_object* v_res_116_; 
v___x_492__boxed_115_ = lean_unbox(v___x_111_);
v_res_116_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__3(v___x_99_, v___x_100_, v___x_101_, v___x_102_, v___x_103_, v_00_u03c3s_104_, v_hyp_105_, v_00_u03c6_106_, v_inst_107_, v_u_108_, v_toPure_109_, v_h_110_, v___x_492__boxed_115_, v_inst_112_, v_toBind_113_, v_____x_114_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__4(lean_object* v_k_117_, lean_object* v_00_u03c6_118_, lean_object* v_h_119_, lean_object* v_toBind_120_, lean_object* v___f_121_, lean_object* v_____r_122_){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_123_ = lean_apply_2(v_k_117_, v_00_u03c6_118_, v_h_119_);
v___x_124_ = lean_apply_4(v_toBind_120_, lean_box(0), lean_box(0), v___x_123_, v___f_121_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__5(lean_object* v_00_u03c6_125_, lean_object* v___x_126_, lean_object* v___x_127_, lean_object* v___x_128_, lean_object* v___x_129_, lean_object* v___x_130_, lean_object* v_00_u03c3s_131_, lean_object* v_hyp_132_, lean_object* v_inst_133_, lean_object* v_u_134_, lean_object* v_toPure_135_, lean_object* v_h_136_, lean_object* v_inst_137_, lean_object* v_toBind_138_, lean_object* v_k_139_, lean_object* v_snd_140_, lean_object* v_____do__lift_141_){
_start:
{
lean_object* v___x_142_; uint8_t v___x_143_; lean_object* v___x_144_; lean_object* v___f_145_; lean_object* v___f_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
lean_inc_ref_n(v_00_u03c6_125_, 2);
v___x_142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_142_, 0, v_00_u03c6_125_);
v___x_143_ = 0;
v___x_144_ = lean_box(v___x_143_);
lean_inc_n(v_toBind_138_, 2);
lean_inc(v_inst_137_);
lean_inc_ref_n(v_h_136_, 2);
v___f_145_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__3___boxed), 16, 15);
lean_closure_set(v___f_145_, 0, v___x_126_);
lean_closure_set(v___f_145_, 1, v___x_127_);
lean_closure_set(v___f_145_, 2, v___x_128_);
lean_closure_set(v___f_145_, 3, v___x_129_);
lean_closure_set(v___f_145_, 4, v___x_130_);
lean_closure_set(v___f_145_, 5, v_00_u03c3s_131_);
lean_closure_set(v___f_145_, 6, v_hyp_132_);
lean_closure_set(v___f_145_, 7, v_00_u03c6_125_);
lean_closure_set(v___f_145_, 8, v_inst_133_);
lean_closure_set(v___f_145_, 9, v_u_134_);
lean_closure_set(v___f_145_, 10, v_toPure_135_);
lean_closure_set(v___f_145_, 11, v_h_136_);
lean_closure_set(v___f_145_, 12, v___x_144_);
lean_closure_set(v___f_145_, 13, v_inst_137_);
lean_closure_set(v___f_145_, 14, v_toBind_138_);
v___f_146_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__4), 6, 5);
lean_closure_set(v___f_146_, 0, v_k_139_);
lean_closure_set(v___f_146_, 1, v_00_u03c6_125_);
lean_closure_set(v___f_146_, 2, v_h_136_);
lean_closure_set(v___f_146_, 3, v_toBind_138_);
lean_closure_set(v___f_146_, 4, v___f_145_);
v___x_147_ = lean_box(v___x_143_);
v___x_148_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo___boxed), 10, 5);
lean_closure_set(v___x_148_, 0, v_snd_140_);
lean_closure_set(v___x_148_, 1, v_____do__lift_141_);
lean_closure_set(v___x_148_, 2, v_h_136_);
lean_closure_set(v___x_148_, 3, v___x_142_);
lean_closure_set(v___x_148_, 4, v___x_147_);
v___x_149_ = lean_apply_2(v_inst_137_, lean_box(0), v___x_148_);
v___x_150_ = lean_apply_4(v_toBind_138_, lean_box(0), lean_box(0), v___x_149_, v___f_146_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__5___boxed(lean_object** _args){
lean_object* v_00_u03c6_151_ = _args[0];
lean_object* v___x_152_ = _args[1];
lean_object* v___x_153_ = _args[2];
lean_object* v___x_154_ = _args[3];
lean_object* v___x_155_ = _args[4];
lean_object* v___x_156_ = _args[5];
lean_object* v_00_u03c3s_157_ = _args[6];
lean_object* v_hyp_158_ = _args[7];
lean_object* v_inst_159_ = _args[8];
lean_object* v_u_160_ = _args[9];
lean_object* v_toPure_161_ = _args[10];
lean_object* v_h_162_ = _args[11];
lean_object* v_inst_163_ = _args[12];
lean_object* v_toBind_164_ = _args[13];
lean_object* v_k_165_ = _args[14];
lean_object* v_snd_166_ = _args[15];
lean_object* v_____do__lift_167_ = _args[16];
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__5(v_00_u03c6_151_, v___x_152_, v___x_153_, v___x_154_, v___x_155_, v___x_156_, v_00_u03c3s_157_, v_hyp_158_, v_inst_159_, v_u_160_, v_toPure_161_, v_h_162_, v_inst_163_, v_toBind_164_, v_k_165_, v_snd_166_, v_____do__lift_167_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__6(lean_object* v_00_u03c6_169_, lean_object* v___x_170_, lean_object* v___x_171_, lean_object* v___x_172_, lean_object* v___x_173_, lean_object* v___x_174_, lean_object* v_00_u03c3s_175_, lean_object* v_hyp_176_, lean_object* v_inst_177_, lean_object* v_u_178_, lean_object* v_toPure_179_, lean_object* v_inst_180_, lean_object* v_toBind_181_, lean_object* v_k_182_, lean_object* v_snd_183_, lean_object* v___f_184_, lean_object* v_h_185_){
_start:
{
lean_object* v___f_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
lean_inc(v_toBind_181_);
lean_inc(v_inst_180_);
v___f_186_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__5___boxed), 17, 16);
lean_closure_set(v___f_186_, 0, v_00_u03c6_169_);
lean_closure_set(v___f_186_, 1, v___x_170_);
lean_closure_set(v___f_186_, 2, v___x_171_);
lean_closure_set(v___f_186_, 3, v___x_172_);
lean_closure_set(v___f_186_, 4, v___x_173_);
lean_closure_set(v___f_186_, 5, v___x_174_);
lean_closure_set(v___f_186_, 6, v_00_u03c3s_175_);
lean_closure_set(v___f_186_, 7, v_hyp_176_);
lean_closure_set(v___f_186_, 8, v_inst_177_);
lean_closure_set(v___f_186_, 9, v_u_178_);
lean_closure_set(v___f_186_, 10, v_toPure_179_);
lean_closure_set(v___f_186_, 11, v_h_185_);
lean_closure_set(v___f_186_, 12, v_inst_180_);
lean_closure_set(v___f_186_, 13, v_toBind_181_);
lean_closure_set(v___f_186_, 14, v_k_182_);
lean_closure_set(v___f_186_, 15, v_snd_183_);
v___x_187_ = lean_apply_2(v_inst_180_, lean_box(0), v___f_184_);
v___x_188_ = lean_apply_4(v_toBind_181_, lean_box(0), lean_box(0), v___x_187_, v___f_186_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_00_u03c6_189_ = _args[0];
lean_object* v___x_190_ = _args[1];
lean_object* v___x_191_ = _args[2];
lean_object* v___x_192_ = _args[3];
lean_object* v___x_193_ = _args[4];
lean_object* v___x_194_ = _args[5];
lean_object* v_00_u03c3s_195_ = _args[6];
lean_object* v_hyp_196_ = _args[7];
lean_object* v_inst_197_ = _args[8];
lean_object* v_u_198_ = _args[9];
lean_object* v_toPure_199_ = _args[10];
lean_object* v_inst_200_ = _args[11];
lean_object* v_toBind_201_ = _args[12];
lean_object* v_k_202_ = _args[13];
lean_object* v_snd_203_ = _args[14];
lean_object* v___f_204_ = _args[15];
lean_object* v_h_205_ = _args[16];
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__6(v_00_u03c6_189_, v___x_190_, v___x_191_, v___x_192_, v___x_193_, v___x_194_, v_00_u03c3s_195_, v_hyp_196_, v_inst_197_, v_u_198_, v_toPure_199_, v_inst_200_, v_toBind_201_, v_k_202_, v_snd_203_, v___f_204_, v_h_205_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__7(lean_object* v_00_u03c6_207_, lean_object* v___x_208_, lean_object* v___x_209_, lean_object* v___x_210_, lean_object* v___x_211_, lean_object* v___x_212_, lean_object* v_00_u03c3s_213_, lean_object* v_hyp_214_, lean_object* v_inst_215_, lean_object* v_u_216_, lean_object* v_toPure_217_, lean_object* v_inst_218_, lean_object* v_toBind_219_, lean_object* v_k_220_, lean_object* v___f_221_, lean_object* v_inst_222_, lean_object* v_inst_223_, lean_object* v_____x_224_){
_start:
{
lean_object* v_fst_225_; lean_object* v_snd_226_; lean_object* v___f_227_; lean_object* v___x_228_; 
v_fst_225_ = lean_ctor_get(v_____x_224_, 0);
lean_inc(v_fst_225_);
v_snd_226_ = lean_ctor_get(v_____x_224_, 1);
lean_inc(v_snd_226_);
lean_dec_ref(v_____x_224_);
lean_inc_ref(v_00_u03c6_207_);
v___f_227_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__6___boxed), 17, 16);
lean_closure_set(v___f_227_, 0, v_00_u03c6_207_);
lean_closure_set(v___f_227_, 1, v___x_208_);
lean_closure_set(v___f_227_, 2, v___x_209_);
lean_closure_set(v___f_227_, 3, v___x_210_);
lean_closure_set(v___f_227_, 4, v___x_211_);
lean_closure_set(v___f_227_, 5, v___x_212_);
lean_closure_set(v___f_227_, 6, v_00_u03c3s_213_);
lean_closure_set(v___f_227_, 7, v_hyp_214_);
lean_closure_set(v___f_227_, 8, v_inst_215_);
lean_closure_set(v___f_227_, 9, v_u_216_);
lean_closure_set(v___f_227_, 10, v_toPure_217_);
lean_closure_set(v___f_227_, 11, v_inst_218_);
lean_closure_set(v___f_227_, 12, v_toBind_219_);
lean_closure_set(v___f_227_, 13, v_k_220_);
lean_closure_set(v___f_227_, 14, v_snd_226_);
lean_closure_set(v___f_227_, 15, v___f_221_);
v___x_228_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_222_, v_inst_223_, v_fst_225_, v_00_u03c6_207_, v___f_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__7___boxed(lean_object** _args){
lean_object* v_00_u03c6_229_ = _args[0];
lean_object* v___x_230_ = _args[1];
lean_object* v___x_231_ = _args[2];
lean_object* v___x_232_ = _args[3];
lean_object* v___x_233_ = _args[4];
lean_object* v___x_234_ = _args[5];
lean_object* v_00_u03c3s_235_ = _args[6];
lean_object* v_hyp_236_ = _args[7];
lean_object* v_inst_237_ = _args[8];
lean_object* v_u_238_ = _args[9];
lean_object* v_toPure_239_ = _args[10];
lean_object* v_inst_240_ = _args[11];
lean_object* v_toBind_241_ = _args[12];
lean_object* v_k_242_ = _args[13];
lean_object* v___f_243_ = _args[14];
lean_object* v_inst_244_ = _args[15];
lean_object* v_inst_245_ = _args[16];
lean_object* v_____x_246_ = _args[17];
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__7(v_00_u03c6_229_, v___x_230_, v___x_231_, v___x_232_, v___x_233_, v___x_234_, v_00_u03c3s_235_, v_hyp_236_, v_inst_237_, v_u_238_, v_toPure_239_, v_inst_240_, v_toBind_241_, v_k_242_, v___f_243_, v_inst_244_, v_inst_245_, v_____x_246_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__8(lean_object* v_00_u03c6_248_, lean_object* v___x_249_, lean_object* v___x_250_, lean_object* v___x_251_, lean_object* v___x_252_, lean_object* v___x_253_, lean_object* v_00_u03c3s_254_, lean_object* v_hyp_255_, lean_object* v_u_256_, lean_object* v_toPure_257_, lean_object* v_inst_258_, lean_object* v_toBind_259_, lean_object* v_k_260_, lean_object* v___f_261_, lean_object* v_inst_262_, lean_object* v_inst_263_, lean_object* v___f_264_, lean_object* v_inst_265_){
_start:
{
lean_object* v___f_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
lean_inc(v_toBind_259_);
lean_inc(v_inst_258_);
v___f_266_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__7___boxed), 18, 17);
lean_closure_set(v___f_266_, 0, v_00_u03c6_248_);
lean_closure_set(v___f_266_, 1, v___x_249_);
lean_closure_set(v___f_266_, 2, v___x_250_);
lean_closure_set(v___f_266_, 3, v___x_251_);
lean_closure_set(v___f_266_, 4, v___x_252_);
lean_closure_set(v___f_266_, 5, v___x_253_);
lean_closure_set(v___f_266_, 6, v_00_u03c3s_254_);
lean_closure_set(v___f_266_, 7, v_hyp_255_);
lean_closure_set(v___f_266_, 8, v_inst_265_);
lean_closure_set(v___f_266_, 9, v_u_256_);
lean_closure_set(v___f_266_, 10, v_toPure_257_);
lean_closure_set(v___f_266_, 11, v_inst_258_);
lean_closure_set(v___f_266_, 12, v_toBind_259_);
lean_closure_set(v___f_266_, 13, v_k_260_);
lean_closure_set(v___f_266_, 14, v___f_261_);
lean_closure_set(v___f_266_, 15, v_inst_262_);
lean_closure_set(v___f_266_, 16, v_inst_263_);
v___x_267_ = lean_apply_2(v_inst_258_, lean_box(0), v___f_264_);
v___x_268_ = lean_apply_4(v_toBind_259_, lean_box(0), lean_box(0), v___x_267_, v___f_266_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__8___boxed(lean_object** _args){
lean_object* v_00_u03c6_269_ = _args[0];
lean_object* v___x_270_ = _args[1];
lean_object* v___x_271_ = _args[2];
lean_object* v___x_272_ = _args[3];
lean_object* v___x_273_ = _args[4];
lean_object* v___x_274_ = _args[5];
lean_object* v_00_u03c3s_275_ = _args[6];
lean_object* v_hyp_276_ = _args[7];
lean_object* v_u_277_ = _args[8];
lean_object* v_toPure_278_ = _args[9];
lean_object* v_inst_279_ = _args[10];
lean_object* v_toBind_280_ = _args[11];
lean_object* v_k_281_ = _args[12];
lean_object* v___f_282_ = _args[13];
lean_object* v_inst_283_ = _args[14];
lean_object* v_inst_284_ = _args[15];
lean_object* v___f_285_ = _args[16];
lean_object* v_inst_286_ = _args[17];
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__8(v_00_u03c6_269_, v___x_270_, v___x_271_, v___x_272_, v___x_273_, v___x_274_, v_00_u03c3s_275_, v_hyp_276_, v_u_277_, v_toPure_278_, v_inst_279_, v_toBind_280_, v_k_281_, v___f_282_, v_inst_283_, v_inst_284_, v___f_285_, v_inst_286_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9(lean_object* v_u_299_, lean_object* v_00_u03c3s_300_, lean_object* v_hyp_301_, lean_object* v_toPure_302_, lean_object* v_inst_303_, lean_object* v_toBind_304_, lean_object* v_k_305_, lean_object* v___f_306_, lean_object* v_inst_307_, lean_object* v_inst_308_, lean_object* v___f_309_, lean_object* v_00_u03c6_310_){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___f_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_311_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0));
v___x_312_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1));
v___x_313_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2));
v___x_314_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3));
v___x_315_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5));
v___x_316_ = lean_box(0);
lean_inc(v_u_299_);
v___x_317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_317_, 0, v_u_299_);
lean_ctor_set(v___x_317_, 1, v___x_316_);
lean_inc(v_toBind_304_);
lean_inc(v_inst_303_);
lean_inc_ref(v_hyp_301_);
lean_inc_ref(v_00_u03c3s_300_);
lean_inc_ref(v___x_317_);
lean_inc_ref(v_00_u03c6_310_);
v___f_318_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__8___boxed), 18, 17);
lean_closure_set(v___f_318_, 0, v_00_u03c6_310_);
lean_closure_set(v___f_318_, 1, v___x_311_);
lean_closure_set(v___f_318_, 2, v___x_312_);
lean_closure_set(v___f_318_, 3, v___x_313_);
lean_closure_set(v___f_318_, 4, v___x_314_);
lean_closure_set(v___f_318_, 5, v___x_317_);
lean_closure_set(v___f_318_, 6, v_00_u03c3s_300_);
lean_closure_set(v___f_318_, 7, v_hyp_301_);
lean_closure_set(v___f_318_, 8, v_u_299_);
lean_closure_set(v___f_318_, 9, v_toPure_302_);
lean_closure_set(v___f_318_, 10, v_inst_303_);
lean_closure_set(v___f_318_, 11, v_toBind_304_);
lean_closure_set(v___f_318_, 12, v_k_305_);
lean_closure_set(v___f_318_, 13, v___f_306_);
lean_closure_set(v___f_318_, 14, v_inst_307_);
lean_closure_set(v___f_318_, 15, v_inst_308_);
lean_closure_set(v___f_318_, 16, v___f_309_);
v___x_319_ = l_Lean_mkConst(v___x_315_, v___x_317_);
v___x_320_ = l_Lean_mkApp3(v___x_319_, v_00_u03c3s_300_, v_hyp_301_, v_00_u03c6_310_);
v___x_321_ = lean_box(0);
v___x_322_ = lean_alloc_closure((void*)(l_Lean_Meta_synthInstance___boxed), 7, 2);
lean_closure_set(v___x_322_, 0, v___x_320_);
lean_closure_set(v___x_322_, 1, v___x_321_);
v___x_323_ = lean_apply_2(v_inst_303_, lean_box(0), v___x_322_);
v___x_324_ = lean_apply_4(v_toBind_304_, lean_box(0), lean_box(0), v___x_323_, v___f_318_);
return v___x_324_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__0(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = lean_box(0);
v___x_326_ = l_Lean_mkSort(v___x_325_);
return v___x_326_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__0, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__0_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__0);
v___x_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_328_, 0, v___x_327_);
return v___x_328_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2(void){
_start:
{
lean_object* v___x_329_; uint8_t v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_329_ = lean_box(0);
v___x_330_ = 0;
v___x_331_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1);
v___x_332_ = lean_box(v___x_330_);
v___x_333_ = lean_alloc_closure((void*)(l_Lean_Meta_mkFreshExprMVar___boxed), 8, 3);
lean_closure_set(v___x_333_, 0, v___x_331_);
lean_closure_set(v___x_333_, 1, v___x_332_);
lean_closure_set(v___x_333_, 2, v___x_329_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10(lean_object* v_00_u03c3s_334_, lean_object* v_hyp_335_, lean_object* v_toPure_336_, lean_object* v_inst_337_, lean_object* v_toBind_338_, lean_object* v_k_339_, lean_object* v___f_340_, lean_object* v_inst_341_, lean_object* v_inst_342_, lean_object* v___f_343_, lean_object* v_u_344_){
_start:
{
lean_object* v___f_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
lean_inc(v_toBind_338_);
lean_inc(v_inst_337_);
v___f_345_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9), 12, 11);
lean_closure_set(v___f_345_, 0, v_u_344_);
lean_closure_set(v___f_345_, 1, v_00_u03c3s_334_);
lean_closure_set(v___f_345_, 2, v_hyp_335_);
lean_closure_set(v___f_345_, 3, v_toPure_336_);
lean_closure_set(v___f_345_, 4, v_inst_337_);
lean_closure_set(v___f_345_, 5, v_toBind_338_);
lean_closure_set(v___f_345_, 6, v_k_339_);
lean_closure_set(v___f_345_, 7, v___f_340_);
lean_closure_set(v___f_345_, 8, v_inst_341_);
lean_closure_set(v___f_345_, 9, v_inst_342_);
lean_closure_set(v___f_345_, 10, v___f_343_);
v___x_346_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2);
v___x_347_ = lean_apply_2(v_inst_337_, lean_box(0), v___x_346_);
v___x_348_ = lean_apply_4(v_toBind_338_, lean_box(0), lean_box(0), v___x_347_, v___f_345_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg(lean_object* v_inst_351_, lean_object* v_inst_352_, lean_object* v_inst_353_, lean_object* v_00_u03c3s_354_, lean_object* v_hyp_355_, lean_object* v_name_356_, lean_object* v_k_357_){
_start:
{
lean_object* v_toApplicative_358_; lean_object* v_toBind_359_; lean_object* v_toPure_360_; lean_object* v___f_361_; lean_object* v___f_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___f_365_; lean_object* v___x_366_; 
v_toApplicative_358_ = lean_ctor_get(v_inst_351_, 0);
v_toBind_359_ = lean_ctor_get(v_inst_351_, 1);
lean_inc_n(v_toBind_359_, 2);
v_toPure_360_ = lean_ctor_get(v_toApplicative_358_, 1);
lean_inc(v_toPure_360_);
v___f_361_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__0));
v___f_362_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__1___boxed), 6, 1);
lean_closure_set(v___f_362_, 0, v_name_356_);
v___x_363_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___closed__1));
lean_inc(v_inst_353_);
v___x_364_ = lean_apply_2(v_inst_353_, lean_box(0), v___x_363_);
v___f_365_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10), 11, 10);
lean_closure_set(v___f_365_, 0, v_00_u03c3s_354_);
lean_closure_set(v___f_365_, 1, v_hyp_355_);
lean_closure_set(v___f_365_, 2, v_toPure_360_);
lean_closure_set(v___f_365_, 3, v_inst_353_);
lean_closure_set(v___f_365_, 4, v_toBind_359_);
lean_closure_set(v___f_365_, 5, v_k_357_);
lean_closure_set(v___f_365_, 6, v___f_361_);
lean_closure_set(v___f_365_, 7, v_inst_352_);
lean_closure_set(v___f_365_, 8, v_inst_351_);
lean_closure_set(v___f_365_, 9, v___f_362_);
v___x_366_ = lean_apply_4(v_toBind_359_, lean_box(0), lean_box(0), v___x_364_, v___f_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore(lean_object* v_m_367_, lean_object* v_00_u03b1_368_, lean_object* v_inst_369_, lean_object* v_inst_370_, lean_object* v_inst_371_, lean_object* v_00_u03c3s_372_, lean_object* v_hyp_373_, lean_object* v_name_374_, lean_object* v_k_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg(v_inst_369_, v_inst_370_, v_inst_371_, v_00_u03c3s_372_, v_hyp_373_, v_name_374_, v_k_375_);
return v___x_376_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = lean_box(0);
v___x_378_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_379_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set(v___x_379_, 1, v___x_377_);
return v___x_379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg(){
_start:
{
lean_object* v___x_381_; uint8_t v_tag_382_; 
v___x_381_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___closed__0);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg___boxed(lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg();
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
return v_res_384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0(lean_object* v_00_u03b1_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___boxed(lean_object* v_00_u03b1_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0(v_00_u03b1_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___lam__0(lean_object* v_x_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
lean_object* v___x_418_; 
lean_inc(v___y_412_);
lean_inc_ref(v___y_411_);
lean_inc(v___y_410_);
lean_inc_ref(v___y_409_);
v___x_418_ = lean_apply_9(v_x_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_418_);
lean_dec_ref(v___x_418_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___lam__0___boxed(lean_object* v_x_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_){
_start:
{
lean_object* v_res_429_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___lam__0(v_x_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
return v_res_429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg(lean_object* v_mvarId_430_, lean_object* v_x_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_){
_start:
{
lean_object* v___f_441_; lean_object* v___y_442_; uint8_t v___y_443_; 
lean_inc(v___y_435_);
lean_inc_ref(v___y_434_);
lean_inc(v___y_433_);
lean_inc_ref(v___y_432_);
v___f_441_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_441_, 0, v_x_431_);
lean_closure_set(v___f_441_, 1, v___y_432_);
lean_closure_set(v___f_441_, 2, v___y_433_);
lean_closure_set(v___f_441_, 3, v___y_434_);
lean_closure_set(v___f_441_, 4, v___y_435_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_430_, v___f_441_, v___y_436_, v___y_437_, v___y_438_, v___y_439_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
struct lean_results_1 _res = {v___y_442_, v___y_443_};
return _res;
}
else
{
uint8_t v_tag_444_; 
v_tag_444_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_444_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg___boxed(lean_object* v_mvarId_445_, lean_object* v_x_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v_res_456_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg(v_mvarId_445_, v_x_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
v_res_456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_456_, 0, _res.v0);
}
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3(lean_object* v_00_u03b1_457_, lean_object* v_mvarId_458_, lean_object* v_x_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg(v_mvarId_458_, v_x_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___boxed(lean_object* v_00_u03b1_471_, lean_object* v_mvarId_472_, lean_object* v_x_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v_res_483_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3(v_00_u03b1_471_, v_mvarId_472_, v_x_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
v_res_483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_483_, 0, _res.v0);
}
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
return v_res_483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__0(lean_object* v_a_484_, lean_object* v_snd_485_, lean_object* v_x_486_, lean_object* v_x_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
v___x_497_ = l_Lean_Elab_Tactic_Do_ProofMode_FocusResult_restGoal(v_a_484_, v_snd_485_);
lean_inc_ref(v___x_497_);
v___x_498_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_497_);
v___x_499_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_498_, v___x_499_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v_tag_504_; 
lean_inc(v___y_500_);
v___x_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_497_);
lean_ctor_set(v___x_502_, 1, v___y_500_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___y_500_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_503_, v_tag_504_};
return _res;
}
else
{
uint8_t v_tag_505_; 
lean_dec_ref(v___x_497_);
v_tag_505_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_505_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__0___boxed(lean_object* v_a_506_, lean_object* v_snd_507_, lean_object* v_x_508_, lean_object* v_x_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_res_519_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__0(v_a_506_, v_snd_507_, v_x_508_, v_x_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_);
v_res_519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_519_, 0, _res.v0);
}
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec_ref(v_x_509_);
lean_dec_ref(v_x_508_);
lean_dec_ref(v_a_506_);
return v_res_519_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___lam__0(lean_object* v_k_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v_b_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
lean_object* v___x_531_; 
lean_inc(v___y_529_);
lean_inc_ref(v___y_528_);
lean_inc(v___y_527_);
lean_inc_ref(v___y_526_);
lean_inc(v___y_524_);
lean_inc_ref(v___y_523_);
lean_inc(v___y_522_);
lean_inc_ref(v___y_521_);
v___x_531_ = lean_apply_10(v_k_520_, v_b_525_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_531_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_531_);
lean_dec_ref(v___x_531_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___lam__0___boxed(lean_object* v_k_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v_b_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___lam__0(v_k_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v_b_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg(lean_object* v_name_544_, uint8_t v_bi_545_, lean_object* v_type_546_, lean_object* v_k_547_, uint8_t v_kind_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v___f_558_; lean_object* v___y_559_; uint8_t v___y_560_; 
lean_inc(v___y_552_);
lean_inc_ref(v___y_551_);
lean_inc(v___y_550_);
lean_inc_ref(v___y_549_);
v___f_558_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_558_, 0, v_k_547_);
lean_closure_set(v___f_558_, 1, v___y_549_);
lean_closure_set(v___f_558_, 2, v___y_550_);
lean_closure_set(v___f_558_, 3, v___y_551_);
lean_closure_set(v___f_558_, 4, v___y_552_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_544_, v_bi_545_, v_type_546_, v___f_558_, v_kind_548_, v___y_553_, v___y_554_, v___y_555_, v___y_556_);
v___y_559_ = _res.v0;
v___y_560_ = _res.v1;
}
if (v___y_560_ == 0)
{
struct lean_results_1 _res = {v___y_559_, v___y_560_};
return _res;
}
else
{
uint8_t v_tag_561_; 
v_tag_561_ = 1;
struct lean_results_1 _res = {v___y_559_, v_tag_561_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_name_562_, lean_object* v_bi_563_, lean_object* v_type_564_, lean_object* v_k_565_, lean_object* v_kind_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
uint8_t v_bi_boxed_576_; uint8_t v_kind_boxed_577_; lean_object* v_res_578_; 
v_bi_boxed_576_ = lean_unbox(v_bi_563_);
v_kind_boxed_577_ = lean_unbox(v_kind_566_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg(v_name_562_, v_bi_boxed_576_, v_type_564_, v_k_565_, v_kind_boxed_577_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_);
v_res_578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_578_, 0, _res.v0);
}
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
return v_res_578_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg(lean_object* v_name_579_, lean_object* v_type_580_, lean_object* v_k_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
uint8_t v___x_591_; uint8_t v___x_592_; 
v___x_591_ = 0;
v___x_592_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg(v_name_579_, v___x_591_, v_type_580_, v_k_581_, v___x_592_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg___boxed(lean_object* v_name_595_, lean_object* v_type_596_, lean_object* v_k_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg(v_name_595_, v_type_596_, v_k_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
return v_res_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___lam__0(lean_object* v_a_608_, lean_object* v_snd_609_, lean_object* v_k_610_, lean_object* v___x_611_, lean_object* v___x_612_, lean_object* v___x_613_, lean_object* v___x_614_, lean_object* v___x_615_, lean_object* v_00_u03c3s_616_, lean_object* v_hyp_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_h_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v_lctx_630_; lean_object* v___x_631_; uint8_t v___x_632_; lean_object* v___y_633_; uint8_t v___y_634_; 
v_lctx_630_ = lean_ctor_get(v___y_625_, 2);
lean_inc_ref(v_a_608_);
v___x_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_631_, 0, v_a_608_);
v___x_632_ = 0;
lean_inc_ref(v_h_620_);
lean_inc_ref(v_lctx_630_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addLocalVarInfo(v_snd_609_, v_lctx_630_, v_h_620_, v___x_631_, v___x_632_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v___y_633_ = _res.v0;
v___y_634_ = _res.v1;
}
if (v___y_634_ == 0)
{
lean_object* v___x_635_; 
lean_dec(v___y_633_);
lean_inc(v___y_628_);
lean_inc_ref(v___y_627_);
lean_inc(v___y_626_);
lean_inc_ref(v___y_625_);
lean_inc(v___y_624_);
lean_inc_ref(v___y_623_);
lean_inc(v___y_622_);
lean_inc_ref(v___y_621_);
lean_inc_ref(v_h_620_);
lean_inc_ref(v_a_608_);
v___x_635_ = lean_apply_11(v_k_610_, v_a_608_, v_h_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, lean_box(0));
if (lean_ptr_tag(v___x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v_snd_637_; lean_object* v_fst_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_680_; 
v_a_636_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_a_636_);
lean_dec_ref_known(v___x_635_, 1);
v_snd_637_ = lean_ctor_get(v_a_636_, 1);
v_fst_638_ = lean_ctor_get(v_a_636_, 0);
v_isSharedCheck_680_ = !lean_is_exclusive(v_a_636_);
if (v_isSharedCheck_680_ == 0)
{
v___x_640_ = v_a_636_;
v_isShared_641_ = v_isSharedCheck_680_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_snd_637_);
lean_inc(v_fst_638_);
lean_dec(v_a_636_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_680_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v_fst_642_; lean_object* v_snd_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_679_; 
v_fst_642_ = lean_ctor_get(v_snd_637_, 0);
v_snd_643_ = lean_ctor_get(v_snd_637_, 1);
v_isSharedCheck_679_ = !lean_is_exclusive(v_snd_637_);
if (v_isSharedCheck_679_ == 0)
{
v___x_645_ = v_snd_637_;
v_isShared_646_ = v_isSharedCheck_679_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_snd_643_);
lean_inc(v_fst_642_);
lean_dec(v_snd_637_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_679_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; uint8_t v___x_650_; uint8_t v___x_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v___x_647_ = lean_unsigned_to_nat(1u);
v___x_648_ = lean_mk_empty_array_with_capacity(v___x_647_);
v___x_649_ = lean_array_push(v___x_648_, v_h_620_);
v___x_650_ = 1;
v___x_651_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_649_, v_snd_643_, v___x_632_, v___x_650_, v___x_632_, v___x_650_, v___x_651_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
lean_dec_ref(v___x_649_);
if (v___y_653_ == 0)
{
lean_object* v_u_654_; lean_object* v_00_u03c3s_655_; lean_object* v_hyps_656_; lean_object* v_target_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_677_; 
v_u_654_ = lean_ctor_get(v_fst_642_, 0);
v_00_u03c3s_655_ = lean_ctor_get(v_fst_642_, 1);
v_hyps_656_ = lean_ctor_get(v_fst_642_, 2);
v_target_657_ = lean_ctor_get(v_fst_642_, 3);
v_isSharedCheck_677_ = !lean_is_exclusive(v_fst_642_);
if (v_isSharedCheck_677_ == 0)
{
v___x_659_ = v_fst_642_;
v_isShared_660_ = v_isSharedCheck_677_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_target_657_);
lean_inc(v_hyps_656_);
lean_inc(v_00_u03c3s_655_);
lean_inc(v_u_654_);
lean_dec(v_fst_642_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_677_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v_prf_665_; lean_object* v___x_666_; lean_object* v_goal_668_; 
v___x_661_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0));
v___x_662_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__1));
v___x_663_ = l_Lean_Name_mkStr6(v___x_611_, v___x_612_, v___x_613_, v___x_614_, v___x_661_, v___x_662_);
v___x_664_ = l_Lean_mkConst(v___x_663_, v___x_615_);
lean_inc_ref(v_target_657_);
lean_inc_ref(v_hyp_617_);
lean_inc_ref(v_hyps_656_);
lean_inc_ref(v_00_u03c3s_616_);
v_prf_665_ = l_Lean_mkApp7(v___x_664_, v_00_u03c3s_616_, v_hyps_656_, v_hyp_617_, v_target_657_, v_a_608_, v_a_618_, v___y_652_);
v___x_666_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_a_619_, v_00_u03c3s_616_, v_hyps_656_, v_hyp_617_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 2, v___x_666_);
v_goal_668_ = v___x_659_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_u_654_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_00_u03c3s_655_);
lean_ctor_set(v_reuseFailAlloc_676_, 2, v___x_666_);
lean_ctor_set(v_reuseFailAlloc_676_, 3, v_target_657_);
v_goal_668_ = v_reuseFailAlloc_676_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_670_; 
if (v_isShared_646_ == 0)
{
lean_ctor_set(v___x_645_, 1, v_prf_665_);
lean_ctor_set(v___x_645_, 0, v_goal_668_);
v___x_670_ = v___x_645_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_goal_668_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_prf_665_);
v___x_670_ = v_reuseFailAlloc_675_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
lean_object* v___x_672_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 1, v___x_670_);
v___x_672_ = v___x_640_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_fst_638_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___x_670_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
uint8_t v_tag_673_; 
v_tag_673_ = 0;
struct lean_results_1 _res = {v___x_672_, v_tag_673_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_678_; 
lean_del_object(v___x_645_);
lean_dec(v_fst_642_);
lean_del_object(v___x_640_);
lean_dec(v_fst_638_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec_ref(v_hyp_617_);
lean_dec_ref(v_00_u03c3s_616_);
lean_dec(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v___x_611_);
lean_dec_ref(v_a_608_);
v_tag_678_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_678_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_h_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec_ref(v_hyp_617_);
lean_dec_ref(v_00_u03c3s_616_);
lean_dec(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v___x_611_);
lean_dec_ref(v_a_608_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_635_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_635_);
lean_dec_ref(v___x_635_);
return _res;
}
}
else
{
uint8_t v_tag_681_; 
lean_dec_ref(v_h_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec_ref(v_hyp_617_);
lean_dec_ref(v_00_u03c3s_616_);
lean_dec(v___x_615_);
lean_dec_ref(v___x_614_);
lean_dec_ref(v___x_613_);
lean_dec_ref(v___x_612_);
lean_dec_ref(v___x_611_);
lean_dec_ref(v_k_610_);
lean_dec_ref(v_a_608_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___y_633_, v_tag_681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_a_682_ = _args[0];
lean_object* v_snd_683_ = _args[1];
lean_object* v_k_684_ = _args[2];
lean_object* v___x_685_ = _args[3];
lean_object* v___x_686_ = _args[4];
lean_object* v___x_687_ = _args[5];
lean_object* v___x_688_ = _args[6];
lean_object* v___x_689_ = _args[7];
lean_object* v_00_u03c3s_690_ = _args[8];
lean_object* v_hyp_691_ = _args[9];
lean_object* v_a_692_ = _args[10];
lean_object* v_a_693_ = _args[11];
lean_object* v_h_694_ = _args[12];
lean_object* v___y_695_ = _args[13];
lean_object* v___y_696_ = _args[14];
lean_object* v___y_697_ = _args[15];
lean_object* v___y_698_ = _args[16];
lean_object* v___y_699_ = _args[17];
lean_object* v___y_700_ = _args[18];
lean_object* v___y_701_ = _args[19];
lean_object* v___y_702_ = _args[20];
lean_object* v___y_703_ = _args[21];
_start:
{
lean_object* v_res_704_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___lam__0(v_a_682_, v_snd_683_, v_k_684_, v___x_685_, v___x_686_, v___x_687_, v___x_688_, v___x_689_, v_00_u03c3s_690_, v_hyp_691_, v_a_692_, v_a_693_, v_h_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
v_res_704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_704_, 0, _res.v0);
}
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
return v_res_704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg(lean_object* v_00_u03c3s_705_, lean_object* v_hyp_706_, lean_object* v_name_707_, lean_object* v_k_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_){
_start:
{
lean_object* v___y_718_; uint8_t v___y_719_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_718_ = _res.v0;
v___y_719_ = _res.v1;
}
if (v___y_719_ == 0)
{
lean_object* v___x_720_; uint8_t v___x_721_; lean_object* v___x_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v___x_720_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1);
v___x_721_ = 0;
v___x_722_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_720_, v___x_721_, v___x_722_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___y_735_; uint8_t v___y_736_; 
v___x_725_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0));
v___x_726_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1));
v___x_727_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2));
v___x_728_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3));
v___x_729_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5));
v___x_730_ = lean_box(0);
lean_inc(v___y_718_);
v___x_731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_731_, 0, v___y_718_);
lean_ctor_set(v___x_731_, 1, v___x_730_);
lean_inc_ref(v___x_731_);
v___x_732_ = l_Lean_mkConst(v___x_729_, v___x_731_);
lean_inc(v___y_723_);
lean_inc_ref(v_hyp_706_);
lean_inc_ref(v_00_u03c3s_705_);
v___x_733_ = l_Lean_mkApp3(v___x_732_, v_00_u03c3s_705_, v_hyp_706_, v___y_723_);
v___x_734_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_733_, v___x_734_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_735_ = _res.v0;
v___y_736_ = _res.v1;
}
if (v___y_736_ == 0)
{
lean_object* v___y_737_; uint8_t v___y_738_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_getFreshHypName(v_name_707_, v___y_715_, v___y_716_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
lean_object* v_fst_739_; lean_object* v_snd_740_; lean_object* v___f_741_; 
v_fst_739_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_fst_739_);
v_snd_740_ = lean_ctor_get(v___y_737_, 1);
lean_inc(v_snd_740_);
lean_dec(v___y_737_);
lean_inc(v___y_723_);
v___f_741_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___lam__0___boxed), 22, 12);
lean_closure_set(v___f_741_, 0, v___y_723_);
lean_closure_set(v___f_741_, 1, v_snd_740_);
lean_closure_set(v___f_741_, 2, v_k_708_);
lean_closure_set(v___f_741_, 3, v___x_725_);
lean_closure_set(v___f_741_, 4, v___x_726_);
lean_closure_set(v___f_741_, 5, v___x_727_);
lean_closure_set(v___f_741_, 6, v___x_728_);
lean_closure_set(v___f_741_, 7, v___x_731_);
lean_closure_set(v___f_741_, 8, v_00_u03c3s_705_);
lean_closure_set(v___f_741_, 9, v_hyp_706_);
lean_closure_set(v___f_741_, 10, v___y_735_);
lean_closure_set(v___f_741_, 11, v___y_718_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg(v_fst_739_, v___y_723_, v___f_741_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
}
else
{
uint8_t v_tag_744_; 
lean_dec(v___y_735_);
lean_dec_ref_known(v___x_731_, 2);
lean_dec(v___y_723_);
lean_dec(v___y_718_);
lean_dec_ref(v_k_708_);
lean_dec_ref(v_hyp_706_);
lean_dec_ref(v_00_u03c3s_705_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_737_, v_tag_744_};
return _res;
}
}
else
{
uint8_t v_tag_745_; 
lean_dec_ref_known(v___x_731_, 2);
lean_dec(v___y_723_);
lean_dec(v___y_718_);
lean_dec_ref(v_k_708_);
lean_dec(v_name_707_);
lean_dec_ref(v_hyp_706_);
lean_dec_ref(v_00_u03c3s_705_);
v_tag_745_ = 1;
struct lean_results_1 _res = {v___y_735_, v_tag_745_};
return _res;
}
}
else
{
uint8_t v_tag_746_; 
lean_dec(v___y_718_);
lean_dec_ref(v_k_708_);
lean_dec(v_name_707_);
lean_dec_ref(v_hyp_706_);
lean_dec_ref(v_00_u03c3s_705_);
v_tag_746_ = 1;
struct lean_results_1 _res = {v___y_723_, v_tag_746_};
return _res;
}
}
else
{
uint8_t v_tag_747_; 
lean_dec_ref(v_k_708_);
lean_dec(v_name_707_);
lean_dec_ref(v_hyp_706_);
lean_dec_ref(v_00_u03c3s_705_);
v_tag_747_ = 1;
struct lean_results_1 _res = {v___y_718_, v_tag_747_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg___boxed(lean_object* v_00_u03c3s_748_, lean_object* v_hyp_749_, lean_object* v_name_750_, lean_object* v_k_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg(v_00_u03c3s_748_, v_hyp_749_, v_name_750_, v_k_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7_spec__8___redArg(lean_object* v_x_762_, lean_object* v_x_763_, lean_object* v_x_764_, lean_object* v_x_765_){
_start:
{
lean_object* v_ks_766_; lean_object* v_vs_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_791_; 
v_ks_766_ = lean_ctor_get(v_x_762_, 0);
v_vs_767_ = lean_ctor_get(v_x_762_, 1);
v_isSharedCheck_791_ = !lean_is_exclusive(v_x_762_);
if (v_isSharedCheck_791_ == 0)
{
v___x_769_ = v_x_762_;
v_isShared_770_ = v_isSharedCheck_791_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_vs_767_);
lean_inc(v_ks_766_);
lean_dec(v_x_762_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_791_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_771_ = lean_array_get_size(v_ks_766_);
v___x_772_ = lean_nat_dec_lt(v_x_763_, v___x_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
lean_dec(v_x_763_);
v___x_773_ = lean_array_push(v_ks_766_, v_x_764_);
v___x_774_ = lean_array_push(v_vs_767_, v_x_765_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 1, v___x_774_);
lean_ctor_set(v___x_769_, 0, v___x_773_);
v___x_776_ = v___x_769_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v___x_774_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
else
{
lean_object* v_k_x27_778_; uint8_t v___x_779_; 
v_k_x27_778_ = lean_array_fget_borrowed(v_ks_766_, v_x_763_);
v___x_779_ = l_Lean_instBEqMVarId_beq(v_x_764_, v_k_x27_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_781_; 
if (v_isShared_770_ == 0)
{
v___x_781_ = v___x_769_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_ks_766_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_vs_767_);
v___x_781_ = v_reuseFailAlloc_785_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = lean_unsigned_to_nat(1u);
v___x_783_ = lean_nat_add(v_x_763_, v___x_782_);
lean_dec(v_x_763_);
v_x_762_ = v___x_781_;
v_x_763_ = v___x_783_;
goto _start;
}
}
else
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_789_; 
v___x_786_ = lean_array_fset(v_ks_766_, v_x_763_, v_x_764_);
v___x_787_ = lean_array_fset(v_vs_767_, v_x_763_, v_x_765_);
lean_dec(v_x_763_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 1, v___x_787_);
lean_ctor_set(v___x_769_, 0, v___x_786_);
v___x_789_ = v___x_769_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v___x_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7___redArg(lean_object* v_n_792_, lean_object* v_k_793_, lean_object* v_v_794_){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = lean_unsigned_to_nat(0u);
v___x_796_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7_spec__8___redArg(v_n_792_, v___x_795_, v_k_793_, v_v_794_);
return v___x_796_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(lean_object* v_x_798_, size_t v_x_799_, size_t v_x_800_, lean_object* v_x_801_, lean_object* v_x_802_){
_start:
{
if (lean_ptr_tag(v_x_798_) == 0)
{
lean_object* v_es_803_; size_t v___x_804_; size_t v___x_805_; lean_object* v_j_806_; lean_object* v___x_807_; uint8_t v___x_808_; 
v_es_803_ = lean_ctor_get(v_x_798_, 0);
v___x_804_ = ((size_t)31ULL);
v___x_805_ = lean_usize_land(v_x_799_, v___x_804_);
v_j_806_ = lean_usize_to_nat(v___x_805_);
v___x_807_ = lean_array_get_size(v_es_803_);
v___x_808_ = lean_nat_dec_lt(v_j_806_, v___x_807_);
if (v___x_808_ == 0)
{
lean_dec(v_j_806_);
lean_dec(v_x_802_);
lean_dec(v_x_801_);
return v_x_798_;
}
else
{
lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_848_; 
lean_inc_ref(v_es_803_);
v_isSharedCheck_848_ = !lean_is_exclusive(v_x_798_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; 
v_unused_849_ = lean_ctor_get(v_x_798_, 0);
lean_dec(v_unused_849_);
v___x_810_ = v_x_798_;
v_isShared_811_ = v_isSharedCheck_848_;
goto v_resetjp_809_;
}
else
{
lean_dec(v_x_798_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_848_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_xs_812_; lean_object* v_v_813_; lean_object* v___x_814_; lean_object* v_xs_x27_815_; lean_object* v___y_817_; 
v_xs_812_ = lean_ensure_exclusive_array(v_es_803_);
v_v_813_ = lean_array_fget_borrowed(v_xs_812_, v_j_806_);
v___x_814_ = lean_box(0);
v_xs_x27_815_ = lean_array_fset_exclusive_no_dec(v_xs_812_, v_j_806_, v___x_814_);
switch(lean_obj_tag(v_v_813_))
{
case 0:
{
lean_object* v_key_822_; lean_object* v_val_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_833_; 
v_key_822_ = lean_ctor_get(v_v_813_, 0);
v_val_823_ = lean_ctor_get(v_v_813_, 1);
v_isSharedCheck_833_ = !lean_is_exclusive(v_v_813_);
if (v_isSharedCheck_833_ == 0)
{
v___x_825_ = v_v_813_;
v_isShared_826_ = v_isSharedCheck_833_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_val_823_);
lean_inc(v_key_822_);
lean_dec(v_v_813_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_833_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
uint8_t v___x_827_; 
v___x_827_ = l_Lean_instBEqMVarId_beq(v_x_801_, v_key_822_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; lean_object* v___x_829_; 
lean_del_object(v___x_825_);
v___x_828_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_822_, v_val_823_, v_x_801_, v_x_802_);
v___x_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
v___y_817_ = v___x_829_;
goto v___jp_816_;
}
else
{
lean_object* v___x_831_; 
lean_dec(v_val_823_);
lean_dec(v_key_822_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v_x_802_);
lean_ctor_set(v___x_825_, 0, v_x_801_);
v___x_831_ = v___x_825_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_x_801_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_x_802_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
v___y_817_ = v___x_831_;
goto v___jp_816_;
}
}
}
}
case 1:
{
lean_object* v_node_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_846_; 
v_node_834_ = lean_ctor_get(v_v_813_, 0);
v_isSharedCheck_846_ = !lean_is_exclusive(v_v_813_);
if (v_isSharedCheck_846_ == 0)
{
v___x_836_ = v_v_813_;
v_isShared_837_ = v_isSharedCheck_846_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_node_834_);
lean_dec(v_v_813_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_846_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
size_t v___x_838_; size_t v___x_839_; size_t v___x_840_; size_t v___x_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_838_ = ((size_t)5ULL);
v___x_839_ = lean_usize_shift_right(v_x_799_, v___x_838_);
v___x_840_ = ((size_t)1ULL);
v___x_841_ = lean_usize_add(v_x_800_, v___x_840_);
v___x_842_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(v_node_834_, v___x_839_, v___x_841_, v_x_801_, v_x_802_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_842_);
v___x_844_ = v___x_836_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_842_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
v___y_817_ = v___x_844_;
goto v___jp_816_;
}
}
}
case 2:
{
lean_object* v___x_847_; 
v___x_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_847_, 0, v_x_801_);
lean_ctor_set(v___x_847_, 1, v_x_802_);
v___y_817_ = v___x_847_;
goto v___jp_816_;
}
default: LEAN_UNREACHABLE();
}
v___jp_816_:
{
lean_object* v___x_818_; lean_object* v___x_820_; 
v___x_818_ = lean_array_fset(v_xs_x27_815_, v_j_806_, v___y_817_);
lean_dec(v_j_806_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v___x_818_);
v___x_820_ = v___x_810_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v___x_818_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
return v___x_820_;
}
}
}
}
}
else
{
lean_object* v_ks_850_; lean_object* v_vs_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_869_; 
v_ks_850_ = lean_ctor_get(v_x_798_, 0);
v_vs_851_ = lean_ctor_get(v_x_798_, 1);
v_isSharedCheck_869_ = !lean_is_exclusive(v_x_798_);
if (v_isSharedCheck_869_ == 0)
{
v___x_853_ = v_x_798_;
v_isShared_854_ = v_isSharedCheck_869_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_vs_851_);
lean_inc(v_ks_850_);
lean_dec(v_x_798_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_869_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_856_; 
if (v_isShared_854_ == 0)
{
v___x_856_ = v___x_853_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_ks_850_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v_vs_851_);
v___x_856_ = v_reuseFailAlloc_868_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
lean_object* v_newNode_857_; size_t v___x_858_; uint8_t v___x_859_; 
v_newNode_857_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7___redArg(v___x_856_, v_x_801_, v_x_802_);
v___x_858_ = ((size_t)7ULL);
v___x_859_ = lean_usize_dec_le(v___x_858_, v_x_800_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_860_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_857_);
v___x_861_ = lean_unsigned_to_nat(4u);
v___x_862_ = lean_nat_dec_lt(v___x_860_, v___x_861_);
lean_dec(v___x_860_);
if (v___x_862_ == 0)
{
lean_object* v_ks_863_; lean_object* v_vs_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v_ks_863_ = lean_ctor_get(v_newNode_857_, 0);
lean_inc_ref(v_ks_863_);
v_vs_864_ = lean_ctor_get(v_newNode_857_, 1);
lean_inc_ref(v_vs_864_);
lean_dec_ref(v_newNode_857_);
v___x_865_ = lean_unsigned_to_nat(0u);
v___x_866_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___closed__0);
v___x_867_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg(v_x_800_, v_ks_863_, v_vs_864_, v___x_865_, v___x_866_);
lean_dec_ref(v_vs_864_);
lean_dec_ref(v_ks_863_);
return v___x_867_;
}
else
{
return v_newNode_857_;
}
}
else
{
return v_newNode_857_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg(size_t v_depth_870_, lean_object* v_keys_871_, lean_object* v_vals_872_, lean_object* v_i_873_, lean_object* v_entries_874_){
_start:
{
lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_875_ = lean_array_get_size(v_keys_871_);
v___x_876_ = lean_nat_dec_lt(v_i_873_, v___x_875_);
if (v___x_876_ == 0)
{
lean_dec(v_i_873_);
return v_entries_874_;
}
else
{
lean_object* v_k_877_; lean_object* v_v_878_; uint64_t v___x_879_; size_t v_h_880_; size_t v___x_881_; lean_object* v___x_882_; size_t v___x_883_; size_t v___x_884_; size_t v___x_885_; size_t v_h_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v_k_877_ = lean_array_fget_borrowed(v_keys_871_, v_i_873_);
v_v_878_ = lean_array_fget_borrowed(v_vals_872_, v_i_873_);
v___x_879_ = l_Lean_instHashableMVarId_hash(v_k_877_);
v_h_880_ = lean_uint64_to_usize(v___x_879_);
v___x_881_ = ((size_t)5ULL);
v___x_882_ = lean_unsigned_to_nat(1u);
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_sub(v_depth_870_, v___x_883_);
v___x_885_ = lean_usize_mul(v___x_881_, v___x_884_);
v_h_886_ = lean_usize_shift_right(v_h_880_, v___x_885_);
v___x_887_ = lean_nat_add(v_i_873_, v___x_882_);
lean_dec(v_i_873_);
lean_inc(v_v_878_);
lean_inc(v_k_877_);
v___x_888_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(v_entries_874_, v_h_886_, v_depth_870_, v_k_877_, v_v_878_);
v_i_873_ = v___x_887_;
v_entries_874_ = v___x_888_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg___boxed(lean_object* v_depth_890_, lean_object* v_keys_891_, lean_object* v_vals_892_, lean_object* v_i_893_, lean_object* v_entries_894_){
_start:
{
size_t v_depth_boxed_895_; lean_object* v_res_896_; 
v_depth_boxed_895_ = lean_unbox_usize(v_depth_890_);
lean_dec(v_depth_890_);
v_res_896_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg(v_depth_boxed_895_, v_keys_891_, v_vals_892_, v_i_893_, v_entries_894_);
lean_dec_ref(v_vals_892_);
lean_dec_ref(v_keys_891_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_x_897_, lean_object* v_x_898_, lean_object* v_x_899_, lean_object* v_x_900_, lean_object* v_x_901_){
_start:
{
size_t v_x_8514__boxed_902_; size_t v_x_8515__boxed_903_; lean_object* v_res_904_; 
v_x_8514__boxed_902_ = lean_unbox_usize(v_x_898_);
lean_dec(v_x_898_);
v_x_8515__boxed_903_ = lean_unbox_usize(v_x_899_);
lean_dec(v_x_899_);
v_res_904_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(v_x_897_, v_x_8514__boxed_902_, v_x_8515__boxed_903_, v_x_900_, v_x_901_);
return v_res_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3___redArg(lean_object* v_x_905_, lean_object* v_x_906_, lean_object* v_x_907_){
_start:
{
uint64_t v___x_908_; size_t v___x_909_; size_t v___x_910_; lean_object* v___x_911_; 
v___x_908_ = l_Lean_instHashableMVarId_hash(v_x_906_);
v___x_909_ = lean_uint64_to_usize(v___x_908_);
v___x_910_ = ((size_t)1ULL);
v___x_911_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(v_x_905_, v___x_909_, v___x_910_, v_x_906_, v_x_907_);
return v___x_911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg(lean_object* v_mvarId_912_, lean_object* v_val_913_, lean_object* v___y_914_){
_start:
{
lean_object* v___x_916_; lean_object* v_mctx_917_; lean_object* v_cache_918_; lean_object* v_zetaDeltaFVarIds_919_; lean_object* v_postponed_920_; lean_object* v_diag_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_950_; 
v___x_916_ = lean_st_ref_take(v___y_914_);
v_mctx_917_ = lean_ctor_get(v___x_916_, 0);
v_cache_918_ = lean_ctor_get(v___x_916_, 1);
v_zetaDeltaFVarIds_919_ = lean_ctor_get(v___x_916_, 2);
v_postponed_920_ = lean_ctor_get(v___x_916_, 3);
v_diag_921_ = lean_ctor_get(v___x_916_, 4);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_950_ == 0)
{
v___x_923_ = v___x_916_;
v_isShared_924_ = v_isSharedCheck_950_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_diag_921_);
lean_inc(v_postponed_920_);
lean_inc(v_zetaDeltaFVarIds_919_);
lean_inc(v_cache_918_);
lean_inc(v_mctx_917_);
lean_dec(v___x_916_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_950_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v_depth_925_; lean_object* v_levelAssignDepth_926_; lean_object* v_lmvarCounter_927_; lean_object* v_mvarCounter_928_; lean_object* v_lDecls_929_; lean_object* v_decls_930_; lean_object* v_userNames_931_; lean_object* v_lAssignment_932_; lean_object* v_eAssignment_933_; lean_object* v_dAssignment_934_; lean_object* v_instanceTypedMVars_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_949_; 
v_depth_925_ = lean_ctor_get(v_mctx_917_, 0);
v_levelAssignDepth_926_ = lean_ctor_get(v_mctx_917_, 1);
v_lmvarCounter_927_ = lean_ctor_get(v_mctx_917_, 2);
v_mvarCounter_928_ = lean_ctor_get(v_mctx_917_, 3);
v_lDecls_929_ = lean_ctor_get(v_mctx_917_, 4);
v_decls_930_ = lean_ctor_get(v_mctx_917_, 5);
v_userNames_931_ = lean_ctor_get(v_mctx_917_, 6);
v_lAssignment_932_ = lean_ctor_get(v_mctx_917_, 7);
v_eAssignment_933_ = lean_ctor_get(v_mctx_917_, 8);
v_dAssignment_934_ = lean_ctor_get(v_mctx_917_, 9);
v_instanceTypedMVars_935_ = lean_ctor_get(v_mctx_917_, 10);
v_isSharedCheck_949_ = !lean_is_exclusive(v_mctx_917_);
if (v_isSharedCheck_949_ == 0)
{
v___x_937_ = v_mctx_917_;
v_isShared_938_ = v_isSharedCheck_949_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_instanceTypedMVars_935_);
lean_inc(v_dAssignment_934_);
lean_inc(v_eAssignment_933_);
lean_inc(v_lAssignment_932_);
lean_inc(v_userNames_931_);
lean_inc(v_decls_930_);
lean_inc(v_lDecls_929_);
lean_inc(v_mvarCounter_928_);
lean_inc(v_lmvarCounter_927_);
lean_inc(v_levelAssignDepth_926_);
lean_inc(v_depth_925_);
lean_dec(v_mctx_917_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_949_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_942_; 
v___x_939_ = lean_box(0);
v___x_940_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3___redArg(v_eAssignment_933_, v_mvarId_912_, v_val_913_);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 8, v___x_940_);
v___x_942_ = v___x_937_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_depth_925_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_levelAssignDepth_926_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v_lmvarCounter_927_);
lean_ctor_set(v_reuseFailAlloc_948_, 3, v_mvarCounter_928_);
lean_ctor_set(v_reuseFailAlloc_948_, 4, v_lDecls_929_);
lean_ctor_set(v_reuseFailAlloc_948_, 5, v_decls_930_);
lean_ctor_set(v_reuseFailAlloc_948_, 6, v_userNames_931_);
lean_ctor_set(v_reuseFailAlloc_948_, 7, v_lAssignment_932_);
lean_ctor_set(v_reuseFailAlloc_948_, 8, v___x_940_);
lean_ctor_set(v_reuseFailAlloc_948_, 9, v_dAssignment_934_);
lean_ctor_set(v_reuseFailAlloc_948_, 10, v_instanceTypedMVars_935_);
v___x_942_ = v_reuseFailAlloc_948_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
lean_object* v___x_944_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 0, v___x_942_);
v___x_944_ = v___x_923_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_cache_918_);
lean_ctor_set(v_reuseFailAlloc_947_, 2, v_zetaDeltaFVarIds_919_);
lean_ctor_set(v_reuseFailAlloc_947_, 3, v_postponed_920_);
lean_ctor_set(v_reuseFailAlloc_947_, 4, v_diag_921_);
v___x_944_ = v_reuseFailAlloc_947_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
lean_object* v___x_945_; uint8_t v_tag_946_; 
v___x_945_ = lean_st_ref_put(v___y_914_, v___x_944_);
v_tag_946_ = 0;
struct lean_results_1 _res = {v___x_939_, v_tag_946_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg___boxed(lean_object* v_mvarId_951_, lean_object* v_val_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
lean_object* v_res_955_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg(v_mvarId_951_, v_val_952_, v___y_953_);
v_res_955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_955_, 0, _res.v0);
}
lean_dec(v___y_953_);
return v_res_955_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1(lean_object* v_snd_957_, lean_object* v_hyp_958_, lean_object* v___x_959_, lean_object* v_fst_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v___y_970_; uint8_t v___y_971_; 
lean_inc(v_hyp_958_);
lean_inc_ref(v_snd_957_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHypWithInfo(v_snd_957_, v_hyp_958_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
if (v___y_971_ == 0)
{
lean_object* v_ref_972_; lean_object* v_00_u03c3s_973_; lean_object* v_focusHyp_974_; lean_object* v___f_975_; uint8_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___y_981_; uint8_t v___y_982_; 
v_ref_972_ = lean_ctor_get(v___y_967_, 2);
v_00_u03c3s_973_ = lean_ctor_get(v_snd_957_, 1);
v_focusHyp_974_ = lean_ctor_get(v___y_970_, 0);
lean_inc_ref(v_snd_957_);
lean_inc(v___y_970_);
v___f_975_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__0___boxed), 13, 2);
lean_closure_set(v___f_975_, 0, v___y_970_);
lean_closure_set(v___f_975_, 1, v_snd_957_);
v___x_976_ = 0;
v___x_977_ = l_Lean_SourceInfo_fromRef(v_ref_972_, v___x_976_);
v___x_978_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___closed__0));
v___x_979_ = l_Lean_Name_mkStr2(v___x_959_, v___x_978_);
v___x_980_ = l_Lean_Syntax_node1(v___x_977_, v___x_979_, v_hyp_958_);
lean_inc_ref(v_focusHyp_974_);
lean_inc_ref(v_00_u03c3s_973_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg(v_00_u03c3s_973_, v_focusHyp_974_, v___x_980_, v___f_975_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_981_ = _res.v0;
v___y_982_ = _res.v1;
}
if (v___y_982_ == 0)
{
lean_object* v_snd_983_; lean_object* v_fst_984_; lean_object* v_snd_985_; lean_object* v___x_987_; uint8_t v_isShared_988_; uint8_t v_isSharedCheck_999_; 
v_snd_983_ = lean_ctor_get(v___y_981_, 1);
lean_inc(v_snd_983_);
v_fst_984_ = lean_ctor_get(v___y_981_, 0);
lean_inc(v_fst_984_);
lean_dec(v___y_981_);
v_snd_985_ = lean_ctor_get(v_snd_983_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v_snd_983_);
if (v_isSharedCheck_999_ == 0)
{
lean_object* v_unused_1000_; 
v_unused_1000_ = lean_ctor_get(v_snd_983_, 0);
lean_dec(v_unused_1000_);
v___x_987_ = v_snd_983_;
v_isShared_988_ = v_isSharedCheck_999_;
goto v_resetjp_986_;
}
else
{
lean_inc(v_snd_985_);
lean_dec(v_snd_983_);
v___x_987_ = lean_box(0);
v_isShared_988_ = v_isSharedCheck_999_;
goto v_resetjp_986_;
}
v_resetjp_986_:
{
lean_object* v___x_989_; lean_object* v___y_990_; uint8_t v___y_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_989_ = l_Lean_Elab_Tactic_Do_ProofMode_FocusResult_rewriteHyps(v___y_970_, v_snd_957_, v_snd_985_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg(v_fst_960_, v___x_989_, v___y_966_);
v___y_990_ = _res.v0;
v___y_991_ = _res.v1;
}
lean_dec(v___y_990_);
v___x_992_ = l_Lean_Expr_mvarId_x21(v_fst_984_);
lean_dec(v_fst_984_);
v___x_993_ = lean_box(0);
if (v_isShared_988_ == 0)
{
lean_ctor_set_tag(v___x_987_, 1);
lean_ctor_set(v___x_987_, 1, v___x_993_);
lean_ctor_set(v___x_987_, 0, v___x_992_);
v___x_995_ = v___x_987_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v___x_993_);
v___x_995_ = v_reuseFailAlloc_998_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_995_, v___y_962_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
}
}
}
else
{
uint8_t v_tag_1001_; 
lean_dec(v___y_970_);
lean_dec(v_fst_960_);
lean_dec_ref(v_snd_957_);
v_tag_1001_ = 1;
struct lean_results_1 _res = {v___y_981_, v_tag_1001_};
return _res;
}
}
else
{
uint8_t v_tag_1002_; 
lean_dec(v_fst_960_);
lean_dec_ref(v___x_959_);
lean_dec(v_hyp_958_);
lean_dec_ref(v_snd_957_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_970_, v_tag_1002_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___boxed(lean_object* v_snd_1003_, lean_object* v_hyp_1004_, lean_object* v___x_1005_, lean_object* v_fst_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_){
_start:
{
lean_object* v_res_1016_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1(v_snd_1003_, v_hyp_1004_, v___x_1005_, v_fst_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
lean_dec(v___y_1012_);
lean_dec_ref(v___y_1011_);
lean_dec(v___y_1010_);
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPure(lean_object* v_x_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1035_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__0));
v___x_1036_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3));
lean_inc(v_x_1025_);
v___x_1037_ = l_Lean_Syntax_isOfKind(v_x_1025_, v___x_1036_);
if (v___x_1037_ == 0)
{
lean_dec(v_x_1025_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg();
}
else
{
lean_object* v___x_1040_; lean_object* v_hyp_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; 
v___x_1040_ = lean_unsigned_to_nat(1u);
v_hyp_1041_ = l_Lean_Syntax_getArg(v_x_1025_, v___x_1040_);
lean_dec(v_x_1025_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mStartMainGoal___redArg(v_a_1027_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
if (v___y_1043_ == 0)
{
lean_object* v_fst_1044_; lean_object* v_snd_1045_; lean_object* v___f_1046_; 
v_fst_1044_ = lean_ctor_get(v___y_1042_, 0);
lean_inc_n(v_fst_1044_, 2);
v_snd_1045_ = lean_ctor_get(v___y_1042_, 1);
lean_inc(v_snd_1045_);
lean_dec(v___y_1042_);
v___f_1046_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___lam__1___boxed), 13, 4);
lean_closure_set(v___f_1046_, 0, v_snd_1045_);
lean_closure_set(v___f_1046_, 1, v_hyp_1041_);
lean_closure_set(v___f_1046_, 2, v___x_1035_);
lean_closure_set(v___f_1046_, 3, v_fst_1044_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg(v_fst_1044_, v___f_1046_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_);
}
else
{
uint8_t v_tag_1049_; 
lean_dec(v_hyp_1041_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1042_, v_tag_1049_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___boxed(lean_object* v_x_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMPure(v_x_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
return v_res_1060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1(lean_object* v_00_u03b1_1061_, lean_object* v_00_u03c3s_1062_, lean_object* v_hyp_1063_, lean_object* v_name_1064_, lean_object* v_k_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
return l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___redArg(v_00_u03c3s_1062_, v_hyp_1063_, v_name_1064_, v_k_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1___boxed(lean_object* v_00_u03b1_1077_, lean_object* v_00_u03c3s_1078_, lean_object* v_hyp_1079_, lean_object* v_name_1080_, lean_object* v_k_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v_res_1091_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1(v_00_u03b1_1077_, v_00_u03c3s_1078_, v_hyp_1079_, v_name_1080_, v_k_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v_res_1091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1091_, 0, _res.v0);
}
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2(lean_object* v_mvarId_1092_, lean_object* v_val_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg(v_mvarId_1092_, v_val_1093_, v___y_1099_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___boxed(lean_object* v_mvarId_1105_, lean_object* v_val_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2(v_mvarId_1105_, v_val_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
return v_res_1116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3(lean_object* v_00_u03b1_1117_, lean_object* v_name_1118_, uint8_t v_bi_1119_, lean_object* v_type_1120_, lean_object* v_k_1121_, uint8_t v_kind_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___redArg(v_name_1118_, v_bi_1119_, v_type_1120_, v_k_1121_, v_kind_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_name_1135_, lean_object* v_bi_1136_, lean_object* v_type_1137_, lean_object* v_k_1138_, lean_object* v_kind_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
uint8_t v_bi_boxed_1149_; uint8_t v_kind_boxed_1150_; lean_object* v_res_1151_; 
v_bi_boxed_1149_ = lean_unbox(v_bi_1136_);
v_kind_boxed_1150_ = lean_unbox(v_kind_1139_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1_spec__3(v_00_u03b1_1134_, v_name_1135_, v_bi_boxed_1149_, v_type_1137_, v_k_1138_, v_kind_boxed_1150_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v_res_1151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1151_, 0, _res.v0);
}
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
return v_res_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1(lean_object* v_00_u03b1_1152_, lean_object* v_name_1153_, lean_object* v_type_1154_, lean_object* v_k_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___redArg(v_name_1153_, v_type_1154_, v_k_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1___boxed(lean_object* v_00_u03b1_1167_, lean_object* v_name_1168_, lean_object* v_type_1169_, lean_object* v_k_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
lean_object* v_res_1180_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_Do_ProofMode_mPureCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__1_spec__1(v_00_u03b1_1167_, v_name_1168_, v_type_1169_, v_k_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
v_res_1180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1180_, 0, _res.v0);
}
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3(lean_object* v_00_u03b2_1181_, lean_object* v_x_1182_, lean_object* v_x_1183_, lean_object* v_x_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3___redArg(v_x_1182_, v_x_1183_, v_x_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_1186_, lean_object* v_x_1187_, size_t v_x_1188_, size_t v_x_1189_, lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___redArg(v_x_1187_, v_x_1188_, v_x_1189_, v_x_1190_, v_x_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1193_, lean_object* v_x_1194_, lean_object* v_x_1195_, lean_object* v_x_1196_, lean_object* v_x_1197_, lean_object* v_x_1198_){
_start:
{
size_t v_x_9043__boxed_1199_; size_t v_x_9044__boxed_1200_; lean_object* v_res_1201_; 
v_x_9043__boxed_1199_ = lean_unbox_usize(v_x_1195_);
lean_dec(v_x_1195_);
v_x_9044__boxed_1200_ = lean_unbox_usize(v_x_1196_);
lean_dec(v_x_1196_);
v_res_1201_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6(v_00_u03b2_1193_, v_x_1194_, v_x_9043__boxed_1199_, v_x_9044__boxed_1200_, v_x_1197_, v_x_1198_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7(lean_object* v_00_u03b2_1202_, lean_object* v_n_1203_, lean_object* v_k_1204_, lean_object* v_v_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7___redArg(v_n_1203_, v_k_1204_, v_v_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8(lean_object* v_00_u03b2_1207_, size_t v_depth_1208_, lean_object* v_keys_1209_, lean_object* v_vals_1210_, lean_object* v_heq_1211_, lean_object* v_i_1212_, lean_object* v_entries_1213_){
_start:
{
lean_object* v___x_1214_; 
v___x_1214_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___redArg(v_depth_1208_, v_keys_1209_, v_vals_1210_, v_i_1212_, v_entries_1213_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8___boxed(lean_object* v_00_u03b2_1215_, lean_object* v_depth_1216_, lean_object* v_keys_1217_, lean_object* v_vals_1218_, lean_object* v_heq_1219_, lean_object* v_i_1220_, lean_object* v_entries_1221_){
_start:
{
size_t v_depth_boxed_1222_; lean_object* v_res_1223_; 
v_depth_boxed_1222_ = lean_unbox_usize(v_depth_1216_);
lean_dec(v_depth_1216_);
v_res_1223_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__8(v_00_u03b2_1215_, v_depth_boxed_1222_, v_keys_1217_, v_vals_1218_, v_heq_1219_, v_i_1220_, v_entries_1221_);
lean_dec_ref(v_vals_1218_);
lean_dec_ref(v_keys_1217_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7_spec__8(lean_object* v_00_u03b2_1224_, lean_object* v_x_1225_, lean_object* v_x_1226_, lean_object* v_x_1227_, lean_object* v_x_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3_spec__6_spec__7_spec__8___redArg(v_x_1225_, v_x_1226_, v_x_1227_, v_x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1(){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1241_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1242_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___closed__3));
v___x_1243_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___closed__3));
v___x_1244_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPure___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1241_, v___x_1242_, v___x_1243_, v___x_1244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___boxed(lean_object* v_a_1247_){
_start:
{
lean_object* v_res_1248_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1();
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0(lean_object* v___x_1250_, lean_object* v___x_1251_, lean_object* v___x_1252_, lean_object* v___x_1253_, lean_object* v___x_1254_, lean_object* v_00_u03c3s_1255_, lean_object* v_hyps_1256_, lean_object* v_target_1257_, lean_object* v_00_u03c6_1258_, lean_object* v_inst_1259_, lean_object* v_toPure_1260_, lean_object* v_____x_1261_){
_start:
{
lean_object* v_fst_1262_; lean_object* v_snd_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1276_; 
v_fst_1262_ = lean_ctor_get(v_____x_1261_, 0);
v_snd_1263_ = lean_ctor_get(v_____x_1261_, 1);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_____x_1261_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1265_ = v_____x_1261_;
v_isShared_1266_ = v_isSharedCheck_1276_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_snd_1263_);
lean_inc(v_fst_1262_);
lean_dec(v_____x_1261_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1276_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v_prf_1271_; lean_object* v___x_1273_; 
v___x_1267_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__2___closed__0));
v___x_1268_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0___closed__0));
v___x_1269_ = l_Lean_Name_mkStr6(v___x_1250_, v___x_1251_, v___x_1252_, v___x_1253_, v___x_1267_, v___x_1268_);
v___x_1270_ = l_Lean_mkConst(v___x_1269_, v___x_1254_);
v_prf_1271_ = l_Lean_mkApp6(v___x_1270_, v_00_u03c3s_1255_, v_hyps_1256_, v_target_1257_, v_00_u03c6_1258_, v_inst_1259_, v_snd_1263_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 1, v_prf_1271_);
v___x_1273_ = v___x_1265_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_fst_1262_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v_prf_1271_);
v___x_1273_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_apply_2(v_toPure_1260_, lean_box(0), v___x_1273_);
return v___x_1274_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__1(lean_object* v___x_1277_, lean_object* v___x_1278_, lean_object* v___x_1279_, lean_object* v___x_1280_, lean_object* v___x_1281_, lean_object* v_00_u03c3s_1282_, lean_object* v_hyps_1283_, lean_object* v_target_1284_, lean_object* v_00_u03c6_1285_, lean_object* v_toPure_1286_, lean_object* v_k_1287_, lean_object* v_toBind_1288_, lean_object* v_inst_1289_){
_start:
{
lean_object* v___f_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
lean_inc_ref(v_00_u03c6_1285_);
v___f_1290_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__0), 12, 11);
lean_closure_set(v___f_1290_, 0, v___x_1277_);
lean_closure_set(v___f_1290_, 1, v___x_1278_);
lean_closure_set(v___f_1290_, 2, v___x_1279_);
lean_closure_set(v___f_1290_, 3, v___x_1280_);
lean_closure_set(v___f_1290_, 4, v___x_1281_);
lean_closure_set(v___f_1290_, 5, v_00_u03c3s_1282_);
lean_closure_set(v___f_1290_, 6, v_hyps_1283_);
lean_closure_set(v___f_1290_, 7, v_target_1284_);
lean_closure_set(v___f_1290_, 8, v_00_u03c6_1285_);
lean_closure_set(v___f_1290_, 9, v_inst_1289_);
lean_closure_set(v___f_1290_, 10, v_toPure_1286_);
v___x_1291_ = lean_apply_1(v_k_1287_, v_00_u03c6_1285_);
v___x_1292_ = lean_apply_4(v_toBind_1288_, lean_box(0), lean_box(0), v___x_1291_, v___f_1290_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__2(lean_object* v_goal_1293_, lean_object* v_toPure_1294_, lean_object* v_k_1295_, lean_object* v_toBind_1296_, lean_object* v_inst_1297_, lean_object* v_00_u03c6_1298_){
_start:
{
lean_object* v_u_1299_; lean_object* v_00_u03c3s_1300_; lean_object* v_hyps_1301_; lean_object* v_target_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___f_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v_u_1299_ = lean_ctor_get(v_goal_1293_, 0);
lean_inc(v_u_1299_);
v_00_u03c3s_1300_ = lean_ctor_get(v_goal_1293_, 1);
lean_inc_ref_n(v_00_u03c3s_1300_, 2);
v_hyps_1301_ = lean_ctor_get(v_goal_1293_, 2);
lean_inc_ref(v_hyps_1301_);
v_target_1302_ = lean_ctor_get(v_goal_1293_, 3);
lean_inc_ref_n(v_target_1302_, 2);
lean_dec_ref(v_goal_1293_);
v___x_1303_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__0));
v___x_1304_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__1));
v___x_1305_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__2));
v___x_1306_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__3));
v___x_1307_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5));
v___x_1308_ = lean_box(0);
v___x_1309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1309_, 0, v_u_1299_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
lean_inc(v_toBind_1296_);
lean_inc_ref(v_00_u03c6_1298_);
lean_inc_ref(v___x_1309_);
v___f_1310_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__1), 13, 12);
lean_closure_set(v___f_1310_, 0, v___x_1303_);
lean_closure_set(v___f_1310_, 1, v___x_1304_);
lean_closure_set(v___f_1310_, 2, v___x_1305_);
lean_closure_set(v___f_1310_, 3, v___x_1306_);
lean_closure_set(v___f_1310_, 4, v___x_1309_);
lean_closure_set(v___f_1310_, 5, v_00_u03c3s_1300_);
lean_closure_set(v___f_1310_, 6, v_hyps_1301_);
lean_closure_set(v___f_1310_, 7, v_target_1302_);
lean_closure_set(v___f_1310_, 8, v_00_u03c6_1298_);
lean_closure_set(v___f_1310_, 9, v_toPure_1294_);
lean_closure_set(v___f_1310_, 10, v_k_1295_);
lean_closure_set(v___f_1310_, 11, v_toBind_1296_);
v___x_1311_ = l_Lean_mkConst(v___x_1307_, v___x_1309_);
v___x_1312_ = l_Lean_mkApp3(v___x_1311_, v_00_u03c3s_1300_, v_target_1302_, v_00_u03c6_1298_);
v___x_1313_ = lean_box(0);
v___x_1314_ = lean_alloc_closure((void*)(l_Lean_Meta_synthInstance___boxed), 7, 2);
lean_closure_set(v___x_1314_, 0, v___x_1312_);
lean_closure_set(v___x_1314_, 1, v___x_1313_);
v___x_1315_ = lean_apply_2(v_inst_1297_, lean_box(0), v___x_1314_);
v___x_1316_ = lean_apply_4(v_toBind_1296_, lean_box(0), lean_box(0), v___x_1315_, v___f_1310_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg(lean_object* v_inst_1317_, lean_object* v_inst_1318_, lean_object* v_goal_1319_, lean_object* v_k_1320_){
_start:
{
lean_object* v_toApplicative_1321_; lean_object* v_toBind_1322_; lean_object* v_toPure_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___f_1326_; lean_object* v___x_1327_; 
v_toApplicative_1321_ = lean_ctor_get(v_inst_1317_, 0);
lean_inc_ref(v_toApplicative_1321_);
v_toBind_1322_ = lean_ctor_get(v_inst_1317_, 1);
lean_inc_n(v_toBind_1322_, 2);
lean_dec_ref(v_inst_1317_);
v_toPure_1323_ = lean_ctor_get(v_toApplicative_1321_, 1);
lean_inc(v_toPure_1323_);
lean_dec_ref(v_toApplicative_1321_);
v___x_1324_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__2);
lean_inc(v_inst_1318_);
v___x_1325_ = lean_apply_2(v_inst_1318_, lean_box(0), v___x_1324_);
v___f_1326_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1326_, 0, v_goal_1319_);
lean_closure_set(v___f_1326_, 1, v_toPure_1323_);
lean_closure_set(v___f_1326_, 2, v_k_1320_);
lean_closure_set(v___f_1326_, 3, v_toBind_1322_);
lean_closure_set(v___f_1326_, 4, v_inst_1318_);
v___x_1327_ = lean_apply_4(v_toBind_1322_, lean_box(0), lean_box(0), v___x_1325_, v___f_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore(lean_object* v_m_1328_, lean_object* v_00_u03b1_1329_, lean_object* v_inst_1330_, lean_object* v_inst_1331_, lean_object* v_goal_1332_, lean_object* v_k_1333_){
_start:
{
lean_object* v___x_1334_; 
v___x_1334_ = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___redArg(v_inst_1330_, v_inst_1331_, v_goal_1332_, v_k_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg(lean_object* v_goal_1342_, lean_object* v_k_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v___x_1353_; uint8_t v___x_1354_; lean_object* v___x_1355_; lean_object* v___y_1356_; uint8_t v___y_1357_; 
v___x_1353_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1);
v___x_1354_ = 0;
v___x_1355_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1353_, v___x_1354_, v___x_1355_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
if (v___y_1357_ == 0)
{
lean_object* v_u_1358_; lean_object* v_00_u03c3s_1359_; lean_object* v_hyps_1360_; lean_object* v_target_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; 
v_u_1358_ = lean_ctor_get(v_goal_1342_, 0);
lean_inc(v_u_1358_);
v_00_u03c3s_1359_ = lean_ctor_get(v_goal_1342_, 1);
lean_inc_ref_n(v_00_u03c3s_1359_, 2);
v_hyps_1360_ = lean_ctor_get(v_goal_1342_, 2);
lean_inc_ref(v_hyps_1360_);
v_target_1361_ = lean_ctor_get(v_goal_1342_, 3);
lean_inc_ref_n(v_target_1361_, 2);
lean_dec_ref(v_goal_1342_);
v___x_1362_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5));
v___x_1363_ = lean_box(0);
v___x_1364_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1364_, 0, v_u_1358_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
lean_inc_ref(v___x_1364_);
v___x_1365_ = l_Lean_mkConst(v___x_1362_, v___x_1364_);
lean_inc(v___y_1356_);
v___x_1366_ = l_Lean_mkApp3(v___x_1365_, v_00_u03c3s_1359_, v_target_1361_, v___y_1356_);
v___x_1367_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_1366_, v___x_1367_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
if (v___y_1369_ == 0)
{
lean_object* v___x_1370_; 
lean_inc(v___y_1351_);
lean_inc_ref(v___y_1350_);
lean_inc(v___y_1349_);
lean_inc_ref(v___y_1348_);
lean_inc(v___y_1347_);
lean_inc_ref(v___y_1346_);
lean_inc(v___y_1345_);
lean_inc_ref(v___y_1344_);
lean_inc(v___y_1356_);
v___x_1370_ = lean_apply_10(v_k_1343_, v___y_1356_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, lean_box(0));
if (lean_ptr_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v_fst_1372_; lean_object* v_snd_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1384_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1371_);
lean_dec_ref_known(v___x_1370_, 1);
v_fst_1372_ = lean_ctor_get(v_a_1371_, 0);
v_snd_1373_ = lean_ctor_get(v_a_1371_, 1);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_a_1371_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1375_ = v_a_1371_;
v_isShared_1376_ = v_isSharedCheck_1384_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_snd_1373_);
lean_inc(v_fst_1372_);
lean_dec(v_a_1371_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1384_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v_prf_1379_; lean_object* v___x_1381_; 
v___x_1377_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0));
v___x_1378_ = l_Lean_mkConst(v___x_1377_, v___x_1364_);
v_prf_1379_ = l_Lean_mkApp6(v___x_1378_, v_00_u03c3s_1359_, v_hyps_1360_, v_target_1361_, v___y_1356_, v___y_1368_, v_snd_1373_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 1, v_prf_1379_);
v___x_1381_ = v___x_1375_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_fst_1372_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v_prf_1379_);
v___x_1381_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
uint8_t v_tag_1382_; 
v_tag_1382_ = 0;
struct lean_results_1 _res = {v___x_1381_, v_tag_1382_};
return _res;
}
}
}
else
{
lean_dec(v___y_1368_);
lean_dec_ref_known(v___x_1364_, 2);
lean_dec_ref(v_target_1361_);
lean_dec_ref(v_hyps_1360_);
lean_dec_ref(v_00_u03c3s_1359_);
lean_dec(v___y_1356_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1370_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1370_);
lean_dec_ref(v___x_1370_);
return _res;
}
}
else
{
uint8_t v_tag_1385_; 
lean_dec_ref_known(v___x_1364_, 2);
lean_dec_ref(v_target_1361_);
lean_dec_ref(v_hyps_1360_);
lean_dec_ref(v_00_u03c3s_1359_);
lean_dec(v___y_1356_);
lean_dec_ref(v_k_1343_);
v_tag_1385_ = 1;
struct lean_results_1 _res = {v___y_1368_, v_tag_1385_};
return _res;
}
}
else
{
uint8_t v_tag_1386_; 
lean_dec_ref(v_k_1343_);
lean_dec_ref(v_goal_1342_);
v_tag_1386_ = 1;
struct lean_results_1 _res = {v___y_1356_, v_tag_1386_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___boxed(lean_object* v_goal_1387_, lean_object* v_k_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
lean_object* v_res_1398_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg(v_goal_1387_, v_k_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_);
v_res_1398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1398_, 0, _res.v0);
}
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
return v_res_1398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0(lean_object* v_00_u03b1_1399_, lean_object* v_goal_1400_, lean_object* v_k_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
return l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg(v_goal_1400_, v_k_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___boxed(lean_object* v_00_u03b1_1413_, lean_object* v_goal_1414_, lean_object* v_k_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_res_1425_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0(v_00_u03b1_1413_, v_goal_1414_, v_k_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
return v_res_1425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__0(lean_object* v_fst_1426_, lean_object* v_00_u03c6_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
lean_object* v___y_1437_; uint8_t v___y_1438_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_fst_1426_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
if (v___y_1438_ == 0)
{
lean_object* v___y_1439_; uint8_t v___y_1440_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_00_u03c6_1427_, v___y_1437_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
v___y_1439_ = _res.v0;
v___y_1440_ = _res.v1;
}
if (v___y_1440_ == 0)
{
lean_object* v___x_1441_; lean_object* v___x_1442_; uint8_t v_tag_1443_; 
v___x_1441_ = l_Lean_Expr_mvarId_x21(v___y_1439_);
v___x_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1441_);
lean_ctor_set(v___x_1442_, 1, v___y_1439_);
v_tag_1443_ = 0;
struct lean_results_1 _res = {v___x_1442_, v_tag_1443_};
return _res;
}
else
{
uint8_t v_tag_1444_; 
v_tag_1444_ = 1;
struct lean_results_1 _res = {v___y_1439_, v_tag_1444_};
return _res;
}
}
else
{
uint8_t v_tag_1445_; 
lean_dec_ref(v_00_u03c6_1427_);
v_tag_1445_ = 1;
struct lean_results_1 _res = {v___y_1437_, v_tag_1445_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__0___boxed(lean_object* v_fst_1446_, lean_object* v_00_u03c6_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__0(v_fst_1446_, v_00_u03c6_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__1(lean_object* v_snd_1458_, lean_object* v___f_1459_, lean_object* v_fst_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v___y_1470_; uint8_t v___y_1471_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg(v_snd_1458_, v___f_1459_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1470_ = _res.v0;
v___y_1471_ = _res.v1;
}
if (v___y_1471_ == 0)
{
lean_object* v_fst_1472_; lean_object* v_snd_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1485_; 
v_fst_1472_ = lean_ctor_get(v___y_1470_, 0);
v_snd_1473_ = lean_ctor_get(v___y_1470_, 1);
v_isSharedCheck_1485_ = !lean_is_exclusive(v___y_1470_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1475_ = v___y_1470_;
v_isShared_1476_ = v_isSharedCheck_1485_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_snd_1473_);
lean_inc(v_fst_1472_);
lean_dec(v___y_1470_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1485_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___y_1477_; uint8_t v___y_1478_; lean_object* v___x_1479_; lean_object* v___x_1481_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2___redArg(v_fst_1460_, v_snd_1473_, v___y_1466_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
lean_dec(v___y_1477_);
v___x_1479_ = lean_box(0);
if (v_isShared_1476_ == 0)
{
lean_ctor_set_tag(v___x_1475_, 1);
lean_ctor_set(v___x_1475_, 1, v___x_1479_);
v___x_1481_ = v___x_1475_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v_fst_1472_);
lean_ctor_set(v_reuseFailAlloc_1484_, 1, v___x_1479_);
v___x_1481_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1481_, v___y_1462_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
}
}
}
else
{
uint8_t v_tag_1486_; 
lean_dec(v_fst_1460_);
v_tag_1486_ = 1;
struct lean_results_1 _res = {v___y_1470_, v_tag_1486_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__1___boxed(lean_object* v_snd_1487_, lean_object* v___f_1488_, lean_object* v_fst_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
lean_object* v_res_1499_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__1(v_snd_1487_, v___f_1488_, v_fst_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
v_res_1499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1499_, 0, _res.v0);
}
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
return v_res_1499_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro(lean_object* v_x_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v___x_1516_; uint8_t v___x_1517_; 
v___x_1516_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1));
v___x_1517_ = l_Lean_Syntax_isOfKind(v_x_1506_, v___x_1516_);
if (v___x_1517_ == 0)
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__0___redArg();
}
else
{
lean_object* v___y_1520_; uint8_t v___y_1521_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mStartMainGoal___redArg(v_a_1508_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_);
v___y_1520_ = _res.v0;
v___y_1521_ = _res.v1;
}
if (v___y_1521_ == 0)
{
lean_object* v_fst_1522_; lean_object* v_snd_1523_; lean_object* v___f_1524_; lean_object* v___f_1525_; 
v_fst_1522_ = lean_ctor_get(v___y_1520_, 0);
lean_inc_n(v_fst_1522_, 3);
v_snd_1523_ = lean_ctor_get(v___y_1520_, 1);
lean_inc(v_snd_1523_);
lean_dec(v___y_1520_);
v___f_1524_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__0___boxed), 11, 1);
lean_closure_set(v___f_1524_, 0, v_fst_1522_);
v___f_1525_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___lam__1___boxed), 12, 3);
lean_closure_set(v___f_1525_, 0, v_snd_1523_);
lean_closure_set(v___f_1525_, 1, v___f_1524_);
lean_closure_set(v___f_1525_, 2, v_fst_1522_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__3___redArg(v_fst_1522_, v___f_1525_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_);
}
else
{
uint8_t v_tag_1528_; 
v_tag_1528_ = 1;
struct lean_results_1 _res = {v___y_1520_, v_tag_1528_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___boxed(lean_object* v_x_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_){
_start:
{
lean_object* v_res_1539_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro(v_x_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_);
v_res_1539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1539_, 0, _res.v0);
}
lean_dec(v_a_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
lean_dec(v_a_1533_);
lean_dec_ref(v_a_1532_);
lean_dec(v_a_1531_);
lean_dec_ref(v_a_1530_);
return v_res_1539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1(){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1549_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1550_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___closed__1));
v___x_1551_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___closed__1));
v___x_1552_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1549_, v___x_1550_, v___x_1551_, v___x_1552_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___boxed(lean_object* v_a_1555_){
_start:
{
lean_object* v_res_1556_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1();
v_res_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1556_, 0, _res.v0);
}
return v_res_1556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp(lean_object* v_e_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_){
_start:
{
lean_object* v___x_1576_; lean_object* v___y_1577_; uint8_t v___y_1578_; 
v___x_1576_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1570_, v_a_1572_);
v___y_1577_ = _res.v0;
v___y_1578_ = _res.v1;
}
if (v___y_1578_ == 0)
{
lean_object* v___y_1580_; lean_object* v___x_1599_; lean_object* v___x_1600_; uint8_t v___x_1601_; 
v___x_1599_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__2));
v___x_1600_ = lean_unsigned_to_nat(2u);
v___x_1601_ = l_Lean_Expr_isAppOfArity(v___y_1577_, v___x_1599_, v___x_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; uint8_t v_tag_1603_; 
lean_dec(v___y_1577_);
v___x_1602_ = lean_box(0);
v_tag_1603_ = 0;
struct lean_results_1 _res = {v___x_1602_, v_tag_1603_};
return _res;
}
else
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v___x_1604_ = l_Lean_Expr_appArg_x21(v___y_1577_);
lean_dec(v___y_1577_);
v___x_1605_ = l_Lean_Expr_getAppFn(v___x_1604_);
v___x_1606_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__4));
v___x_1607_ = l_Lean_Expr_isConstOf(v___x_1605_, v___x_1606_);
lean_dec_ref(v___x_1605_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; uint8_t v_tag_1609_; 
lean_dec_ref(v___x_1604_);
v___x_1608_ = lean_box(0);
v_tag_1609_ = 0;
struct lean_results_1 _res = {v___x_1608_, v_tag_1609_};
return _res;
}
else
{
uint8_t v___x_1610_; 
v___x_1610_ = l_Lean_Expr_isApp(v___x_1604_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1611_; 
lean_dec_ref(v___x_1604_);
v___x_1611_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___closed__5));
v___y_1580_ = v___x_1611_;
goto v___jp_1579_;
}
else
{
lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1612_ = l_Lean_Expr_getAppNumArgs(v___x_1604_);
v___x_1613_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1612_, v___x_1604_);
lean_dec_ref(v___x_1604_);
lean_dec(v___x_1612_);
v___y_1580_ = v___x_1613_;
goto v___jp_1579_;
}
}
}
v___jp_1579_:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v___x_1581_ = lean_array_get_size(v___y_1580_);
v___x_1582_ = lean_unsigned_to_nat(2u);
v___x_1583_ = lean_nat_dec_lt(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___y_1586_; uint8_t v___y_1587_; 
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = lean_array_get_borrowed(v___x_1576_, v___y_1580_, v___x_1584_);
lean_inc(v___x_1585_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_TypeList_length(v___x_1585_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
if (v___y_1587_ == 0)
{
lean_object* v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = lean_nat_sub(v___x_1581_, v___x_1582_);
v___x_1589_ = lean_nat_dec_eq(v___y_1586_, v___x_1588_);
lean_dec(v___x_1588_);
lean_dec(v___y_1586_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1590_; uint8_t v_tag_1591_; 
lean_dec_ref(v___y_1580_);
v___x_1590_ = lean_box(0);
v_tag_1591_ = 0;
struct lean_results_1 _res = {v___x_1590_, v_tag_1591_};
return _res;
}
else
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v_tag_1595_; 
v___x_1592_ = lean_unsigned_to_nat(1u);
v___x_1593_ = lean_array_get(v___x_1576_, v___y_1580_, v___x_1592_);
lean_dec_ref(v___y_1580_);
v___x_1594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
v_tag_1595_ = 0;
struct lean_results_1 _res = {v___x_1594_, v_tag_1595_};
return _res;
}
}
else
{
uint8_t v_tag_1596_; 
lean_dec_ref(v___y_1580_);
v_tag_1596_ = 1;
struct lean_results_1 _res = {v___y_1586_, v_tag_1596_};
return _res;
}
}
else
{
lean_object* v___x_1597_; uint8_t v_tag_1598_; 
lean_dec_ref(v___y_1580_);
v___x_1597_ = lean_box(0);
v_tag_1598_ = 0;
struct lean_results_1 _res = {v___x_1597_, v_tag_1598_};
return _res;
}
}
}
else
{
uint8_t v_tag_1614_; 
v_tag_1614_ = 1;
struct lean_results_1 _res = {v___y_1577_, v_tag_1614_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp___boxed(lean_object* v_e_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_){
_start:
{
lean_object* v_res_1621_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp(v_e_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
v_res_1621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1621_, 0, _res.v0);
}
lean_dec(v_a_1619_);
lean_dec_ref(v_a_1618_);
lean_dec(v_a_1617_);
lean_dec_ref(v_a_1616_);
return v_res_1621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1(lean_object* v_msgData_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v___x_1628_; lean_object* v_env_1629_; uint8_t v___x_1630_; lean_object* v_env_1631_; lean_object* v___x_1632_; lean_object* v_toCold_1633_; lean_object* v_mctx_1634_; lean_object* v_lctx_1635_; lean_object* v_options_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; uint8_t v_tag_1639_; 
v___x_1628_ = lean_st_ref_get(v___y_1626_);
v_env_1629_ = lean_ctor_get(v___x_1628_, 0);
lean_inc_ref(v_env_1629_);
lean_dec(v___x_1628_);
v___x_1630_ = 0;
v_env_1631_ = l_Lean_Environment_setRecordingDeps(v_env_1629_, v___x_1630_);
v___x_1632_ = lean_st_ref_get(v___y_1624_);
v_toCold_1633_ = lean_ctor_get(v___y_1625_, 0);
v_mctx_1634_ = lean_ctor_get(v___x_1632_, 0);
lean_inc_ref(v_mctx_1634_);
lean_dec(v___x_1632_);
v_lctx_1635_ = lean_ctor_get(v___y_1623_, 2);
v_options_1636_ = lean_ctor_get(v_toCold_1633_, 2);
lean_inc_ref(v_options_1636_);
lean_inc_ref(v_lctx_1635_);
v___x_1637_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1637_, 0, v_env_1631_);
lean_ctor_set(v___x_1637_, 1, v_mctx_1634_);
lean_ctor_set(v___x_1637_, 2, v_lctx_1635_);
lean_ctor_set(v___x_1637_, 3, v_options_1636_);
v___x_1638_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
lean_ctor_set(v___x_1638_, 1, v_msgData_1622_);
v_tag_1639_ = 0;
struct lean_results_1 _res = {v___x_1638_, v_tag_1639_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1___boxed(lean_object* v_msgData_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_){
_start:
{
lean_object* v_res_1646_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1(v_msgData_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_);
v_res_1646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1646_, 0, _res.v0);
}
lean_dec(v___y_1644_);
lean_dec_ref(v___y_1643_);
lean_dec(v___y_1642_);
lean_dec_ref(v___y_1641_);
return v_res_1646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1(lean_object* v_cls_1650_, lean_object* v_msg_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
lean_object* v_ref_1657_; lean_object* v___y_1658_; uint8_t v___y_1659_; lean_object* v___x_1660_; lean_object* v_traceState_1661_; lean_object* v_env_1662_; lean_object* v_nextMacroScope_1663_; lean_object* v_ngen_1664_; lean_object* v_auxDeclNGen_1665_; lean_object* v_cache_1666_; lean_object* v_recordedDeps_1667_; lean_object* v_messages_1668_; lean_object* v_infoState_1669_; lean_object* v_snapshotTasks_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1698_; 
v_ref_1657_ = lean_ctor_get(v___y_1654_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1(v_msg_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
v___x_1660_ = lean_st_ref_take(v___y_1655_);
v_traceState_1661_ = lean_ctor_get(v___x_1660_, 4);
v_env_1662_ = lean_ctor_get(v___x_1660_, 0);
v_nextMacroScope_1663_ = lean_ctor_get(v___x_1660_, 1);
v_ngen_1664_ = lean_ctor_get(v___x_1660_, 2);
v_auxDeclNGen_1665_ = lean_ctor_get(v___x_1660_, 3);
v_cache_1666_ = lean_ctor_get(v___x_1660_, 5);
v_recordedDeps_1667_ = lean_ctor_get(v___x_1660_, 6);
v_messages_1668_ = lean_ctor_get(v___x_1660_, 7);
v_infoState_1669_ = lean_ctor_get(v___x_1660_, 8);
v_snapshotTasks_1670_ = lean_ctor_get(v___x_1660_, 9);
v_isSharedCheck_1698_ = !lean_is_exclusive(v___x_1660_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1672_ = v___x_1660_;
v_isShared_1673_ = v_isSharedCheck_1698_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_snapshotTasks_1670_);
lean_inc(v_infoState_1669_);
lean_inc(v_messages_1668_);
lean_inc(v_recordedDeps_1667_);
lean_inc(v_cache_1666_);
lean_inc(v_traceState_1661_);
lean_inc(v_auxDeclNGen_1665_);
lean_inc(v_ngen_1664_);
lean_inc(v_nextMacroScope_1663_);
lean_inc(v_env_1662_);
lean_dec(v___x_1660_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1698_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
uint64_t v_tid_1674_; lean_object* v_traces_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1697_; 
v_tid_1674_ = lean_ctor_get_uint64(v_traceState_1661_, sizeof(void*)*1);
v_traces_1675_ = lean_ctor_get(v_traceState_1661_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v_traceState_1661_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1677_ = v_traceState_1661_;
v_isShared_1678_ = v_isSharedCheck_1697_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_traces_1675_);
lean_dec(v_traceState_1661_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1697_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; double v___x_1681_; uint8_t v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1690_; 
v___x_1679_ = lean_box(0);
v___x_1680_ = lean_box(0);
v___x_1681_ = lean_float_of_bits(0ULL);
v___x_1682_ = 0;
v___x_1683_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__0));
v___x_1684_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1684_, 0, v_cls_1650_);
lean_ctor_set(v___x_1684_, 1, v___x_1680_);
lean_ctor_set(v___x_1684_, 2, v___x_1683_);
lean_ctor_set_float(v___x_1684_, sizeof(void*)*3, v___x_1681_);
lean_ctor_set_float(v___x_1684_, sizeof(void*)*3 + 8, v___x_1681_);
lean_ctor_set_uint8(v___x_1684_, sizeof(void*)*3 + 16, v___x_1682_);
v___x_1685_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__1));
v___x_1686_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1684_);
lean_ctor_set(v___x_1686_, 1, v___y_1658_);
lean_ctor_set(v___x_1686_, 2, v___x_1685_);
lean_inc(v_ref_1657_);
v___x_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1687_, 0, v_ref_1657_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
v___x_1688_ = l_Lean_PersistentArray_push___redArg(v_traces_1675_, v___x_1687_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 0, v___x_1688_);
v___x_1690_ = v___x_1677_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1688_);
lean_ctor_set_uint64(v_reuseFailAlloc_1696_, sizeof(void*)*1, v_tid_1674_);
v___x_1690_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
lean_object* v___x_1692_; 
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 4, v___x_1690_);
v___x_1692_ = v___x_1672_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_env_1662_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_nextMacroScope_1663_);
lean_ctor_set(v_reuseFailAlloc_1695_, 2, v_ngen_1664_);
lean_ctor_set(v_reuseFailAlloc_1695_, 3, v_auxDeclNGen_1665_);
lean_ctor_set(v_reuseFailAlloc_1695_, 4, v___x_1690_);
lean_ctor_set(v_reuseFailAlloc_1695_, 5, v_cache_1666_);
lean_ctor_set(v_reuseFailAlloc_1695_, 6, v_recordedDeps_1667_);
lean_ctor_set(v_reuseFailAlloc_1695_, 7, v_messages_1668_);
lean_ctor_set(v_reuseFailAlloc_1695_, 8, v_infoState_1669_);
lean_ctor_set(v_reuseFailAlloc_1695_, 9, v_snapshotTasks_1670_);
v___x_1692_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
lean_object* v___x_1693_; uint8_t v_tag_1694_; 
v___x_1693_ = lean_st_ref_put(v___y_1655_, v___x_1692_);
v_tag_1694_ = 0;
struct lean_results_1 _res = {v___x_1679_, v_tag_1694_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___boxed(lean_object* v_cls_1699_, lean_object* v_msg_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
lean_object* v_res_1706_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1(v_cls_1699_, v_msg_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
v_res_1706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1706_, 0, _res.v0);
}
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
return v_res_1706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg(lean_object* v_mvarId_1707_, lean_object* v_val_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v___x_1711_; lean_object* v_mctx_1712_; lean_object* v_cache_1713_; lean_object* v_zetaDeltaFVarIds_1714_; lean_object* v_postponed_1715_; lean_object* v_diag_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1745_; 
v___x_1711_ = lean_st_ref_take(v___y_1709_);
v_mctx_1712_ = lean_ctor_get(v___x_1711_, 0);
v_cache_1713_ = lean_ctor_get(v___x_1711_, 1);
v_zetaDeltaFVarIds_1714_ = lean_ctor_get(v___x_1711_, 2);
v_postponed_1715_ = lean_ctor_get(v___x_1711_, 3);
v_diag_1716_ = lean_ctor_get(v___x_1711_, 4);
v_isSharedCheck_1745_ = !lean_is_exclusive(v___x_1711_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1718_ = v___x_1711_;
v_isShared_1719_ = v_isSharedCheck_1745_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_diag_1716_);
lean_inc(v_postponed_1715_);
lean_inc(v_zetaDeltaFVarIds_1714_);
lean_inc(v_cache_1713_);
lean_inc(v_mctx_1712_);
lean_dec(v___x_1711_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1745_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v_depth_1720_; lean_object* v_levelAssignDepth_1721_; lean_object* v_lmvarCounter_1722_; lean_object* v_mvarCounter_1723_; lean_object* v_lDecls_1724_; lean_object* v_decls_1725_; lean_object* v_userNames_1726_; lean_object* v_lAssignment_1727_; lean_object* v_eAssignment_1728_; lean_object* v_dAssignment_1729_; lean_object* v_instanceTypedMVars_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1744_; 
v_depth_1720_ = lean_ctor_get(v_mctx_1712_, 0);
v_levelAssignDepth_1721_ = lean_ctor_get(v_mctx_1712_, 1);
v_lmvarCounter_1722_ = lean_ctor_get(v_mctx_1712_, 2);
v_mvarCounter_1723_ = lean_ctor_get(v_mctx_1712_, 3);
v_lDecls_1724_ = lean_ctor_get(v_mctx_1712_, 4);
v_decls_1725_ = lean_ctor_get(v_mctx_1712_, 5);
v_userNames_1726_ = lean_ctor_get(v_mctx_1712_, 6);
v_lAssignment_1727_ = lean_ctor_get(v_mctx_1712_, 7);
v_eAssignment_1728_ = lean_ctor_get(v_mctx_1712_, 8);
v_dAssignment_1729_ = lean_ctor_get(v_mctx_1712_, 9);
v_instanceTypedMVars_1730_ = lean_ctor_get(v_mctx_1712_, 10);
v_isSharedCheck_1744_ = !lean_is_exclusive(v_mctx_1712_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1732_ = v_mctx_1712_;
v_isShared_1733_ = v_isSharedCheck_1744_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_instanceTypedMVars_1730_);
lean_inc(v_dAssignment_1729_);
lean_inc(v_eAssignment_1728_);
lean_inc(v_lAssignment_1727_);
lean_inc(v_userNames_1726_);
lean_inc(v_decls_1725_);
lean_inc(v_lDecls_1724_);
lean_inc(v_mvarCounter_1723_);
lean_inc(v_lmvarCounter_1722_);
lean_inc(v_levelAssignDepth_1721_);
lean_inc(v_depth_1720_);
lean_dec(v_mctx_1712_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1744_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1737_; 
v___x_1734_ = lean_box(0);
v___x_1735_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPure_spec__2_spec__3___redArg(v_eAssignment_1728_, v_mvarId_1707_, v_val_1708_);
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 8, v___x_1735_);
v___x_1737_ = v___x_1732_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_depth_1720_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v_levelAssignDepth_1721_);
lean_ctor_set(v_reuseFailAlloc_1743_, 2, v_lmvarCounter_1722_);
lean_ctor_set(v_reuseFailAlloc_1743_, 3, v_mvarCounter_1723_);
lean_ctor_set(v_reuseFailAlloc_1743_, 4, v_lDecls_1724_);
lean_ctor_set(v_reuseFailAlloc_1743_, 5, v_decls_1725_);
lean_ctor_set(v_reuseFailAlloc_1743_, 6, v_userNames_1726_);
lean_ctor_set(v_reuseFailAlloc_1743_, 7, v_lAssignment_1727_);
lean_ctor_set(v_reuseFailAlloc_1743_, 8, v___x_1735_);
lean_ctor_set(v_reuseFailAlloc_1743_, 9, v_dAssignment_1729_);
lean_ctor_set(v_reuseFailAlloc_1743_, 10, v_instanceTypedMVars_1730_);
v___x_1737_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
lean_object* v___x_1739_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1737_);
v___x_1739_ = v___x_1718_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1742_, 1, v_cache_1713_);
lean_ctor_set(v_reuseFailAlloc_1742_, 2, v_zetaDeltaFVarIds_1714_);
lean_ctor_set(v_reuseFailAlloc_1742_, 3, v_postponed_1715_);
lean_ctor_set(v_reuseFailAlloc_1742_, 4, v_diag_1716_);
v___x_1739_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1740_; uint8_t v_tag_1741_; 
v___x_1740_ = lean_st_ref_put(v___y_1709_, v___x_1739_);
v_tag_1741_ = 0;
struct lean_results_1 _res = {v___x_1734_, v_tag_1741_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg___boxed(lean_object* v_mvarId_1746_, lean_object* v_val_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_res_1750_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg(v_mvarId_1746_, v_val_1747_, v___y_1748_);
v_res_1750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1750_, 0, _res.v0);
}
lean_dec(v___y_1748_);
return v_res_1750_;
}
}
static lean_object* _init_l_Lean_MVarId_applyRflAndAndIntro___closed__5(void){
_start:
{
lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1760_ = lean_box(0);
v___x_1761_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__4));
v___x_1762_ = l_Lean_mkConst(v___x_1761_, v___x_1760_);
return v___x_1762_;
}
}
static lean_object* _init_l_Lean_MVarId_applyRflAndAndIntro___closed__7(void){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1766_ = lean_box(0);
v___x_1767_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__6));
v___x_1768_ = l_Lean_mkConst(v___x_1767_, v___x_1766_);
return v___x_1768_;
}
}
static lean_object* _init_l_Lean_MVarId_applyRflAndAndIntro___closed__12(void){
_start:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1778_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__9));
v___x_1779_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__11));
v___x_1780_ = l_Lean_Name_append(v___x_1779_, v___x_1778_);
return v___x_1780_;
}
}
static lean_object* _init_l_Lean_MVarId_applyRflAndAndIntro___closed__14(void){
_start:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1782_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__13));
v___x_1783_ = l_Lean_stringToMessageData(v___x_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyRflAndAndIntro(lean_object* v_mvar_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_){
_start:
{
lean_object* v___y_1791_; lean_object* v___y_1792_; lean_object* v___y_1793_; lean_object* v___y_1794_; lean_object* v___y_1795_; lean_object* v_a_1832_; lean_object* v___y_1845_; uint8_t v___y_1846_; 
lean_inc(v_mvar_1784_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvar_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
lean_object* v___y_1847_; uint8_t v___y_1848_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___y_1845_, v_a_1786_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
if (v___y_1848_ == 0)
{
lean_object* v___y_1849_; uint8_t v___y_1850_; 
lean_inc(v___y_1847_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_extractPureProp(v___y_1847_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_);
v___y_1849_ = _res.v0;
v___y_1850_ = _res.v1;
}
if (v___y_1850_ == 0)
{
if (!lean_is_scalar(v___y_1849_))
{
lean_object* v_val_1851_; 
lean_dec(v___y_1847_);
v_val_1851_ = lean_ctor_get(v___y_1849_, 0);
lean_inc(v_val_1851_);
lean_dec_ref_known(v___y_1849_, 1);
v_a_1832_ = v_val_1851_;
goto v___jp_1831_;
}
else
{
v_a_1832_ = v___y_1847_;
goto v___jp_1831_;
}
}
else
{
uint8_t v_tag_1852_; 
lean_dec(v___y_1847_);
lean_dec(v_mvar_1784_);
v_tag_1852_ = 1;
struct lean_results_1 _res = {v___y_1849_, v_tag_1852_};
return _res;
}
}
else
{
uint8_t v_tag_1853_; 
lean_dec(v_mvar_1784_);
v_tag_1853_ = 1;
struct lean_results_1 _res = {v___y_1847_, v_tag_1853_};
return _res;
}
}
else
{
uint8_t v_tag_1854_; 
lean_dec(v_mvar_1784_);
v_tag_1854_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1854_};
return _res;
}
v___jp_1790_:
{
lean_object* v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__1));
v___x_1797_ = l_Lean_Expr_isAppOf(v___y_1791_, v___x_1796_);
if (v___x_1797_ == 0)
{
lean_object* v___x_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1798_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__3));
v___x_1799_ = lean_unsigned_to_nat(2u);
v___x_1800_ = l_Lean_Expr_isAppOfArity(v___y_1791_, v___x_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___y_1801_; uint8_t v___y_1802_; 
lean_inc(v_mvar_1784_);
{
struct lean_results_1 _res = l_Lean_MVarId_setType___redArg(v_mvar_1784_, v___y_1791_, v___y_1793_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
if (v___y_1802_ == 0)
{
lean_dec(v___y_1801_);
return l_Lean_MVarId_applyRfl(v_mvar_1784_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
}
else
{
lean_dec(v_mvar_1784_);
struct lean_results_1 _res = {v___y_1801_, v___y_1802_};
return _res;
}
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; uint8_t v___x_1809_; lean_object* v___x_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; 
v___x_1805_ = l_Lean_Expr_appFn_x21(v___y_1791_);
v___x_1806_ = l_Lean_Expr_appArg_x21(v___x_1805_);
lean_dec_ref(v___x_1805_);
v___x_1807_ = l_Lean_Expr_appArg_x21(v___y_1791_);
lean_dec_ref(v___y_1791_);
lean_inc_ref(v___x_1806_);
v___x_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1808_, 0, v___x_1806_);
v___x_1809_ = 0;
v___x_1810_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1808_, v___x_1809_, v___x_1810_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___y_1814_; uint8_t v___y_1815_; 
lean_inc_ref(v___x_1807_);
v___x_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1807_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1813_, v___x_1809_, v___x_1810_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
if (v___y_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v___y_1817_; uint8_t v___y_1818_; 
v___x_1816_ = l_Lean_Expr_mvarId_x21(v___y_1811_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyRflAndAndIntro(v___x_1816_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
if (v___y_1818_ == 0)
{
lean_object* v___x_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
lean_dec(v___y_1817_);
v___x_1819_ = l_Lean_Expr_mvarId_x21(v___y_1814_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyRflAndAndIntro(v___x_1819_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
if (v___y_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
lean_dec(v___y_1820_);
v___x_1822_ = lean_obj_once(&l_Lean_MVarId_applyRflAndAndIntro___closed__5, &l_Lean_MVarId_applyRflAndAndIntro___closed__5_once, _init_l_Lean_MVarId_applyRflAndAndIntro___closed__5);
v___x_1823_ = l_Lean_mkApp4(v___x_1822_, v___x_1806_, v___x_1807_, v___y_1811_, v___y_1814_);
return l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg(v_mvar_1784_, v___x_1823_, v___y_1793_);
}
else
{
lean_dec(v___y_1814_);
lean_dec(v___y_1811_);
lean_dec_ref(v___x_1807_);
lean_dec_ref(v___x_1806_);
lean_dec(v_mvar_1784_);
struct lean_results_1 _res = {v___y_1820_, v___y_1821_};
return _res;
}
}
else
{
lean_dec(v___y_1814_);
lean_dec(v___y_1811_);
lean_dec_ref(v___x_1807_);
lean_dec_ref(v___x_1806_);
lean_dec(v_mvar_1784_);
struct lean_results_1 _res = {v___y_1817_, v___y_1818_};
return _res;
}
}
else
{
uint8_t v_tag_1826_; 
lean_dec(v___y_1811_);
lean_dec_ref(v___x_1807_);
lean_dec_ref(v___x_1806_);
lean_dec(v_mvar_1784_);
v_tag_1826_ = 1;
struct lean_results_1 _res = {v___y_1814_, v_tag_1826_};
return _res;
}
}
else
{
uint8_t v_tag_1827_; 
lean_dec_ref(v___x_1807_);
lean_dec_ref(v___x_1806_);
lean_dec(v_mvar_1784_);
v_tag_1827_ = 1;
struct lean_results_1 _res = {v___y_1811_, v_tag_1827_};
return _res;
}
}
}
else
{
lean_object* v___x_1828_; 
lean_dec_ref(v___y_1791_);
v___x_1828_ = lean_obj_once(&l_Lean_MVarId_applyRflAndAndIntro___closed__7, &l_Lean_MVarId_applyRflAndAndIntro___closed__7_once, _init_l_Lean_MVarId_applyRflAndAndIntro___closed__7);
return l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg(v_mvar_1784_, v___x_1828_, v___y_1793_);
}
}
v___jp_1831_:
{
lean_object* v_toCold_1833_; lean_object* v_options_1834_; uint8_t v_hasTrace_1835_; 
v_toCold_1833_ = lean_ctor_get(v_a_1787_, 0);
v_options_1834_ = lean_ctor_get(v_toCold_1833_, 2);
v_hasTrace_1835_ = lean_ctor_get_uint8(v_options_1834_, sizeof(void*)*1);
if (v_hasTrace_1835_ == 0)
{
v___y_1791_ = v_a_1832_;
v___y_1792_ = v_a_1785_;
v___y_1793_ = v_a_1786_;
v___y_1794_ = v_a_1787_;
v___y_1795_ = v_a_1788_;
goto v___jp_1790_;
}
else
{
lean_object* v_inheritedTraceOptions_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; uint8_t v___x_1839_; 
v_inheritedTraceOptions_1836_ = lean_ctor_get(v_toCold_1833_, 11);
v___x_1837_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__9));
v___x_1838_ = lean_obj_once(&l_Lean_MVarId_applyRflAndAndIntro___closed__12, &l_Lean_MVarId_applyRflAndAndIntro___closed__12_once, _init_l_Lean_MVarId_applyRflAndAndIntro___closed__12);
v___x_1839_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1836_, v_options_1834_, v___x_1838_);
if (v___x_1839_ == 0)
{
v___y_1791_ = v_a_1832_;
v___y_1792_ = v_a_1785_;
v___y_1793_ = v_a_1786_;
v___y_1794_ = v_a_1787_;
v___y_1795_ = v_a_1788_;
goto v___jp_1790_;
}
else
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___y_1843_; uint8_t v___y_1844_; 
v___x_1840_ = lean_obj_once(&l_Lean_MVarId_applyRflAndAndIntro___closed__14, &l_Lean_MVarId_applyRflAndAndIntro___closed__14_once, _init_l_Lean_MVarId_applyRflAndAndIntro___closed__14);
lean_inc_ref(v_a_1832_);
v___x_1841_ = l_Lean_MessageData_ofExpr(v_a_1832_);
v___x_1842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1840_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1(v___x_1837_, v___x_1842_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_);
v___y_1843_ = _res.v0;
v___y_1844_ = _res.v1;
}
if (v___y_1844_ == 0)
{
lean_dec(v___y_1843_);
v___y_1791_ = v_a_1832_;
v___y_1792_ = v_a_1785_;
v___y_1793_ = v_a_1786_;
v___y_1794_ = v_a_1787_;
v___y_1795_ = v_a_1788_;
goto v___jp_1790_;
}
else
{
lean_dec_ref(v_a_1832_);
lean_dec(v_mvar_1784_);
struct lean_results_1 _res = {v___y_1843_, v___y_1844_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_applyRflAndAndIntro___boxed(lean_object* v_mvar_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_){
_start:
{
lean_object* v_res_1861_; 
{
struct lean_results_1 _res = l_Lean_MVarId_applyRflAndAndIntro(v_mvar_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_);
v_res_1861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1861_, 0, _res.v0);
}
lean_dec(v_a_1859_);
lean_dec_ref(v_a_1858_);
lean_dec(v_a_1857_);
lean_dec_ref(v_a_1856_);
return v_res_1861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0(lean_object* v_mvarId_1862_, lean_object* v_val_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___redArg(v_mvarId_1862_, v_val_1863_, v___y_1865_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0___boxed(lean_object* v_mvarId_1871_, lean_object* v_val_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v_res_1878_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_applyRflAndAndIntro_spec__0(v_mvarId_1871_, v_val_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
v_res_1878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1878_, 0, _res.v0);
}
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
return v_res_1878_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg(lean_object* v_goal_1879_, lean_object* v_k_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_){
_start:
{
lean_object* v___x_1886_; uint8_t v___x_1887_; lean_object* v___x_1888_; lean_object* v___y_1889_; uint8_t v___y_1890_; 
v___x_1886_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__10___closed__1);
v___x_1887_ = 0;
v___x_1888_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1886_, v___x_1887_, v___x_1888_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_);
v___y_1889_ = _res.v0;
v___y_1890_ = _res.v1;
}
if (v___y_1890_ == 0)
{
lean_object* v_u_1891_; lean_object* v_00_u03c3s_1892_; lean_object* v_hyps_1893_; lean_object* v_target_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; 
v_u_1891_ = lean_ctor_get(v_goal_1879_, 0);
lean_inc(v_u_1891_);
v_00_u03c3s_1892_ = lean_ctor_get(v_goal_1879_, 1);
lean_inc_ref_n(v_00_u03c3s_1892_, 2);
v_hyps_1893_ = lean_ctor_get(v_goal_1879_, 2);
lean_inc_ref(v_hyps_1893_);
v_target_1894_ = lean_ctor_get(v_goal_1879_, 3);
lean_inc_ref_n(v_target_1894_, 2);
lean_dec_ref(v_goal_1879_);
v___x_1895_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureCore___redArg___lam__9___closed__5));
v___x_1896_ = lean_box(0);
v___x_1897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1897_, 0, v_u_1891_);
lean_ctor_set(v___x_1897_, 1, v___x_1896_);
lean_inc_ref(v___x_1897_);
v___x_1898_ = l_Lean_mkConst(v___x_1895_, v___x_1897_);
lean_inc(v___y_1889_);
v___x_1899_ = l_Lean_mkApp3(v___x_1898_, v_00_u03c3s_1892_, v_target_1894_, v___y_1889_);
v___x_1900_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_1899_, v___x_1900_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_);
v___y_1901_ = _res.v0;
v___y_1902_ = _res.v1;
}
if (v___y_1902_ == 0)
{
lean_object* v___x_1903_; 
lean_inc(v___y_1884_);
lean_inc_ref(v___y_1883_);
lean_inc(v___y_1882_);
lean_inc_ref(v___y_1881_);
lean_inc(v___y_1889_);
v___x_1903_ = lean_apply_6(v_k_1880_, v___y_1889_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, lean_box(0));
if (lean_ptr_tag(v___x_1903_) == 0)
{
lean_object* v_a_1904_; 
v_a_1904_ = lean_ctor_get(v___x_1903_, 0);
lean_inc(v_a_1904_);
if (!lean_is_scalar(v_a_1904_))
{
lean_object* v_val_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1925_; 
lean_dec_ref_known(v___x_1903_, 1);
v_val_1905_ = lean_ctor_get(v_a_1904_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_a_1904_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1907_ = v_a_1904_;
v_isShared_1908_ = v_isSharedCheck_1925_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_val_1905_);
lean_dec(v_a_1904_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1925_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v_fst_1909_; lean_object* v_snd_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1924_; 
v_fst_1909_ = lean_ctor_get(v_val_1905_, 0);
v_snd_1910_ = lean_ctor_get(v_val_1905_, 1);
v_isSharedCheck_1924_ = !lean_is_exclusive(v_val_1905_);
if (v_isSharedCheck_1924_ == 0)
{
v___x_1912_ = v_val_1905_;
v_isShared_1913_ = v_isSharedCheck_1924_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_snd_1910_);
lean_inc(v_fst_1909_);
lean_dec(v_val_1905_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1924_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v_prf_1916_; lean_object* v___x_1918_; 
v___x_1914_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro_spec__0___redArg___closed__0));
v___x_1915_ = l_Lean_mkConst(v___x_1914_, v___x_1897_);
v_prf_1916_ = l_Lean_mkApp6(v___x_1915_, v_00_u03c3s_1892_, v_hyps_1893_, v_target_1894_, v___y_1889_, v___y_1901_, v_snd_1910_);
if (v_isShared_1913_ == 0)
{
lean_ctor_set(v___x_1912_, 1, v_prf_1916_);
v___x_1918_ = v___x_1912_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v_fst_1909_);
lean_ctor_set(v_reuseFailAlloc_1923_, 1, v_prf_1916_);
v___x_1918_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1920_; 
if (v_isShared_1908_ == 0)
{
lean_ctor_set(v___x_1907_, 0, v___x_1918_);
v___x_1920_ = v___x_1907_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1918_);
v___x_1920_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
uint8_t v_tag_1921_; 
v_tag_1921_ = 0;
struct lean_results_1 _res = {v___x_1920_, v_tag_1921_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_1901_);
lean_dec_ref_known(v___x_1897_, 2);
lean_dec_ref(v_target_1894_);
lean_dec_ref(v_hyps_1893_);
lean_dec_ref(v_00_u03c3s_1892_);
lean_dec(v___y_1889_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1903_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1903_);
lean_dec_ref(v___x_1903_);
return _res;
}
}
else
{
lean_dec(v___y_1901_);
lean_dec_ref_known(v___x_1897_, 2);
lean_dec_ref(v_target_1894_);
lean_dec_ref(v_hyps_1893_);
lean_dec_ref(v_00_u03c3s_1892_);
lean_dec(v___y_1889_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1903_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1903_);
lean_dec_ref(v___x_1903_);
return _res;
}
}
else
{
uint8_t v_tag_1926_; 
lean_dec_ref_known(v___x_1897_, 2);
lean_dec_ref(v_target_1894_);
lean_dec_ref(v_hyps_1893_);
lean_dec_ref(v_00_u03c3s_1892_);
lean_dec(v___y_1889_);
lean_dec_ref(v_k_1880_);
v_tag_1926_ = 1;
struct lean_results_1 _res = {v___y_1901_, v_tag_1926_};
return _res;
}
}
else
{
uint8_t v_tag_1927_; 
lean_dec_ref(v_k_1880_);
lean_dec_ref(v_goal_1879_);
v_tag_1927_ = 1;
struct lean_results_1 _res = {v___y_1889_, v_tag_1927_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg___boxed(lean_object* v_goal_1928_, lean_object* v_k_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg(v_goal_1928_, v_k_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v_res_1935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1935_, 0, _res.v0);
}
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
return v_res_1935_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1(lean_object* v_00_u03b1_1936_, lean_object* v_goal_1937_, lean_object* v_k_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_){
_start:
{
return l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg(v_goal_1937_, v_k_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___boxed(lean_object* v_00_u03b1_1946_, lean_object* v_goal_1947_, lean_object* v_k_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v_res_1954_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1(v_00_u03b1_1946_, v_goal_1947_, v_k_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_);
v_res_1954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1954_, 0, _res.v0);
}
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
return v_res_1954_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0(lean_object* v_cls_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v_toCold_1961_; lean_object* v_options_1962_; uint8_t v_hasTrace_1963_; 
v_toCold_1961_ = lean_ctor_get(v___y_1958_, 0);
v_options_1962_ = lean_ctor_get(v_toCold_1961_, 2);
v_hasTrace_1963_ = lean_ctor_get_uint8(v_options_1962_, sizeof(void*)*1);
if (v_hasTrace_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v___x_1965_; uint8_t v_tag_1966_; 
lean_dec(v_cls_1955_);
v___x_1964_ = lean_box(v_hasTrace_1963_);
v___x_1965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1965_, 0, v___x_1964_);
v_tag_1966_ = 0;
struct lean_results_1 _res = {v___x_1965_, v_tag_1966_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; uint8_t v_tag_1973_; 
v_inheritedTraceOptions_1967_ = lean_ctor_get(v_toCold_1961_, 11);
v___x_1968_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__11));
v___x_1969_ = l_Lean_Name_append(v___x_1968_, v_cls_1955_);
v___x_1970_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1967_, v_options_1962_, v___x_1969_);
lean_dec(v___x_1969_);
v___x_1971_ = lean_box(v___x_1970_);
v___x_1972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1971_);
v_tag_1973_ = 0;
struct lean_results_1 _res = {v___x_1972_, v_tag_1973_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0___boxed(lean_object* v_cls_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v_res_1980_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0(v_cls_1974_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
v_res_1980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1980_, 0, _res.v0);
}
lean_dec(v___y_1978_);
lean_dec_ref(v___y_1977_);
lean_dec(v___y_1976_);
lean_dec_ref(v___y_1975_);
return v_res_1980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0(lean_object* v_cls_1983_, lean_object* v_msg_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_ref_1990_; lean_object* v___y_1991_; uint8_t v___y_1992_; lean_object* v___x_1993_; lean_object* v_traceState_1994_; lean_object* v_env_1995_; lean_object* v_nextMacroScope_1996_; lean_object* v_ngen_1997_; lean_object* v_auxDeclNGen_1998_; lean_object* v_cache_1999_; lean_object* v_recordedDeps_2000_; lean_object* v_messages_2001_; lean_object* v_infoState_2002_; lean_object* v_snapshotTasks_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2031_; 
v_ref_1990_ = lean_ctor_get(v___y_1987_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1_spec__1(v_msg_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v___y_1991_ = _res.v0;
v___y_1992_ = _res.v1;
}
v___x_1993_ = lean_st_ref_take(v___y_1988_);
v_traceState_1994_ = lean_ctor_get(v___x_1993_, 4);
v_env_1995_ = lean_ctor_get(v___x_1993_, 0);
v_nextMacroScope_1996_ = lean_ctor_get(v___x_1993_, 1);
v_ngen_1997_ = lean_ctor_get(v___x_1993_, 2);
v_auxDeclNGen_1998_ = lean_ctor_get(v___x_1993_, 3);
v_cache_1999_ = lean_ctor_get(v___x_1993_, 5);
v_recordedDeps_2000_ = lean_ctor_get(v___x_1993_, 6);
v_messages_2001_ = lean_ctor_get(v___x_1993_, 7);
v_infoState_2002_ = lean_ctor_get(v___x_1993_, 8);
v_snapshotTasks_2003_ = lean_ctor_get(v___x_1993_, 9);
v_isSharedCheck_2031_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2005_ = v___x_1993_;
v_isShared_2006_ = v_isSharedCheck_2031_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_snapshotTasks_2003_);
lean_inc(v_infoState_2002_);
lean_inc(v_messages_2001_);
lean_inc(v_recordedDeps_2000_);
lean_inc(v_cache_1999_);
lean_inc(v_traceState_1994_);
lean_inc(v_auxDeclNGen_1998_);
lean_inc(v_ngen_1997_);
lean_inc(v_nextMacroScope_1996_);
lean_inc(v_env_1995_);
lean_dec(v___x_1993_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2031_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
uint64_t v_tid_2007_; lean_object* v_traces_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2030_; 
v_tid_2007_ = lean_ctor_get_uint64(v_traceState_1994_, sizeof(void*)*1);
v_traces_2008_ = lean_ctor_get(v_traceState_1994_, 0);
v_isSharedCheck_2030_ = !lean_is_exclusive(v_traceState_1994_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2010_ = v_traceState_1994_;
v_isShared_2011_ = v_isSharedCheck_2030_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_traces_2008_);
lean_dec(v_traceState_1994_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2030_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2012_; double v___x_2013_; uint8_t v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2012_ = lean_box(0);
v___x_2013_ = lean_float_of_bits(0ULL);
v___x_2014_ = 0;
v___x_2015_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__0));
v___x_2016_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2016_, 0, v_cls_1983_);
lean_ctor_set(v___x_2016_, 1, v___x_2012_);
lean_ctor_set(v___x_2016_, 2, v___x_2015_);
lean_ctor_set_float(v___x_2016_, sizeof(void*)*3, v___x_2013_);
lean_ctor_set_float(v___x_2016_, sizeof(void*)*3 + 8, v___x_2013_);
lean_ctor_set_uint8(v___x_2016_, sizeof(void*)*3 + 16, v___x_2014_);
v___x_2017_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_MVarId_applyRflAndAndIntro_spec__1___closed__1));
v___x_2018_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2016_);
lean_ctor_set(v___x_2018_, 1, v___y_1991_);
lean_ctor_set(v___x_2018_, 2, v___x_2017_);
lean_inc(v_ref_1990_);
v___x_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_ref_1990_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
v___x_2020_ = l_Lean_PersistentArray_push___redArg(v_traces_2008_, v___x_2019_);
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 0, v___x_2020_);
v___x_2022_ = v___x_2010_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_2020_);
lean_ctor_set_uint64(v_reuseFailAlloc_2029_, sizeof(void*)*1, v_tid_2007_);
v___x_2022_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2024_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 4, v___x_2022_);
v___x_2024_ = v___x_2005_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_env_1995_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_nextMacroScope_1996_);
lean_ctor_set(v_reuseFailAlloc_2028_, 2, v_ngen_1997_);
lean_ctor_set(v_reuseFailAlloc_2028_, 3, v_auxDeclNGen_1998_);
lean_ctor_set(v_reuseFailAlloc_2028_, 4, v___x_2022_);
lean_ctor_set(v_reuseFailAlloc_2028_, 5, v_cache_1999_);
lean_ctor_set(v_reuseFailAlloc_2028_, 6, v_recordedDeps_2000_);
lean_ctor_set(v_reuseFailAlloc_2028_, 7, v_messages_2001_);
lean_ctor_set(v_reuseFailAlloc_2028_, 8, v_infoState_2002_);
lean_ctor_set(v_reuseFailAlloc_2028_, 9, v_snapshotTasks_2003_);
v___x_2024_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; uint8_t v_tag_2027_; 
v___x_2025_ = lean_st_ref_put(v___y_1988_, v___x_2024_);
v___x_2026_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0___closed__0));
v_tag_2027_ = 0;
struct lean_results_1 _res = {v___x_2026_, v_tag_2027_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0___boxed(lean_object* v_cls_2032_, lean_object* v_msg_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
lean_object* v_res_2039_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0(v_cls_2032_, v_msg_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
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
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2041_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__0));
v___x_2042_ = l_Lean_stringToMessageData(v___x_2041_);
return v___x_2042_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__2));
v___x_2045_ = l_Lean_stringToMessageData(v___x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1(lean_object* v_cls_2046_, lean_object* v___f_2047_, lean_object* v_00_u03c6_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_){
_start:
{
lean_object* v___y_2055_; lean_object* v___x_2084_; 
lean_inc(v___y_2052_);
lean_inc_ref(v___y_2051_);
lean_inc(v___y_2050_);
lean_inc_ref(v___y_2049_);
v___x_2084_ = lean_apply_5(v___f_2047_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, lean_box(0));
if (lean_ptr_tag(v___x_2084_) == 0)
{
lean_object* v_a_2085_; 
v_a_2085_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_a_2085_);
lean_dec_ref_known(v___x_2084_, 1);
if (!lean_is_scalar(v_a_2085_))
{
lean_object* v_val_2088_; uint8_t v___x_2089_; 
v_val_2088_ = lean_ctor_get(v_a_2085_, 0);
lean_inc(v_val_2088_);
lean_dec_ref_known(v_a_2085_, 1);
v___x_2089_ = lean_unbox(v_val_2088_);
lean_dec(v_val_2088_);
if (v___x_2089_ == 0)
{
goto v___jp_2060_;
}
else
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
v___x_2090_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__3);
lean_inc_ref(v_00_u03c6_2048_);
v___x_2091_ = l_Lean_MessageData_ofExpr(v_00_u03c6_2048_);
v___x_2092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2090_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
lean_inc(v_cls_2046_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0(v_cls_2046_, v___x_2092_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
lean_dec(v___y_2093_);
goto v___jp_2060_;
}
else
{
uint8_t v_tag_2095_; 
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v_tag_2095_ = 1;
struct lean_results_1 _res = {v___y_2093_, v_tag_2095_};
return _res;
}
}
}
else
{
lean_object* v___x_2086_; uint8_t v_tag_2087_; 
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v___x_2086_ = lean_box(0);
v_tag_2087_ = 0;
struct lean_results_1 _res = {v___x_2086_, v_tag_2087_};
return _res;
}
}
else
{
lean_object* v_a_2096_; uint8_t v_tag_2097_; 
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v_a_2096_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_a_2096_);
lean_dec_ref_known(v___x_2084_, 1);
v_tag_2097_ = 1;
struct lean_results_1 _res = {v_a_2096_, v_tag_2097_};
return _res;
}
v___jp_2054_:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; uint8_t v_tag_2059_; 
v___x_2056_ = lean_box(0);
v___x_2057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2056_);
lean_ctor_set(v___x_2057_, 1, v___y_2055_);
v___x_2058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2057_);
v_tag_2059_ = 0;
struct lean_results_1 _res = {v___x_2058_, v_tag_2059_};
return _res;
}
v___jp_2060_:
{
lean_object* v___x_2061_; uint8_t v___x_2062_; lean_object* v___x_2063_; lean_object* v___y_2064_; uint8_t v___y_2065_; 
lean_inc_ref(v_00_u03c6_2048_);
v___x_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2061_, 0, v_00_u03c6_2048_);
v___x_2062_ = 0;
v___x_2063_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_2061_, v___x_2062_, v___x_2063_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
if (v___y_2065_ == 0)
{
lean_object* v___x_2066_; lean_object* v___y_2067_; uint8_t v___y_2068_; 
v___x_2066_ = l_Lean_Expr_mvarId_x21(v___y_2064_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyRflAndAndIntro(v___x_2066_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v___y_2067_ = _res.v0;
v___y_2068_ = _res.v1;
}
if (v___y_2068_ == 0)
{
lean_object* v_toCold_2069_; lean_object* v_options_2070_; uint8_t v_hasTrace_2071_; 
lean_dec(v___y_2067_);
v_toCold_2069_ = lean_ctor_get(v___y_2051_, 0);
v_options_2070_ = lean_ctor_get(v_toCold_2069_, 2);
v_hasTrace_2071_ = lean_ctor_get_uint8(v_options_2070_, sizeof(void*)*1);
if (v_hasTrace_2071_ == 0)
{
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v___y_2055_ = v___y_2064_;
goto v___jp_2054_;
}
else
{
lean_object* v_inheritedTraceOptions_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; 
v_inheritedTraceOptions_2072_ = lean_ctor_get(v_toCold_2069_, 11);
v___x_2073_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__11));
lean_inc(v_cls_2046_);
v___x_2074_ = l_Lean_Name_append(v___x_2073_, v_cls_2046_);
v___x_2075_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2072_, v_options_2070_, v___x_2074_);
lean_dec(v___x_2074_);
if (v___x_2075_ == 0)
{
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v___y_2055_ = v___y_2064_;
goto v___jp_2054_;
}
else
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___y_2079_; uint8_t v___y_2080_; 
v___x_2076_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__1, &l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__1_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___closed__1);
v___x_2077_ = l_Lean_MessageData_ofExpr(v_00_u03c6_2048_);
v___x_2078_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2076_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0(v_cls_2046_, v___x_2078_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v___y_2079_ = _res.v0;
v___y_2080_ = _res.v1;
}
if (v___y_2080_ == 0)
{
lean_dec(v___y_2079_);
v___y_2055_ = v___y_2064_;
goto v___jp_2054_;
}
else
{
uint8_t v_tag_2081_; 
lean_dec(v___y_2064_);
v_tag_2081_ = 1;
struct lean_results_1 _res = {v___y_2079_, v_tag_2081_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2082_; 
lean_dec(v___y_2064_);
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v_tag_2082_ = 1;
struct lean_results_1 _res = {v___y_2067_, v_tag_2082_};
return _res;
}
}
else
{
uint8_t v_tag_2083_; 
lean_dec_ref(v_00_u03c6_2048_);
lean_dec(v_cls_2046_);
v_tag_2083_ = 1;
struct lean_results_1 _res = {v___y_2064_, v_tag_2083_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1___boxed(lean_object* v_cls_2098_, lean_object* v___f_2099_, lean_object* v_00_u03c6_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
lean_object* v_res_2106_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__1(v_cls_2098_, v___f_2099_, v_00_u03c6_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_);
v_res_2106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2106_, 0, _res.v0);
}
lean_dec(v___y_2104_);
lean_dec_ref(v___y_2103_);
lean_dec(v___y_2102_);
lean_dec_ref(v___y_2101_);
return v_res_2106_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__3(void){
_start:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__2));
v___x_2114_ = l_Lean_stringToMessageData(v___x_2113_);
return v___x_2114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro(lean_object* v_goal_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
lean_object* v_cls_2124_; lean_object* v___f_2125_; lean_object* v___y_2127_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; lean_object* v___y_2147_; uint8_t v___y_2148_; lean_object* v_val_2149_; uint8_t v___x_2150_; 
v_cls_2124_ = ((lean_object*)(l_Lean_MVarId_applyRflAndAndIntro___closed__9));
v___f_2125_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__1));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___lam__0(v_cls_2124_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_);
v___y_2147_ = _res.v0;
v___y_2148_ = _res.v1;
}
v_val_2149_ = lean_ctor_get(v___y_2147_, 0);
lean_inc(v_val_2149_);
lean_dec(v___y_2147_);
v___x_2150_ = lean_unbox(v_val_2149_);
lean_dec(v_val_2149_);
if (v___x_2150_ == 0)
{
v___y_2127_ = v_a_2116_;
v___y_2128_ = v_a_2117_;
v___y_2129_ = v_a_2118_;
v___y_2130_ = v_a_2119_;
goto v___jp_2126_;
}
else
{
lean_object* v_target_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___y_2155_; uint8_t v___y_2156_; 
v_target_2151_ = lean_ctor_get(v_goal_2115_, 3);
v___x_2152_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__3, &l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__3_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___closed__3);
lean_inc_ref(v_target_2151_);
v___x_2153_ = l_Lean_MessageData_ofExpr(v_target_2151_);
v___x_2154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2152_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__0(v_cls_2124_, v___x_2154_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_);
v___y_2155_ = _res.v0;
v___y_2156_ = _res.v1;
}
if (v___y_2156_ == 0)
{
lean_dec(v___y_2155_);
v___y_2127_ = v_a_2116_;
v___y_2128_ = v_a_2117_;
v___y_2129_ = v_a_2118_;
v___y_2130_ = v_a_2119_;
goto v___jp_2126_;
}
else
{
uint8_t v_tag_2157_; 
lean_dec_ref(v_goal_2115_);
v_tag_2157_ = 1;
struct lean_results_1 _res = {v___y_2155_, v_tag_2157_};
return _res;
}
}
v___jp_2121_:
{
lean_object* v___x_2122_; uint8_t v_tag_2123_; 
v___x_2122_ = lean_box(0);
v_tag_2123_ = 0;
struct lean_results_1 _res = {v___x_2122_, v_tag_2123_};
return _res;
}
v___jp_2126_:
{
lean_object* v___y_2131_; uint8_t v___y_2132_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg(v_goal_2115_, v___f_2125_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
v___y_2131_ = _res.v0;
v___y_2132_ = _res.v1;
}
if (v___y_2132_ == 0)
{
if (!lean_is_scalar(v___y_2131_))
{
lean_object* v_val_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2142_; 
v_val_2133_ = lean_ctor_get(v___y_2131_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___y_2131_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2135_ = v___y_2131_;
v_isShared_2136_ = v_isSharedCheck_2142_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_val_2133_);
lean_dec(v___y_2131_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2142_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v_snd_2137_; lean_object* v___x_2139_; 
v_snd_2137_ = lean_ctor_get(v_val_2133_, 1);
lean_inc(v_snd_2137_);
lean_dec(v_val_2133_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 0, v_snd_2137_);
v___x_2139_ = v___x_2135_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v_snd_2137_);
v___x_2139_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
uint8_t v_tag_2140_; 
v_tag_2140_ = 0;
struct lean_results_1 _res = {v___x_2139_, v_tag_2140_};
return _res;
}
}
}
else
{
goto v___jp_2121_;
}
}
else
{
uint8_t v___x_2143_; 
v___x_2143_ = l_Lean_Exception_isInterrupt(v___y_2131_);
if (v___x_2143_ == 0)
{
uint8_t v___x_2144_; 
lean_inc(v___y_2131_);
v___x_2144_ = l_Lean_Exception_isRuntime(v___y_2131_);
if (v___x_2144_ == 0)
{
lean_dec(v___y_2131_);
goto v___jp_2121_;
}
else
{
uint8_t v_tag_2145_; 
v_tag_2145_ = 1;
struct lean_results_1 _res = {v___y_2131_, v_tag_2145_};
return _res;
}
}
else
{
uint8_t v_tag_2146_; 
v_tag_2146_ = 1;
struct lean_results_1 _res = {v___y_2131_, v_tag_2146_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro___boxed(lean_object* v_goal_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v_res_2164_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro(v_goal_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_);
v_res_2164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2164_, 0, _res.v0);
}
lean_dec(v_a_2162_);
lean_dec_ref(v_a_2161_);
lean_dec(v_a_2160_);
lean_dec_ref(v_a_2159_);
return v_res_2164_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__0(uint8_t v___x_2165_, lean_object* v_x_2166_){
_start:
{
return v___x_2165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__0___boxed(lean_object* v___x_2167_, lean_object* v_x_2168_){
_start:
{
uint8_t v___x_7124__boxed_2169_; uint8_t v_res_2170_; lean_object* v_r_2171_; 
v___x_7124__boxed_2169_ = lean_unbox(v___x_2167_);
v_res_2170_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__0(v___x_7124__boxed_2169_, v_x_2168_);
lean_dec(v_x_2168_);
v_r_2171_ = lean_box(v_res_2170_);
return v_r_2171_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__4(void){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2181_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_2182_ = lean_box(1);
v___x_2183_ = lean_box(0);
v___x_2184_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2183_);
lean_ctor_set(v___x_2184_, 1, v___x_2182_);
lean_ctor_set(v___x_2184_, 2, v___x_2183_);
lean_ctor_set(v___x_2184_, 3, v___x_2183_);
lean_ctor_set(v___x_2184_, 4, v___x_2183_);
lean_ctor_set(v___x_2184_, 5, v___x_2182_);
lean_ctor_set(v___x_2184_, 6, v___x_2183_);
lean_ctor_set(v___x_2184_, 7, v___x_2182_);
lean_ctor_set(v___x_2184_, 8, v___x_2181_);
return v___x_2184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1(lean_object* v_00_u03c6_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
lean_object* v___x_2191_; uint8_t v___x_2192_; lean_object* v___x_2193_; lean_object* v___y_2194_; uint8_t v___y_2195_; 
v___x_2191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2191_, 0, v_00_u03c6_2185_);
v___x_2192_ = 0;
v___x_2193_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_2191_, v___x_2192_, v___x_2193_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_);
v___y_2194_ = _res.v0;
v___y_2195_ = _res.v1;
}
if (v___y_2195_ == 0)
{
lean_object* v___x_2201_; lean_object* v___y_2202_; uint8_t v___y_2203_; 
v___x_2201_ = l_Lean_Expr_mvarId_x21(v___y_2194_);
lean_inc(v___x_2201_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyRflAndAndIntro(v___x_2201_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_);
v___y_2202_ = _res.v0;
v___y_2203_ = _res.v1;
}
if (v___y_2203_ == 0)
{
lean_dec(v___y_2202_);
lean_dec(v___x_2201_);
goto v___jp_2196_;
}
else
{
uint8_t v___x_2204_; 
v___x_2204_ = l_Lean_Exception_isInterrupt(v___y_2202_);
if (v___x_2204_ == 0)
{
uint8_t v___x_2205_; 
lean_inc(v___y_2202_);
v___x_2205_ = l_Lean_Exception_isRuntime(v___y_2202_);
if (v___x_2205_ == 0)
{
lean_object* v_ref_2206_; lean_object* v___x_2207_; lean_object* v___f_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; uint8_t v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___y_2221_; uint8_t v___y_2222_; 
lean_dec(v___y_2202_);
v_ref_2206_ = lean_ctor_get(v___y_2188_, 2);
v___x_2207_ = lean_box(v___x_2205_);
v___f_2208_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2208_, 0, v___x_2207_);
v___x_2209_ = l_Lean_SourceInfo_fromRef(v_ref_2206_, v___x_2205_);
v___x_2210_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__1));
v___x_2211_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__2));
lean_inc(v___x_2209_);
v___x_2212_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2209_);
lean_ctor_set(v___x_2212_, 1, v___x_2211_);
v___x_2213_ = l_Lean_Syntax_node1(v___x_2209_, v___x_2210_, v___x_2212_);
v___x_2214_ = lean_box(0);
v___x_2215_ = lean_box(0);
v___x_2216_ = 1;
v___x_2217_ = lean_box(1);
v___x_2218_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__3));
v___x_2219_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_2219_, 0, v___x_2214_);
lean_ctor_set(v___x_2219_, 1, v___x_2215_);
lean_ctor_set(v___x_2219_, 2, v___x_2214_);
lean_ctor_set(v___x_2219_, 3, v___f_2208_);
lean_ctor_set(v___x_2219_, 4, v___x_2217_);
lean_ctor_set(v___x_2219_, 5, v___x_2217_);
lean_ctor_set(v___x_2219_, 6, v___x_2214_);
lean_ctor_set(v___x_2219_, 7, v___x_2218_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8, v___x_2216_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 1, v___x_2216_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 2, v___x_2216_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 3, v___x_2216_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 4, v___x_2205_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 5, v___x_2205_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 6, v___x_2205_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 7, v___x_2205_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 8, v___x_2216_);
lean_ctor_set_uint8(v___x_2219_, sizeof(void*)*8 + 9, v___x_2205_);
v___x_2220_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__4, &l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__4_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___closed__4);
{
struct lean_results_1 _res = l_Lean_Elab_runTactic(v___x_2201_, v___x_2213_, v___x_2219_, v___x_2220_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_);
v___y_2221_ = _res.v0;
v___y_2222_ = _res.v1;
}
if (v___y_2222_ == 0)
{
lean_object* v_fst_2223_; 
v_fst_2223_ = lean_ctor_get(v___y_2221_, 0);
lean_inc(v_fst_2223_);
lean_dec(v___y_2221_);
if (lean_obj_tag(v_fst_2223_) == 0)
{
goto v___jp_2196_;
}
else
{
uint8_t v_tag_2224_; 
lean_dec(v_fst_2223_);
lean_dec(v___y_2194_);
v_tag_2224_ = 0;
struct lean_results_1 _res = {v___x_2214_, v_tag_2224_};
return _res;
}
}
else
{
uint8_t v_tag_2225_; 
lean_dec(v___y_2194_);
v_tag_2225_ = 1;
struct lean_results_1 _res = {v___y_2221_, v_tag_2225_};
return _res;
}
}
else
{
uint8_t v_tag_2226_; 
lean_dec(v___x_2201_);
lean_dec(v___y_2194_);
v_tag_2226_ = 1;
struct lean_results_1 _res = {v___y_2202_, v_tag_2226_};
return _res;
}
}
else
{
uint8_t v_tag_2227_; 
lean_dec(v___x_2201_);
lean_dec(v___y_2194_);
v_tag_2227_ = 1;
struct lean_results_1 _res = {v___y_2202_, v_tag_2227_};
return _res;
}
}
v___jp_2196_:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; uint8_t v_tag_2200_; 
v___x_2197_ = lean_box(0);
v___x_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2197_);
lean_ctor_set(v___x_2198_, 1, v___y_2194_);
v___x_2199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2199_, 0, v___x_2198_);
v_tag_2200_ = 0;
struct lean_results_1 _res = {v___x_2199_, v_tag_2200_};
return _res;
}
}
else
{
uint8_t v_tag_2228_; 
v_tag_2228_ = 1;
struct lean_results_1 _res = {v___y_2194_, v_tag_2228_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1___boxed(lean_object* v_00_u03c6_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v_res_2235_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___lam__1(v_00_u03c6_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v_res_2235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2235_, 0, _res.v0);
}
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
return v_res_2235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial(lean_object* v_goal_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_){
_start:
{
lean_object* v___f_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; 
v___f_2246_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_mPureIntroCore___at___00Lean_Elab_Tactic_Do_ProofMode_MGoal_pureRflAndAndIntro_spec__1___redArg(v_goal_2237_, v___f_2246_, v_a_2238_, v_a_2239_, v_a_2240_, v_a_2241_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
if (v___y_2248_ == 0)
{
if (!lean_is_scalar(v___y_2247_))
{
lean_object* v_val_2249_; lean_object* v___x_2251_; uint8_t v_isShared_2252_; uint8_t v_isSharedCheck_2258_; 
v_val_2249_ = lean_ctor_get(v___y_2247_, 0);
v_isSharedCheck_2258_ = !lean_is_exclusive(v___y_2247_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2251_ = v___y_2247_;
v_isShared_2252_ = v_isSharedCheck_2258_;
goto v_resetjp_2250_;
}
else
{
lean_inc(v_val_2249_);
lean_dec(v___y_2247_);
v___x_2251_ = lean_box(0);
v_isShared_2252_ = v_isSharedCheck_2258_;
goto v_resetjp_2250_;
}
v_resetjp_2250_:
{
lean_object* v_snd_2253_; lean_object* v___x_2255_; 
v_snd_2253_ = lean_ctor_get(v_val_2249_, 1);
lean_inc(v_snd_2253_);
lean_dec(v_val_2249_);
if (v_isShared_2252_ == 0)
{
lean_ctor_set(v___x_2251_, 0, v_snd_2253_);
v___x_2255_ = v___x_2251_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v_snd_2253_);
v___x_2255_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
uint8_t v_tag_2256_; 
v_tag_2256_ = 0;
struct lean_results_1 _res = {v___x_2255_, v_tag_2256_};
return _res;
}
}
}
else
{
goto v___jp_2243_;
}
}
else
{
uint8_t v___x_2259_; 
v___x_2259_ = l_Lean_Exception_isInterrupt(v___y_2247_);
if (v___x_2259_ == 0)
{
uint8_t v___x_2260_; 
lean_inc(v___y_2247_);
v___x_2260_ = l_Lean_Exception_isRuntime(v___y_2247_);
if (v___x_2260_ == 0)
{
lean_dec(v___y_2247_);
goto v___jp_2243_;
}
else
{
uint8_t v_tag_2261_; 
v_tag_2261_ = 1;
struct lean_results_1 _res = {v___y_2247_, v_tag_2261_};
return _res;
}
}
else
{
uint8_t v_tag_2262_; 
v_tag_2262_ = 1;
struct lean_results_1 _res = {v___y_2247_, v_tag_2262_};
return _res;
}
}
v___jp_2243_:
{
lean_object* v___x_2244_; uint8_t v_tag_2245_; 
v___x_2244_ = lean_box(0);
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial___boxed(lean_object* v_goal_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_){
_start:
{
lean_object* v_res_2269_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_pureTrivial(v_goal_2263_, v_a_2264_, v_a_2265_, v_a_2266_, v_a_2267_);
v_res_2269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2269_, 0, _res.v0);
}
lean_dec(v_a_2267_);
lean_dec_ref(v_a_2266_);
lean_dec(v_a_2265_);
lean_dec_ref(v_a_2264_);
return v_res_2269_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Meta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Rfl(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Pure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rfl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPure___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPure__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Pure_0__Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMPureIntro__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_ProofMode_Pure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Meta(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Rfl(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Pure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Do_ProofMode_MGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Rfl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Pure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_ProofMode_Pure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_ProofMode_Pure(builtin);
}
#ifdef __cplusplus
}
#endif
