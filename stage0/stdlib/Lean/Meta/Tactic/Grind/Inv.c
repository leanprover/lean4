// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Inv
// Imports: public import Lean.Meta.Tactic.Grind.Types import Init.Grind.Util import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Sym.Canon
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getExprs___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_equal(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ENode_isRoot(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getLitKind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getTarget_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getNext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint64_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isRoot___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getParents___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ParentSet_isEmpty(lean_object*);
lean_object* l_Lean_Meta_Grind_ParentSet_elems(lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getRoot_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqc(lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isBVar(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_useFunCC___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isMatchCond(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Canon_normNumLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqcs(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_mkEqHEqProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Grind_grind_debug_proofs;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_checkInvariants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.Tactic.Grind.Inv"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkEqc"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "assertion violation: isSameExpr n root.self\n    -- Go to next element\n    "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__3;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 173, .m_capacity = 173, .m_length = 172, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.324.0 )\n    -- Starting at `curr`, following the `target\?` field leads to `root`.\n    "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__4_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 306, .m_capacity = 306, .m_length = 305, .m_data = "assertion violation: isSameExpr ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.63.0 ) root.self\n    -- Check congruence root. Literals are not in the congruence table: given `x = 1`, the term `-1`\n    -- is congruent to `-x`, but the satellite solvers are responsible for `-x = -1`.\n    "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__1;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 202, .m_capacity = 202, .m_length = 201, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.263.0 )\n    -- If the equivalence class does not have HEq proofs, then the types must be definitionally equal.\n    "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__3;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 114, .m_capacity = 114, .m_length = 113, .m_data = "assertion violation: isSameExpr e ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.684779629._hygCtx._hyg.216.0 )\n      "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__4_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: root.size == size\n\n"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "MatchCond"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__2_value),LEAN_SCALAR_PTR_LITERAL(109, 233, 187, 249, 156, 65, 204, 232)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkParents"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 100, .m_capacity = 100, .m_length = 99, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3145645808._hygCtx._hyg.476.0 )\n    "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__2;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 102, .m_capacity = 102, .m_length = 101, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3145645808._hygCtx._hyg.191.0 )\n      "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__3_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__4;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "e: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__5_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ", parent: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__7_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 105, .m_capacity = 105, .m_length = 104, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3145645808._hygCtx._hyg.520.0 ).isEmpty\n\n"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___boxed(lean_object**);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkPtrEqImpliesStructEq"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 40, .m_data = "assertion violation: !Expr.equal e₁ e₂\n\n"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__2;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 114, .m_capacity = 114, .m_length = 109, .m_data = "assertion violation: !isSameExpr e₁ e₂\n      -- and the two expressions must not be structurally equal\n      "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__3_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___boxed(lean_object**);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "proofs"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3_value_aux_1),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(25, 245, 48, 218, 201, 55, 112, 25)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__4_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__5_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "checked: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__7_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__8;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " = "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__9 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__9_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__10;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.Tactic.Grind.Inv.0.Lean.Meta.Grind.checkCongrTable"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 99, .m_capacity = 99, .m_length = 98, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3283713146._hygCtx._hyg.58.0 )\n    "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__2;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "`grind` internal error, stale congruence table entry"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__3_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__4;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "assertion violation: isSameExpr e e'\n\n"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__5_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Grind_checkInvariants_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Grind_checkInvariants_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Grind.checkInvariants"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Inv.3119225764._hygCtx._hyg.91.0 ).isNone\n      "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkInvariants(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkInvariants___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_checkInvariants___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_checkInvariants___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_checkInvariants(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_checkInvariants___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_28272__overap_15_; lean_object* v___x_16_; 
v___x_14_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0);
v___x_28272__overap_15_ = lean_panic_fn_borrowed(v___x_14_, v_msg_2_);
lean_inc(v___y_12_);
lean_inc_ref(v___y_11_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc(v___y_3_);
v___x_16_ = lean_apply_11(v___x_28272__overap_15_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_16_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_16_);
lean_dec_ref(v___x_16_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___boxed(lean_object* v_msg_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(v_msg_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec(v___y_18_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4(lean_object* v_msg_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_29005__overap_43_; lean_object* v___x_44_; 
v___x_42_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0);
v___x_29005__overap_43_ = lean_panic_fn_borrowed(v___x_42_, v_msg_30_);
lean_inc(v___y_40_);
lean_inc_ref(v___y_39_);
lean_inc(v___y_38_);
lean_inc_ref(v___y_37_);
lean_inc(v___y_36_);
lean_inc_ref(v___y_35_);
lean_inc(v___y_34_);
lean_inc_ref(v___y_33_);
lean_inc(v___y_32_);
lean_inc(v___y_31_);
v___x_44_ = lean_apply_11(v___x_29005__overap_43_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_44_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_44_);
lean_dec_ref(v___x_44_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4___boxed(lean_object* v_msg_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4(v_msg_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec(v___y_46_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg(lean_object* v_a_58_, lean_object* v___y_59_){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_st_ref_get(v___y_59_);
v___x_62_ = l_Lean_Meta_Grind_Goal_getTarget_x3f(v___x_61_, v_a_58_);
lean_dec(v___x_61_);
if (lean_obj_tag(v___x_62_) == 1)
{
lean_object* v_val_63_; 
lean_dec_ref(v_a_58_);
v_val_63_ = lean_ctor_get(v___x_62_, 0);
lean_inc(v_val_63_);
lean_dec_ref_known(v___x_62_, 1);
v_a_58_ = v_val_63_;
goto _start;
}
else
{
uint8_t v_tag_66_; 
lean_dec(v___x_62_);
v_tag_66_ = 0;
struct lean_results_1 _res = {v_a_58_, v_tag_66_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg___boxed(lean_object* v_a_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg(v_a_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
return v_res_70_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_74_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__2));
v___x_75_ = lean_unsigned_to_nat(4u);
v___x_76_ = lean_unsigned_to_nat(42u);
v___x_77_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1));
v___x_78_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_79_ = l_mkPanicMessageWithDecl(v___x_78_, v___x_77_, v___x_76_, v___x_75_, v___x_74_);
return v___x_79_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_81_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__4));
v___x_82_ = lean_unsigned_to_nat(6u);
v___x_83_ = lean_unsigned_to_nat(34u);
v___x_84_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1));
v___x_85_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_86_ = l_mkPanicMessageWithDecl(v___x_85_, v___x_84_, v___x_83_, v___x_82_, v___x_81_);
return v___x_86_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(lean_object* v_root_87_, lean_object* v_snd_88_, lean_object* v_curr_89_, lean_object* v___x_90_, lean_object* v_____r_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v___y_104_; lean_object* v___y_105_; lean_object* v___y_106_; lean_object* v___y_107_; lean_object* v___y_108_; lean_object* v___y_109_; lean_object* v___y_110_; lean_object* v___y_111_; lean_object* v___y_112_; lean_object* v___y_113_; uint8_t v_heqProofs_136_; 
v_heqProofs_136_ = lean_ctor_get_uint8(v_root_87_, sizeof(void*)*12 + 4);
if (v_heqProofs_136_ == 0)
{
lean_object* v___y_137_; uint8_t v___y_138_; 
lean_inc_ref(v_curr_89_);
lean_inc(v_snd_88_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_snd_88_, v_curr_89_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
if (v___y_138_ == 0)
{
uint8_t v___x_139_; 
v___x_139_ = lean_unbox(v___y_137_);
lean_dec(v___y_137_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; 
lean_dec(v___x_90_);
lean_dec_ref(v_curr_89_);
lean_dec(v_snd_88_);
v___x_140_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__5, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__5_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__5);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(v___x_140_, v___y_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
}
else
{
v___y_104_ = v___y_92_;
v___y_105_ = v___y_93_;
v___y_106_ = v___y_94_;
v___y_107_ = v___y_95_;
v___y_108_ = v___y_96_;
v___y_109_ = v___y_97_;
v___y_110_ = v___y_98_;
v___y_111_ = v___y_99_;
v___y_112_ = v___y_100_;
v___y_113_ = v___y_101_;
goto v___jp_103_;
}
}
else
{
uint8_t v_tag_143_; 
lean_dec(v___x_90_);
lean_dec_ref(v_curr_89_);
lean_dec(v_snd_88_);
v_tag_143_ = 1;
struct lean_results_1 _res = {v___y_137_, v_tag_143_};
return _res;
}
}
else
{
v___y_104_ = v___y_92_;
v___y_105_ = v___y_93_;
v___y_106_ = v___y_94_;
v___y_107_ = v___y_95_;
v___y_108_ = v___y_96_;
v___y_109_ = v___y_97_;
v___y_110_ = v___y_98_;
v___y_111_ = v___y_99_;
v___y_112_ = v___y_100_;
v___y_113_ = v___y_101_;
goto v___jp_103_;
}
v___jp_103_:
{
lean_object* v___y_114_; uint8_t v___y_115_; 
lean_inc(v_snd_88_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg(v_snd_88_, v___y_104_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
size_t v___x_116_; size_t v___x_117_; uint8_t v___x_118_; 
v___x_116_ = lean_ptr_addr(v___y_114_);
lean_dec(v___y_114_);
v___x_117_ = lean_ptr_addr(v_curr_89_);
v___x_118_ = lean_usize_dec_eq(v___x_116_, v___x_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; 
lean_dec(v___x_90_);
lean_dec_ref(v_curr_89_);
lean_dec(v_snd_88_);
v___x_119_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(v___x_119_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
}
else
{
lean_object* v___x_122_; lean_object* v___y_123_; uint8_t v___y_124_; 
v___x_122_ = lean_st_ref_get(v___y_104_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getNext(v___x_122_, v_snd_88_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
v___y_123_ = _res.v0;
v___y_124_ = _res.v1;
}
lean_dec(v___x_122_);
if (v___y_124_ == 0)
{
size_t v___x_125_; size_t v___x_126_; uint8_t v___x_127_; 
v___x_125_ = lean_ptr_addr(v_curr_89_);
lean_dec_ref(v_curr_89_);
v___x_126_ = lean_ptr_addr(v___y_123_);
v___x_127_ = lean_usize_dec_eq(v___x_125_, v___x_126_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_90_);
lean_ctor_set(v___x_128_, 1, v___y_123_);
v___x_129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
else
{
lean_object* v___x_131_; lean_object* v___x_132_; uint8_t v_tag_133_; 
v___x_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_90_);
lean_ctor_set(v___x_131_, 1, v___y_123_);
v___x_132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
v_tag_133_ = 0;
struct lean_results_1 _res = {v___x_132_, v_tag_133_};
return _res;
}
}
else
{
uint8_t v_tag_134_; 
lean_dec(v___x_90_);
lean_dec_ref(v_curr_89_);
v_tag_134_ = 1;
struct lean_results_1 _res = {v___y_123_, v_tag_134_};
return _res;
}
}
}
else
{
uint8_t v_tag_135_; 
lean_dec(v___x_90_);
lean_dec_ref(v_curr_89_);
lean_dec(v_snd_88_);
v_tag_135_ = 1;
struct lean_results_1 _res = {v___y_114_, v_tag_135_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___boxed(lean_object* v_root_144_, lean_object* v_snd_145_, lean_object* v_curr_146_, lean_object* v___x_147_, lean_object* v_____r_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(v_root_144_, v_snd_145_, v_curr_146_, v___x_147_, v_____r_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec(v___y_149_);
lean_dec_ref(v_root_144_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg(lean_object* v___x_161_, lean_object* v_keys_162_, lean_object* v_vals_163_, lean_object* v_k_164_, lean_object* v_miss_165_, size_t v_i_166_){
_start:
{
size_t v___x_167_; uint8_t v___x_168_; 
v___x_167_ = lean_array_size(v_keys_162_);
v___x_168_ = lean_usize_dec_lt(v_i_166_, v___x_167_);
if (v___x_168_ == 0)
{
lean_dec_ref(v_k_164_);
lean_inc(v_miss_165_);
return v_miss_165_;
}
else
{
lean_object* v_key_169_; uint8_t v___x_170_; 
v_key_169_ = lean_array_uget_borrowed(v_keys_162_, v_i_166_);
lean_inc(v_key_169_);
lean_inc_ref(v_k_164_);
v___x_170_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_161_, v_k_164_, v_key_169_);
if (v___x_170_ == 0)
{
size_t v___x_171_; size_t v___x_172_; 
v___x_171_ = ((size_t)1ULL);
v___x_172_ = lean_usize_add(v_i_166_, v___x_171_);
v_i_166_ = v___x_172_;
goto _start;
}
else
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
lean_dec_ref(v_k_164_);
v___x_174_ = lean_array_uget_borrowed(v_vals_163_, v_i_166_);
lean_inc(v___x_174_);
lean_inc(v_key_169_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v_key_169_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
v___x_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
return v___x_176_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg___boxed(lean_object* v___x_177_, lean_object* v_keys_178_, lean_object* v_vals_179_, lean_object* v_k_180_, lean_object* v_miss_181_, lean_object* v_i_182_){
_start:
{
size_t v_i_boxed_183_; lean_object* v_res_184_; 
v_i_boxed_183_ = lean_unbox_usize(v_i_182_);
lean_dec(v_i_182_);
v_res_184_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg(v___x_177_, v_keys_178_, v_vals_179_, v_k_180_, v_miss_181_, v_i_boxed_183_);
lean_dec(v_miss_181_);
lean_dec_ref(v_vals_179_);
lean_dec_ref(v_keys_178_);
lean_dec_ref(v___x_177_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg(lean_object* v___x_185_, lean_object* v_x_186_, size_t v_x_187_, lean_object* v_x_188_){
_start:
{
if (lean_ptr_tag(v_x_186_) == 0)
{
lean_object* v_es_189_; lean_object* v___x_190_; size_t v___x_191_; size_t v___x_192_; lean_object* v_j_193_; lean_object* v___x_194_; 
v_es_189_ = lean_ctor_get(v_x_186_, 0);
lean_inc_ref(v_es_189_);
lean_dec_ref_known(v_x_186_, 1);
v___x_190_ = lean_box(2);
v___x_191_ = ((size_t)31ULL);
v___x_192_ = lean_usize_land(v_x_187_, v___x_191_);
v_j_193_ = lean_usize_to_nat(v___x_192_);
v___x_194_ = lean_array_get(v___x_190_, v_es_189_, v_j_193_);
lean_dec(v_j_193_);
lean_dec_ref(v_es_189_);
switch(lean_obj_tag(v___x_194_))
{
case 0:
{
lean_object* v_key_195_; lean_object* v_val_196_; uint8_t v___x_197_; 
v_key_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc_n(v_key_195_, 2);
v_val_196_ = lean_ctor_get(v___x_194_, 1);
lean_inc(v_val_196_);
lean_dec_ref_known(v___x_194_, 2);
v___x_197_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_185_, v_x_188_, v_key_195_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
lean_dec(v_val_196_);
lean_dec(v_key_195_);
v___x_198_ = lean_box(0);
return v___x_198_;
}
else
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v_key_195_);
lean_ctor_set(v___x_199_, 1, v_val_196_);
v___x_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
return v___x_200_;
}
}
case 1:
{
lean_object* v_node_201_; size_t v___x_202_; size_t v___x_203_; 
v_node_201_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_node_201_);
lean_dec_ref_known(v___x_194_, 1);
v___x_202_ = ((size_t)5ULL);
v___x_203_ = lean_usize_shift_right(v_x_187_, v___x_202_);
v_x_186_ = v_node_201_;
v_x_187_ = v___x_203_;
goto _start;
}
case 2:
{
lean_object* v___x_205_; 
lean_dec_ref(v_x_188_);
v___x_205_ = lean_box(0);
return v___x_205_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_206_; lean_object* v_vs_207_; lean_object* v___x_208_; size_t v_i_209_; lean_object* v___x_210_; 
v_ks_206_ = lean_ctor_get(v_x_186_, 0);
lean_inc_ref(v_ks_206_);
v_vs_207_ = lean_ctor_get(v_x_186_, 1);
lean_inc_ref(v_vs_207_);
lean_dec_ref_known(v_x_186_, 2);
v___x_208_ = lean_box(0);
v_i_209_ = ((size_t)0ULL);
v___x_210_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg(v___x_185_, v_ks_206_, v_vs_207_, v_x_188_, v___x_208_, v_i_209_);
lean_dec_ref(v_vs_207_);
lean_dec_ref(v_ks_206_);
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg___boxed(lean_object* v___x_211_, lean_object* v_x_212_, lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
size_t v_x_29820__boxed_215_; lean_object* v_res_216_; 
v_x_29820__boxed_215_ = lean_unbox_usize(v_x_213_);
lean_dec(v_x_213_);
v_res_216_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg(v___x_211_, v_x_212_, v_x_29820__boxed_215_, v_x_214_);
lean_dec_ref(v___x_211_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg(lean_object* v___x_217_, lean_object* v_x_218_, lean_object* v_x_219_){
_start:
{
uint64_t v___x_220_; size_t v___x_221_; lean_object* v___x_222_; 
v___x_220_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_217_, v_x_219_);
v___x_221_ = lean_uint64_to_usize(v___x_220_);
lean_inc_ref(v_x_218_);
v___x_222_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg(v___x_217_, v_x_218_, v___x_221_, v_x_219_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg___boxed(lean_object* v___x_223_, lean_object* v_x_224_, lean_object* v_x_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg(v___x_223_, v_x_224_, v_x_225_);
lean_dec_ref(v_x_224_);
lean_dec_ref(v___x_223_);
return v_res_226_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_228_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__0));
v___x_229_ = lean_unsigned_to_nat(4u);
v___x_230_ = lean_unsigned_to_nat(23u);
v___x_231_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1));
v___x_232_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_233_ = l_mkPanicMessageWithDecl(v___x_232_, v___x_231_, v___x_230_, v___x_229_, v___x_228_);
return v___x_233_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_235_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__2));
v___x_236_ = lean_unsigned_to_nat(8u);
v___x_237_ = lean_unsigned_to_nat(31u);
v___x_238_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1));
v___x_239_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_240_ = l_mkPanicMessageWithDecl(v___x_239_, v___x_238_, v___x_237_, v___x_236_, v___x_235_);
return v___x_240_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_242_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__4));
v___x_243_ = lean_unsigned_to_nat(10u);
v___x_244_ = lean_unsigned_to_nat(29u);
v___x_245_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1));
v___x_246_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_247_ = l_mkPanicMessageWithDecl(v___x_246_, v___x_245_, v___x_244_, v___x_243_, v___x_242_);
return v___x_247_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg(lean_object* v_curr_248_, lean_object* v_root_249_, lean_object* v_a_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
lean_object* v___y_263_; lean_object* v_fst_272_; lean_object* v_snd_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___y_277_; uint8_t v___y_278_; 
v_fst_272_ = lean_ctor_get(v_a_250_, 0);
lean_inc(v_fst_272_);
v_snd_273_ = lean_ctor_get(v_a_250_, 1);
lean_inc_n(v_snd_273_, 2);
lean_dec_ref(v_a_250_);
v___x_274_ = lean_unsigned_to_nat(1u);
v___x_275_ = lean_nat_add(v_fst_272_, v___x_274_);
lean_dec(v_fst_272_);
v___x_276_ = lean_st_ref_get(v___y_251_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_276_, v_snd_273_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
lean_dec(v___x_276_);
if (v___y_278_ == 0)
{
size_t v___x_279_; size_t v___x_280_; uint8_t v___x_281_; 
v___x_279_ = lean_ptr_addr(v___y_277_);
lean_dec(v___y_277_);
v___x_280_ = lean_ptr_addr(v_curr_248_);
v___x_281_ = lean_usize_dec_eq(v___x_279_, v___x_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
v___x_282_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__1, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__1_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(v___x_282_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_283_, 0, _res.v0);
}
v___y_263_ = v___x_283_;
goto v___jp_262_;
}
else
{
lean_object* v___y_284_; uint8_t v___y_285_; 
lean_inc(v_snd_273_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getLitKind(v_snd_273_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
if (v___y_285_ == 0)
{
uint8_t v___x_289_; 
v___x_289_ = l_Lean_Expr_isApp(v_snd_273_);
if (v___x_289_ == 0)
{
lean_dec(v___y_284_);
goto v___jp_286_;
}
else
{
uint8_t v___x_290_; 
v___x_290_ = lean_unbox(v___y_284_);
lean_dec(v___y_284_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; lean_object* v_toGoalState_292_; lean_object* v_enodeMap_293_; lean_object* v_congrTable_294_; lean_object* v___x_295_; 
v___x_291_ = lean_st_ref_get(v___y_251_);
v_toGoalState_292_ = lean_ctor_get(v___x_291_, 0);
lean_inc_ref(v_toGoalState_292_);
lean_dec(v___x_291_);
v_enodeMap_293_ = lean_ctor_get(v_toGoalState_292_, 1);
lean_inc_ref(v_enodeMap_293_);
v_congrTable_294_ = lean_ctor_get(v_toGoalState_292_, 4);
lean_inc_ref(v_congrTable_294_);
lean_dec_ref(v_toGoalState_292_);
lean_inc(v_snd_273_);
v___x_295_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg(v_enodeMap_293_, v_congrTable_294_, v_snd_273_);
lean_dec_ref(v_congrTable_294_);
lean_dec_ref(v_enodeMap_293_);
if (!lean_is_scalar(v___x_295_))
{
lean_object* v_val_304_; lean_object* v_fst_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___y_308_; uint8_t v___y_309_; 
v_val_304_ = lean_ctor_get(v___x_295_, 0);
lean_inc(v_val_304_);
lean_dec_ref_known(v___x_295_, 1);
v_fst_305_ = lean_ctor_get(v_val_304_, 0);
lean_inc(v_fst_305_);
lean_dec(v_val_304_);
v___x_306_ = l_Lean_Expr_getAppFn(v_fst_305_);
v___x_307_ = l_Lean_Expr_getAppFn(v_snd_273_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v___x_306_, v___x_307_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___y_308_ = _res.v0;
v___y_309_ = _res.v1;
}
if (v___y_309_ == 0)
{
uint8_t v___x_310_; 
v___x_310_ = lean_unbox(v___y_308_);
lean_dec(v___y_308_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; 
lean_dec(v_fst_305_);
v___x_311_ = lean_box(0);
lean_inc_ref(v_curr_248_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(v_root_249_, v_snd_273_, v_curr_248_, v___x_275_, v___x_311_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_312_, 0, _res.v0);
}
v___y_263_ = v___x_312_;
goto v___jp_262_;
}
else
{
lean_object* v___y_313_; uint8_t v___y_314_; 
lean_inc(v_snd_273_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getCongrRoot___redArg(v_snd_273_, v___y_251_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (v___y_314_ == 0)
{
size_t v___x_315_; size_t v___x_316_; uint8_t v___x_317_; 
v___x_315_ = lean_ptr_addr(v_fst_305_);
lean_dec(v_fst_305_);
v___x_316_ = lean_ptr_addr(v___y_313_);
lean_dec(v___y_313_);
v___x_317_ = lean_usize_dec_eq(v___x_315_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; lean_object* v___x_319_; 
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
v___x_318_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__5, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__5_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__5);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(v___x_318_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_319_, 0, _res.v0);
}
v___y_263_ = v___x_319_;
goto v___jp_262_;
}
else
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = lean_box(0);
lean_inc_ref(v_curr_248_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(v_root_249_, v_snd_273_, v_curr_248_, v___x_275_, v___x_320_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_321_, 0, _res.v0);
}
v___y_263_ = v___x_321_;
goto v___jp_262_;
}
}
else
{
uint8_t v_tag_322_; 
lean_dec(v_fst_305_);
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
lean_dec_ref(v_curr_248_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v___y_313_, v_tag_322_};
return _res;
}
}
}
else
{
uint8_t v_tag_323_; 
lean_dec(v_fst_305_);
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
lean_dec_ref(v_curr_248_);
v_tag_323_ = 1;
struct lean_results_1 _res = {v___y_308_, v_tag_323_};
return _res;
}
}
else
{
lean_object* v___y_296_; uint8_t v___y_297_; 
lean_inc(v_snd_273_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_snd_273_, v___y_251_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
if (v___y_297_ == 0)
{
uint8_t v___x_298_; 
v___x_298_ = lean_unbox(v___y_296_);
lean_dec(v___y_296_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; lean_object* v___x_300_; 
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
v___x_299_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1(v___x_299_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_300_, 0, _res.v0);
}
v___y_263_ = v___x_300_;
goto v___jp_262_;
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = lean_box(0);
lean_inc_ref(v_curr_248_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(v_root_249_, v_snd_273_, v_curr_248_, v___x_275_, v___x_301_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_302_, 0, _res.v0);
}
v___y_263_ = v___x_302_;
goto v___jp_262_;
}
}
else
{
uint8_t v_tag_303_; 
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
lean_dec_ref(v_curr_248_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_296_, v_tag_303_};
return _res;
}
}
}
else
{
goto v___jp_286_;
}
}
v___jp_286_:
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_box(0);
lean_inc_ref(v_curr_248_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0(v_root_249_, v_snd_273_, v_curr_248_, v___x_275_, v___x_287_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v___x_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_288_, 0, _res.v0);
}
v___y_263_ = v___x_288_;
goto v___jp_262_;
}
}
else
{
uint8_t v_tag_324_; 
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
lean_dec_ref(v_curr_248_);
v_tag_324_ = 1;
struct lean_results_1 _res = {v___y_284_, v_tag_324_};
return _res;
}
}
}
else
{
uint8_t v_tag_325_; 
lean_dec(v___x_275_);
lean_dec(v_snd_273_);
lean_dec_ref(v_curr_248_);
v_tag_325_ = 1;
struct lean_results_1 _res = {v___y_277_, v_tag_325_};
return _res;
}
v___jp_262_:
{
if (lean_ptr_tag(v___y_263_) == 0)
{
lean_object* v_a_264_; 
v_a_264_ = lean_ctor_get(v___y_263_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v___y_263_, 1);
if (lean_obj_tag(v_a_264_) == 0)
{
lean_object* v_a_265_; uint8_t v_tag_266_; 
lean_dec_ref(v_curr_248_);
v_a_265_ = lean_ctor_get(v_a_264_, 0);
lean_inc(v_a_265_);
lean_dec_ref_known(v_a_264_, 1);
v_tag_266_ = 0;
struct lean_results_1 _res = {v_a_265_, v_tag_266_};
return _res;
}
else
{
lean_object* v_a_267_; 
v_a_267_ = lean_ctor_get(v_a_264_, 0);
lean_inc(v_a_267_);
lean_dec_ref_known(v_a_264_, 1);
v_a_250_ = v_a_267_;
goto _start;
}
}
else
{
lean_object* v_a_270_; uint8_t v_tag_271_; 
lean_dec_ref(v_curr_248_);
v_a_270_ = lean_ctor_get(v___y_263_, 0);
lean_inc(v_a_270_);
lean_dec_ref_known(v___y_263_, 1);
v_tag_271_ = 1;
struct lean_results_1 _res = {v_a_270_, v_tag_271_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___boxed(lean_object* v_curr_326_, lean_object* v_root_327_, lean_object* v_a_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg(v_curr_326_, v_root_327_, v_a_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v_root_327_);
return v_res_340_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__1(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_342_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__0));
v___x_343_ = lean_unsigned_to_nat(2u);
v___x_344_ = lean_unsigned_to_nat(48u);
v___x_345_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__1));
v___x_346_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_347_ = l_mkPanicMessageWithDecl(v___x_346_, v___x_345_, v___x_344_, v___x_343_, v___x_342_);
return v___x_347_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(lean_object* v_root_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v_self_360_; lean_object* v_size_361_; lean_object* v_size_362_; lean_object* v___x_363_; lean_object* v___y_364_; uint8_t v___y_365_; 
v_self_360_ = lean_ctor_get(v_root_348_, 0);
lean_inc_ref_n(v_self_360_, 2);
v_size_361_ = lean_ctor_get(v_root_348_, 6);
lean_inc(v_size_361_);
v_size_362_ = lean_unsigned_to_nat(0u);
v___x_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_363_, 0, v_size_362_);
lean_ctor_set(v___x_363_, 1, v_self_360_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg(v_self_360_, v_root_348_, v___x_363_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_);
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
lean_dec_ref(v_root_348_);
if (v___y_365_ == 0)
{
lean_object* v_fst_366_; uint8_t v___x_367_; 
v_fst_366_ = lean_ctor_get(v___y_364_, 0);
lean_inc(v_fst_366_);
lean_dec(v___y_364_);
v___x_367_ = lean_nat_dec_eq(v_size_361_, v_fst_366_);
lean_dec(v_fst_366_);
lean_dec(v_size_361_);
if (v___x_367_ == 0)
{
lean_object* v___x_368_; 
v___x_368_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__1, &l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___closed__1);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4(v___x_368_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_);
}
else
{
lean_object* v___x_371_; uint8_t v_tag_372_; 
v___x_371_ = lean_box(0);
v_tag_372_ = 0;
struct lean_results_1 _res = {v___x_371_, v_tag_372_};
return _res;
}
}
else
{
uint8_t v_tag_373_; 
lean_dec(v_size_361_);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_364_, v_tag_373_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc___boxed(lean_object* v_root_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(v_root_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v_a_384_);
lean_dec_ref(v_a_383_);
lean_dec(v_a_382_);
lean_dec_ref(v_a_381_);
lean_dec(v_a_380_);
lean_dec_ref(v_a_379_);
lean_dec(v_a_378_);
lean_dec_ref(v_a_377_);
lean_dec(v_a_376_);
lean_dec(v_a_375_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0(lean_object* v_inst_387_, lean_object* v_a_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___redArg(v_a_388_, v___y_389_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0___boxed(lean_object* v_inst_402_, lean_object* v_a_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v_res_415_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__0(v_inst_402_, v_a_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
lean_dec(v___y_405_);
lean_dec(v___y_404_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2(lean_object* v___x_416_, lean_object* v_00_u03b2_417_, lean_object* v_x_418_, lean_object* v_x_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg(v___x_416_, v_x_418_, v_x_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___boxed(lean_object* v___x_421_, lean_object* v_00_u03b2_422_, lean_object* v_x_423_, lean_object* v_x_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2(v___x_421_, v_00_u03b2_422_, v_x_423_, v_x_424_);
lean_dec_ref(v_x_423_);
lean_dec_ref(v___x_421_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3(lean_object* v_curr_426_, lean_object* v_root_427_, lean_object* v_inst_428_, lean_object* v_a_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg(v_curr_426_, v_root_427_, v_a_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___boxed(lean_object* v_curr_443_, lean_object* v_root_444_, lean_object* v_inst_445_, lean_object* v_a_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v_res_458_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3(v_curr_443_, v_root_444_, v_inst_445_, v_a_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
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
lean_dec(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v_root_444_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2(lean_object* v___x_459_, lean_object* v_00_u03b2_460_, lean_object* v_x_461_, size_t v_x_462_, lean_object* v_x_463_){
_start:
{
lean_object* v___x_464_; 
lean_inc_ref(v_x_461_);
v___x_464_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___redArg(v___x_459_, v_x_461_, v_x_462_, v_x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2___boxed(lean_object* v___x_465_, lean_object* v_00_u03b2_466_, lean_object* v_x_467_, lean_object* v_x_468_, lean_object* v_x_469_){
_start:
{
size_t v_x_30274__boxed_470_; lean_object* v_res_471_; 
v_x_30274__boxed_470_ = lean_unbox_usize(v_x_468_);
lean_dec(v_x_468_);
v_res_471_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2(v___x_465_, v_00_u03b2_466_, v_x_467_, v_x_30274__boxed_470_, v_x_469_);
lean_dec_ref(v_x_467_);
lean_dec_ref(v___x_465_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4(lean_object* v_00_u03b2_472_, lean_object* v___x_473_, lean_object* v_keys_474_, lean_object* v_vals_475_, lean_object* v_heq_476_, lean_object* v_k_477_, lean_object* v_miss_478_, size_t v_i_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___redArg(v___x_473_, v_keys_474_, v_vals_475_, v_k_477_, v_miss_478_, v_i_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4___boxed(lean_object* v_00_u03b2_481_, lean_object* v___x_482_, lean_object* v_keys_483_, lean_object* v_vals_484_, lean_object* v_heq_485_, lean_object* v_k_486_, lean_object* v_miss_487_, lean_object* v_i_488_){
_start:
{
size_t v_i_boxed_489_; lean_object* v_res_490_; 
v_i_boxed_489_ = lean_unbox_usize(v_i_488_);
lean_dec(v_i_488_);
v_res_490_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2_spec__2_spec__4(v_00_u03b2_481_, v___x_482_, v_keys_483_, v_vals_484_, v_heq_485_, v_k_486_, v_miss_487_, v_i_boxed_489_);
lean_dec(v_miss_487_);
lean_dec_ref(v_vals_484_);
lean_dec_ref(v_keys_483_);
lean_dec_ref(v___x_482_);
return v_res_490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(lean_object* v_e_491_, lean_object* v_child_492_, lean_object* v_a_493_){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = lean_st_ref_get(v_a_493_);
v___x_496_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v___x_495_, v_child_492_);
lean_dec(v___x_495_);
if (lean_obj_tag(v___x_496_) == 1)
{
lean_object* v_val_497_; size_t v___x_498_; size_t v___x_499_; uint8_t v___x_500_; uint8_t v_tag_501_; lean_object* v___x_502_; 
v_val_497_ = lean_ctor_get(v___x_496_, 0);
lean_inc(v_val_497_);
lean_dec_ref_known(v___x_496_, 1);
v___x_498_ = lean_ptr_addr(v_val_497_);
lean_dec(v_val_497_);
v___x_499_ = lean_ptr_addr(v_e_491_);
v___x_500_ = lean_usize_dec_eq(v___x_498_, v___x_499_);
v_tag_501_ = 0;
v___x_502_ = lean_box(v___x_500_);
struct lean_results_1 _res = {v___x_502_, v_tag_501_};
return _res;
}
else
{
uint8_t v___x_503_; uint8_t v_tag_504_; lean_object* v___x_505_; 
lean_dec(v___x_496_);
v___x_503_ = 0;
v_tag_504_ = 0;
v___x_505_ = lean_box(v___x_503_);
struct lean_results_1 _res = {v___x_505_, v_tag_504_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg___boxed(lean_object* v_e_506_, lean_object* v_child_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v_res_510_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_506_, v_child_507_, v_a_508_);
v_res_510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_510_, 0, _res.v0);
}
lean_dec(v_a_508_);
lean_dec_ref(v_child_507_);
lean_dec_ref(v_e_506_);
return v_res_510_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild(lean_object* v_e_511_, lean_object* v_child_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_511_, v_child_512_, v_a_513_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___boxed(lean_object* v_e_526_, lean_object* v_child_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild(v_e_526_, v_child_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
lean_dec(v_a_533_);
lean_dec_ref(v_a_532_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec(v_a_528_);
lean_dec_ref(v_child_527_);
lean_dec_ref(v_e_526_);
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg(uint8_t v___x_545_, lean_object* v_upperBound_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v_e_549_, lean_object* v_a_550_, lean_object* v_b_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_a_564_; uint8_t v___x_569_; 
v___x_569_ = lean_nat_dec_lt(v_a_550_, v_upperBound_546_);
if (v___x_569_ == 0)
{
uint8_t v_tag_570_; 
lean_dec(v_a_550_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v_b_551_, v_tag_570_};
return _res;
}
else
{
lean_object* v___x_571_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; uint8_t v___x_581_; 
lean_dec_ref(v_b_551_);
v___x_571_ = lean_box(0);
v___x_577_ = l_Lean_instInhabitedExpr;
v___x_578_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__0));
v___x_579_ = lean_array_get_borrowed(v___x_577_, v___y_547_, v_a_550_);
v___x_580_ = l_Lean_Expr_getAppFn(v___x_579_);
v___x_581_ = l_Lean_Expr_isBVar(v___x_580_);
lean_dec_ref(v___x_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___y_583_; uint8_t v___y_584_; 
v___x_582_ = lean_array_get_borrowed(v___x_577_, v___y_548_, v_a_550_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_549_, v___x_582_, v___y_552_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
uint8_t v___x_585_; 
v___x_585_ = lean_unbox(v___y_583_);
lean_dec(v___y_583_);
if (v___x_585_ == 0)
{
lean_object* v___y_586_; uint8_t v___y_587_; 
lean_inc(v___x_579_);
lean_inc(v___x_582_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild(v_e_549_, v___x_582_, v___x_579_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
uint8_t v___x_588_; 
v___x_588_ = lean_unbox(v___y_586_);
lean_dec(v___y_586_);
if (v___x_588_ == 0)
{
v_a_564_ = v___x_578_;
goto v___jp_563_;
}
else
{
lean_dec(v_a_550_);
goto v___jp_572_;
}
}
else
{
uint8_t v_tag_589_; 
lean_dec(v_a_550_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_589_};
return _res;
}
}
else
{
lean_dec(v_a_550_);
goto v___jp_572_;
}
}
else
{
uint8_t v_tag_590_; 
lean_dec(v_a_550_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_590_};
return _res;
}
}
else
{
v_a_564_ = v___x_578_;
goto v___jp_563_;
}
v___jp_572_:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v_tag_576_; 
v___x_573_ = lean_box(v___x_545_);
v___x_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
v___x_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_574_);
lean_ctor_set(v___x_575_, 1, v___x_571_);
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
}
v___jp_563_:
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = lean_unsigned_to_nat(1u);
v___x_566_ = lean_nat_add(v_a_550_, v___x_565_);
lean_dec(v_a_550_);
lean_inc_ref(v_a_564_);
v_a_550_ = v___x_566_;
v_b_551_ = v_a_564_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg(lean_object* v_val_591_, lean_object* v___y_592_, lean_object* v_e_593_, lean_object* v_pat_594_, lean_object* v_as_x27_595_, lean_object* v_b_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
if (!lean_is_scalar(v_as_x27_595_))
{
lean_object* v_head_609_; lean_object* v_tail_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
lean_dec_ref(v_b_596_);
v_head_609_ = lean_ctor_get(v_as_x27_595_, 0);
v_tail_610_ = lean_ctor_get(v_as_x27_595_, 1);
v___x_611_ = lean_box(0);
v___x_612_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__0));
lean_inc(v_head_609_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_head_609_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
if (lean_obj_tag(v___y_613_) == 1)
{
lean_object* v_val_615_; lean_object* v_toConstantVal_616_; lean_object* v_toConstantVal_617_; lean_object* v_numParams_618_; lean_object* v_numFields_619_; lean_object* v_name_620_; lean_object* v_name_621_; uint8_t v___x_622_; 
v_val_615_ = lean_ctor_get(v___y_613_, 0);
lean_inc(v_val_615_);
lean_dec_ref_known(v___y_613_, 1);
v_toConstantVal_616_ = lean_ctor_get(v_val_615_, 0);
lean_inc_ref(v_toConstantVal_616_);
v_toConstantVal_617_ = lean_ctor_get(v_val_591_, 0);
v_numParams_618_ = lean_ctor_get(v_val_615_, 3);
lean_inc(v_numParams_618_);
v_numFields_619_ = lean_ctor_get(v_val_615_, 4);
lean_inc(v_numFields_619_);
lean_dec(v_val_615_);
v_name_620_ = lean_ctor_get(v_toConstantVal_616_, 0);
lean_inc(v_name_620_);
lean_dec_ref(v_toConstantVal_616_);
v_name_621_ = lean_ctor_get(v_toConstantVal_617_, 0);
v___x_622_ = lean_name_eq(v_name_620_, v_name_621_);
lean_dec(v_name_620_);
if (v___x_622_ == 0)
{
lean_dec(v_numFields_619_);
lean_dec(v_numParams_618_);
v_as_x27_595_ = v_tail_610_;
v_b_596_ = v___x_612_;
goto _start;
}
else
{
lean_object* v___x_625_; lean_object* v___y_627_; lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_625_ = lean_nat_add(v_numParams_618_, v_numFields_619_);
lean_dec(v_numFields_619_);
v___x_642_ = l_Lean_Expr_getAppNumArgs(v_pat_594_);
v___x_643_ = lean_nat_dec_eq(v___x_642_, v___x_625_);
lean_dec(v___x_642_);
if (v___x_643_ == 0)
{
lean_dec(v___x_625_);
lean_dec(v_numParams_618_);
v_as_x27_595_ = v_tail_610_;
v_b_596_ = v___x_612_;
goto _start;
}
else
{
uint8_t v___x_646_; 
v___x_646_ = l_Lean_Expr_isApp(v_head_609_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; 
v___x_647_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__1));
v___y_627_ = v___x_647_;
goto v___jp_626_;
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_648_ = l_Lean_Expr_getAppNumArgs(v_head_609_);
v___x_649_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_648_, v_head_609_);
lean_dec(v___x_648_);
v___y_627_ = v___x_649_;
goto v___jp_626_;
}
}
v___jp_626_:
{
lean_object* v___y_628_; uint8_t v___y_629_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg(v___x_622_, v___x_625_, v___y_592_, v___y_627_, v_e_593_, v_numParams_618_, v___x_612_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
lean_dec_ref(v___y_627_);
lean_dec(v___x_625_);
if (v___y_629_ == 0)
{
lean_object* v_fst_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_640_; 
v_fst_630_ = lean_ctor_get(v___y_628_, 0);
v_isSharedCheck_640_ = !lean_is_exclusive(v___y_628_);
if (v_isSharedCheck_640_ == 0)
{
lean_object* v_unused_641_; 
v_unused_641_ = lean_ctor_get(v___y_628_, 1);
lean_dec(v_unused_641_);
v___x_632_ = v___y_628_;
v_isShared_633_ = v_isSharedCheck_640_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_fst_630_);
lean_dec(v___y_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_640_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
if (!lean_is_scalar(v_fst_630_))
{
lean_object* v___x_637_; 
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 1, v___x_611_);
v___x_637_ = v___x_632_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_fst_630_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v___x_611_);
v___x_637_ = v_reuseFailAlloc_639_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
uint8_t v_tag_638_; 
v_tag_638_ = 0;
struct lean_results_1 _res = {v___x_637_, v_tag_638_};
return _res;
}
}
else
{
lean_del_object(v___x_632_);
v_as_x27_595_ = v_tail_610_;
v_b_596_ = v___x_612_;
goto _start;
}
}
}
else
{
struct lean_results_1 _res = {v___y_628_, v___y_629_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_613_);
v_as_x27_595_ = v_tail_610_;
v_b_596_ = v___x_612_;
goto _start;
}
}
else
{
uint8_t v_tag_652_; 
v_tag_652_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_652_};
return _res;
}
}
else
{
uint8_t v_tag_608_; 
v_tag_608_ = 0;
struct lean_results_1 _res = {v_b_596_, v_tag_608_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild(lean_object* v_e_653_, lean_object* v_lhs_654_, lean_object* v_pat_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
lean_object* v___y_667_; uint8_t v___y_668_; 
lean_inc_ref(v_pat_655_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_pat_655_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
v___y_667_ = _res.v0;
v___y_668_ = _res.v1;
}
if (v___y_668_ == 0)
{
if (lean_obj_tag(v___y_667_) == 1)
{
lean_object* v_val_669_; lean_object* v___y_671_; uint8_t v___x_684_; 
v_val_669_ = lean_ctor_get(v___y_667_, 0);
lean_inc(v_val_669_);
lean_dec_ref_known(v___y_667_, 1);
v___x_684_ = l_Lean_Expr_isApp(v_pat_655_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; 
v___x_685_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__1));
v___y_671_ = v___x_685_;
goto v___jp_670_;
}
else
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = l_Lean_Expr_getAppNumArgs(v_pat_655_);
v___x_687_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_686_, v_pat_655_);
lean_dec(v___x_686_);
v___y_671_ = v___x_687_;
goto v___jp_670_;
}
v___jp_670_:
{
uint8_t v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___y_676_; uint8_t v___y_677_; 
v___x_672_ = 0;
v___x_673_ = lean_st_ref_get(v_a_656_);
v___x_674_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_673_, v_lhs_654_, v___x_672_);
v___x_675_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg(v_val_669_, v___y_671_, v_e_653_, v_pat_655_, v___x_674_, v___x_675_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
lean_dec(v___x_674_);
lean_dec_ref(v_pat_655_);
lean_dec_ref(v___y_671_);
lean_dec(v_val_669_);
if (v___y_677_ == 0)
{
lean_object* v_fst_678_; 
v_fst_678_ = lean_ctor_get(v___y_676_, 0);
lean_inc(v_fst_678_);
lean_dec(v___y_676_);
if (!lean_is_scalar(v_fst_678_))
{
lean_object* v_val_681_; uint8_t v_tag_682_; 
v_val_681_ = lean_ctor_get(v_fst_678_, 0);
lean_inc(v_val_681_);
lean_dec_ref_known(v_fst_678_, 1);
v_tag_682_ = 0;
struct lean_results_1 _res = {v_val_681_, v_tag_682_};
return _res;
}
else
{
uint8_t v_tag_679_; lean_object* v___x_680_; 
v_tag_679_ = 0;
v___x_680_ = lean_box(v___x_672_);
struct lean_results_1 _res = {v___x_680_, v_tag_679_};
return _res;
}
}
else
{
uint8_t v_tag_683_; 
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_676_, v_tag_683_};
return _res;
}
}
}
else
{
uint8_t v___x_688_; uint8_t v_tag_689_; lean_object* v___x_690_; 
lean_dec(v___y_667_);
lean_dec_ref(v_pat_655_);
lean_dec_ref(v_lhs_654_);
v___x_688_ = 0;
v_tag_689_ = 0;
v___x_690_ = lean_box(v___x_688_);
struct lean_results_1 _res = {v___x_690_, v_tag_689_};
return _res;
}
}
else
{
uint8_t v_tag_691_; 
lean_dec_ref(v_pat_655_);
lean_dec_ref(v_lhs_654_);
v_tag_691_ = 1;
struct lean_results_1 _res = {v___y_667_, v_tag_691_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___boxed(lean_object* v_e_692_, lean_object* v_lhs_693_, lean_object* v_pat_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_res_706_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild(v_e_692_, v_lhs_693_, v_pat_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
v_res_706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_706_, 0, _res.v0);
}
lean_dec(v_a_704_);
lean_dec_ref(v_a_703_);
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_a_696_);
lean_dec(v_a_695_);
lean_dec_ref(v_e_692_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg___boxed(lean_object** _args){
lean_object* v___x_707_ = _args[0];
lean_object* v_upperBound_708_ = _args[1];
lean_object* v___y_709_ = _args[2];
lean_object* v___y_710_ = _args[3];
lean_object* v_e_711_ = _args[4];
lean_object* v_a_712_ = _args[5];
lean_object* v_b_713_ = _args[6];
lean_object* v___y_714_ = _args[7];
lean_object* v___y_715_ = _args[8];
lean_object* v___y_716_ = _args[9];
lean_object* v___y_717_ = _args[10];
lean_object* v___y_718_ = _args[11];
lean_object* v___y_719_ = _args[12];
lean_object* v___y_720_ = _args[13];
lean_object* v___y_721_ = _args[14];
lean_object* v___y_722_ = _args[15];
lean_object* v___y_723_ = _args[16];
lean_object* v___y_724_ = _args[17];
_start:
{
uint8_t v___x_22003__boxed_725_; lean_object* v_res_726_; 
v___x_22003__boxed_725_ = lean_unbox(v___x_707_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg(v___x_22003__boxed_725_, v_upperBound_708_, v___y_709_, v___y_710_, v_e_711_, v_a_712_, v_b_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
v_res_726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_726_, 0, _res.v0);
}
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
lean_dec(v___y_719_);
lean_dec_ref(v___y_718_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v_e_711_);
lean_dec_ref(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v_upperBound_708_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_val_727_ = _args[0];
lean_object* v___y_728_ = _args[1];
lean_object* v_e_729_ = _args[2];
lean_object* v_pat_730_ = _args[3];
lean_object* v_as_x27_731_ = _args[4];
lean_object* v_b_732_ = _args[5];
lean_object* v___y_733_ = _args[6];
lean_object* v___y_734_ = _args[7];
lean_object* v___y_735_ = _args[8];
lean_object* v___y_736_ = _args[9];
lean_object* v___y_737_ = _args[10];
lean_object* v___y_738_ = _args[11];
lean_object* v___y_739_ = _args[12];
lean_object* v___y_740_ = _args[13];
lean_object* v___y_741_ = _args[14];
lean_object* v___y_742_ = _args[15];
lean_object* v___y_743_ = _args[16];
_start:
{
lean_object* v_res_744_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg(v_val_727_, v___y_728_, v_e_729_, v_pat_730_, v_as_x27_731_, v_b_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v_res_744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_744_, 0, _res.v0);
}
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
lean_dec(v___y_740_);
lean_dec_ref(v___y_739_);
lean_dec(v___y_738_);
lean_dec_ref(v___y_737_);
lean_dec(v___y_736_);
lean_dec_ref(v___y_735_);
lean_dec(v___y_734_);
lean_dec(v___y_733_);
lean_dec(v_as_x27_731_);
lean_dec_ref(v_pat_730_);
lean_dec_ref(v_e_729_);
lean_dec_ref(v___y_728_);
lean_dec_ref(v_val_727_);
return v_res_744_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0(uint8_t v___x_745_, lean_object* v_upperBound_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v_e_749_, lean_object* v_inst_750_, lean_object* v_R_751_, lean_object* v_a_752_, lean_object* v_b_753_, lean_object* v_c_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___redArg(v___x_745_, v_upperBound_746_, v___y_747_, v___y_748_, v_e_749_, v_a_752_, v_b_753_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0___boxed(lean_object** _args){
lean_object* v___x_768_ = _args[0];
lean_object* v_upperBound_769_ = _args[1];
lean_object* v___y_770_ = _args[2];
lean_object* v___y_771_ = _args[3];
lean_object* v_e_772_ = _args[4];
lean_object* v_inst_773_ = _args[5];
lean_object* v_R_774_ = _args[6];
lean_object* v_a_775_ = _args[7];
lean_object* v_b_776_ = _args[8];
lean_object* v_c_777_ = _args[9];
lean_object* v___y_778_ = _args[10];
lean_object* v___y_779_ = _args[11];
lean_object* v___y_780_ = _args[12];
lean_object* v___y_781_ = _args[13];
lean_object* v___y_782_ = _args[14];
lean_object* v___y_783_ = _args[15];
lean_object* v___y_784_ = _args[16];
lean_object* v___y_785_ = _args[17];
lean_object* v___y_786_ = _args[18];
lean_object* v___y_787_ = _args[19];
lean_object* v___y_788_ = _args[20];
_start:
{
uint8_t v___x_22258__boxed_789_; lean_object* v_res_790_; 
v___x_22258__boxed_789_ = lean_unbox(v___x_768_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__0(v___x_22258__boxed_789_, v_upperBound_769_, v___y_770_, v___y_771_, v_e_772_, v_inst_773_, v_R_774_, v_a_775_, v_b_776_, v_c_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v_e_772_);
lean_dec_ref(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v_upperBound_769_);
return v_res_790_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1(lean_object* v_val_791_, lean_object* v___y_792_, lean_object* v_e_793_, lean_object* v_pat_794_, lean_object* v_as_795_, lean_object* v_as_x27_796_, lean_object* v_b_797_, lean_object* v_a_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___redArg(v_val_791_, v___y_792_, v_e_793_, v_pat_794_, v_as_x27_796_, v_b_797_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1___boxed(lean_object** _args){
lean_object* v_val_812_ = _args[0];
lean_object* v___y_813_ = _args[1];
lean_object* v_e_814_ = _args[2];
lean_object* v_pat_815_ = _args[3];
lean_object* v_as_816_ = _args[4];
lean_object* v_as_x27_817_ = _args[5];
lean_object* v_b_818_ = _args[6];
lean_object* v_a_819_ = _args[7];
lean_object* v___y_820_ = _args[8];
lean_object* v___y_821_ = _args[9];
lean_object* v___y_822_ = _args[10];
lean_object* v___y_823_ = _args[11];
lean_object* v___y_824_ = _args[12];
lean_object* v___y_825_ = _args[13];
lean_object* v___y_826_ = _args[14];
lean_object* v___y_827_ = _args[15];
lean_object* v___y_828_ = _args[16];
lean_object* v___y_829_ = _args[17];
lean_object* v___y_830_ = _args[18];
_start:
{
lean_object* v_res_831_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild_spec__1(v_val_812_, v___y_813_, v_e_814_, v_pat_815_, v_as_816_, v_as_x27_817_, v_b_818_, v_a_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v_res_831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_831_, 0, _res.v0);
}
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec(v___y_820_);
lean_dec(v_as_x27_817_);
lean_dec(v_as_816_);
lean_dec_ref(v_pat_815_);
lean_dec_ref(v_e_814_);
lean_dec_ref(v___y_813_);
lean_dec_ref(v_val_812_);
return v_res_831_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0(lean_object* v___x_832_, lean_object* v_body_833_, lean_object* v_____r_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; uint8_t v_tag_848_; 
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_832_);
lean_ctor_set(v___x_846_, 1, v_body_833_);
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
v_tag_848_ = 0;
struct lean_results_1 _res = {v___x_847_, v_tag_848_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0___boxed(lean_object* v___x_849_, lean_object* v_body_850_, lean_object* v_____r_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0(v___x_849_, v_body_850_, v_____r_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec(v___y_852_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(lean_object* v___f_864_, lean_object* v_x_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = lean_box(0);
lean_inc(v___y_875_);
lean_inc_ref(v___y_874_);
lean_inc(v___y_873_);
lean_inc_ref(v___y_872_);
lean_inc(v___y_871_);
lean_inc_ref(v___y_870_);
lean_inc(v___y_869_);
lean_inc_ref(v___y_868_);
lean_inc(v___y_867_);
lean_inc(v___y_866_);
v___x_878_ = lean_apply_12(v___f_864_, v___x_877_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_878_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_878_);
lean_dec_ref(v___x_878_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1___boxed(lean_object* v___f_879_, lean_object* v_x_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
lean_object* v_res_892_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(v___f_879_, v_x_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_);
v_res_892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_892_, 0, _res.v0);
}
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec(v___y_881_);
return v_res_892_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg(lean_object* v_e_902_, lean_object* v_a_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v___y_916_; lean_object* v_snd_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_1019_; 
v_snd_925_ = lean_ctor_get(v_a_903_, 1);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_a_903_);
if (v_isSharedCheck_1019_ == 0)
{
lean_object* v_unused_1020_; 
v_unused_1020_ = lean_ctor_get(v_a_903_, 0);
lean_dec(v_unused_1020_);
v___x_927_ = v_a_903_;
v_isShared_928_ = v_isSharedCheck_1019_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_snd_925_);
lean_dec(v_a_903_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_1019_;
goto v_resetjp_926_;
}
v___jp_915_:
{
if (lean_ptr_tag(v___y_916_) == 0)
{
lean_object* v_a_917_; 
v_a_917_ = lean_ctor_get(v___y_916_, 0);
lean_inc(v_a_917_);
lean_dec_ref_known(v___y_916_, 1);
if (lean_obj_tag(v_a_917_) == 0)
{
lean_object* v_a_918_; uint8_t v_tag_919_; 
v_a_918_ = lean_ctor_get(v_a_917_, 0);
lean_inc(v_a_918_);
lean_dec_ref_known(v_a_917_, 1);
v_tag_919_ = 0;
struct lean_results_1 _res = {v_a_918_, v_tag_919_};
return _res;
}
else
{
lean_object* v_a_920_; 
v_a_920_ = lean_ctor_get(v_a_917_, 0);
lean_inc(v_a_920_);
lean_dec_ref_known(v_a_917_, 1);
v_a_903_ = v_a_920_;
goto _start;
}
}
else
{
lean_object* v_a_923_; uint8_t v_tag_924_; 
v_a_923_ = lean_ctor_get(v___y_916_, 0);
lean_inc(v_a_923_);
lean_dec_ref_known(v___y_916_, 1);
v_tag_924_ = 1;
struct lean_results_1 _res = {v_a_923_, v_tag_924_};
return _res;
}
}
v_resetjp_926_:
{
if (lean_obj_tag(v_snd_925_) == 7)
{
lean_object* v_binderType_929_; lean_object* v_body_930_; lean_object* v___x_931_; lean_object* v___f_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
v_binderType_929_ = lean_ctor_get(v_snd_925_, 1);
v_body_930_ = lean_ctor_get(v_snd_925_, 2);
v___x_931_ = lean_box(0);
lean_inc_ref(v_body_930_);
v___f_932_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0___boxed), 14, 2);
lean_closure_set(v___f_932_, 0, v___x_931_);
lean_closure_set(v___f_932_, 1, v_body_930_);
lean_inc_ref(v_binderType_929_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_929_, v___y_911_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v___x_935_; uint8_t v___x_936_; 
v___x_935_ = l_Lean_Expr_cleanupAnnotations(v___y_933_);
lean_dec(v___y_933_);
v___x_936_ = l_Lean_Expr_isApp(v___x_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; 
lean_dec_ref(v___x_935_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v___x_937_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(v___f_932_, v___x_937_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_938_, 0, _res.v0);
}
v___y_916_ = v___x_938_;
goto v___jp_915_;
}
else
{
lean_object* v___x_939_; uint8_t v___x_940_; 
v___x_939_ = l_Lean_Expr_appFnCleanup___redArg(v___x_935_);
v___x_940_ = l_Lean_Expr_isApp(v___x_939_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; lean_object* v___x_942_; 
lean_dec_ref(v___x_939_);
lean_dec_ref(v___x_935_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v___x_941_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(v___f_932_, v___x_941_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_942_, 0, _res.v0);
}
v___y_916_ = v___x_942_;
goto v___jp_915_;
}
else
{
lean_object* v___x_943_; uint8_t v___x_944_; 
v___x_943_ = l_Lean_Expr_appFnCleanup___redArg(v___x_939_);
v___x_944_ = l_Lean_Expr_isApp(v___x_943_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; lean_object* v___x_946_; 
lean_dec_ref(v___x_943_);
lean_dec_ref(v___x_939_);
lean_dec_ref(v___x_935_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v___x_945_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(v___f_932_, v___x_945_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_946_, 0, _res.v0);
}
v___y_916_ = v___x_946_;
goto v___jp_915_;
}
else
{
lean_object* v_arg_947_; lean_object* v___x_948_; lean_object* v___x_949_; uint8_t v___x_950_; 
v_arg_947_ = lean_ctor_get(v___x_935_, 1);
lean_inc_ref(v_arg_947_);
lean_dec_ref(v___x_935_);
v___x_948_ = l_Lean_Expr_appFnCleanup___redArg(v___x_943_);
v___x_949_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__1));
v___x_950_ = l_Lean_Expr_isConstOf(v___x_948_, v___x_949_);
if (v___x_950_ == 0)
{
uint8_t v___x_951_; 
lean_dec_ref(v___x_939_);
v___x_951_ = l_Lean_Expr_isApp(v___x_948_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; lean_object* v___x_953_; 
lean_dec_ref(v___x_948_);
lean_dec_ref(v_arg_947_);
lean_dec_ref(v___x_943_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v___x_952_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(v___f_932_, v___x_952_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_953_, 0, _res.v0);
}
v___y_916_ = v___x_953_;
goto v___jp_915_;
}
else
{
lean_object* v___x_954_; lean_object* v___x_955_; uint8_t v___x_956_; 
v___x_954_ = l_Lean_Expr_appFnCleanup___redArg(v___x_948_);
v___x_955_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__3));
v___x_956_ = l_Lean_Expr_isConstOf(v___x_954_, v___x_955_);
lean_dec_ref(v___x_954_);
if (v___x_956_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; 
lean_dec_ref(v___x_948_);
lean_dec_ref(v_arg_947_);
lean_dec_ref(v___x_943_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v___x_964_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__1(v___f_932_, v___x_964_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_965_, 0, _res.v0);
}
v___y_916_ = v___x_965_;
goto v___jp_915_;
}
else
{
lean_object* v_arg_966_; lean_object* v_arg_967_; lean_object* v___y_968_; uint8_t v___y_969_; 
lean_dec_ref(v___f_932_);
v_arg_966_ = lean_ctor_get(v___x_943_, 1);
lean_inc_ref(v_arg_966_);
lean_dec_ref(v___x_943_);
v_arg_967_ = lean_ctor_get(v___x_948_, 1);
lean_inc_ref(v_arg_967_);
lean_dec_ref(v___x_948_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_902_, v_arg_967_, v___y_904_);
v___y_968_ = _res.v0;
v___y_969_ = _res.v1;
}
lean_dec_ref(v_arg_967_);
if (v___y_969_ == 0)
{
uint8_t v___x_970_; 
v___x_970_ = lean_unbox(v___y_968_);
lean_dec(v___y_968_);
if (v___x_970_ == 0)
{
lean_object* v___y_971_; uint8_t v___y_972_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_902_, v_arg_966_, v___y_904_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
if (v___y_972_ == 0)
{
uint8_t v___x_973_; 
v___x_973_ = lean_unbox(v___y_971_);
lean_dec(v___y_971_);
if (v___x_973_ == 0)
{
lean_object* v___y_974_; uint8_t v___y_975_; 
lean_del_object(v___x_927_);
lean_inc_ref(v_arg_966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild(v_e_902_, v_arg_966_, v_arg_947_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_974_ = _res.v0;
v___y_975_ = _res.v1;
}
if (v___y_975_ == 0)
{
uint8_t v___x_979_; 
v___x_979_ = l_Lean_Expr_hasLooseBVars(v_arg_966_);
lean_dec_ref(v_arg_966_);
if (v___x_979_ == 0)
{
uint8_t v___x_980_; 
v___x_980_ = lean_unbox(v___y_974_);
lean_dec(v___y_974_);
if (v___x_980_ == 0)
{
lean_inc_ref(v_body_930_);
lean_dec_ref_known(v_snd_925_, 3);
goto v___jp_976_;
}
else
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v_tag_984_; 
v___x_981_ = lean_box(v___x_956_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v___x_981_);
v___x_983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
lean_ctor_set(v___x_983_, 1, v_snd_925_);
v_tag_984_ = 0;
struct lean_results_1 _res = {v___x_983_, v_tag_984_};
return _res;
}
}
else
{
lean_inc_ref(v_body_930_);
lean_dec(v___y_974_);
lean_dec_ref_known(v_snd_925_, 3);
goto v___jp_976_;
}
v___jp_976_:
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0(v___x_931_, v_body_930_, v___x_977_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_978_, 0, _res.v0);
}
v___y_916_ = v___x_978_;
goto v___jp_915_;
}
}
else
{
uint8_t v_tag_985_; 
lean_dec_ref(v_arg_966_);
lean_dec_ref_known(v_snd_925_, 3);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___y_974_, v_tag_985_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_966_);
lean_dec_ref(v_arg_947_);
goto v___jp_957_;
}
}
else
{
uint8_t v_tag_986_; 
lean_dec_ref(v_arg_966_);
lean_dec_ref(v_arg_947_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_971_, v_tag_986_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_966_);
lean_dec_ref(v_arg_947_);
goto v___jp_957_;
}
}
else
{
uint8_t v_tag_987_; 
lean_dec_ref(v_arg_966_);
lean_dec_ref(v_arg_947_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_968_, v_tag_987_};
return _res;
}
}
v___jp_957_:
{
lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_961_; 
v___x_958_ = lean_box(v___x_956_);
v___x_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_959_);
v___x_961_ = v___x_927_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v___x_959_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_snd_925_);
v___x_961_ = v_reuseFailAlloc_963_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
uint8_t v_tag_962_; 
v_tag_962_ = 0;
struct lean_results_1 _res = {v___x_961_, v_tag_962_};
return _res;
}
}
}
}
else
{
lean_object* v_arg_988_; lean_object* v___y_989_; uint8_t v___y_990_; 
lean_dec_ref(v___x_948_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v___f_932_);
v_arg_988_ = lean_ctor_get(v___x_939_, 1);
lean_inc_ref(v_arg_988_);
lean_dec_ref(v___x_939_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_902_, v_arg_988_, v___y_904_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
if (v___y_990_ == 0)
{
uint8_t v___x_991_; 
v___x_991_ = lean_unbox(v___y_989_);
lean_dec(v___y_989_);
if (v___x_991_ == 0)
{
lean_object* v___y_992_; uint8_t v___y_993_; 
lean_inc_ref(v_arg_988_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild(v_e_902_, v_arg_988_, v_arg_947_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
uint8_t v___x_997_; 
v___x_997_ = l_Lean_Expr_hasLooseBVars(v_arg_988_);
lean_dec_ref(v_arg_988_);
if (v___x_997_ == 0)
{
uint8_t v___x_998_; 
v___x_998_ = lean_unbox(v___y_992_);
lean_dec(v___y_992_);
if (v___x_998_ == 0)
{
lean_inc_ref(v_body_930_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
goto v___jp_994_;
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_999_ = lean_box(v___x_950_);
v___x_1000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1000_, 0, v___x_999_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_1000_);
v___x_1002_ = v___x_927_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v___x_1000_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_snd_925_);
v___x_1002_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
uint8_t v_tag_1003_; 
v_tag_1003_ = 0;
struct lean_results_1 _res = {v___x_1002_, v_tag_1003_};
return _res;
}
}
}
else
{
lean_inc_ref(v_body_930_);
lean_dec(v___y_992_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
goto v___jp_994_;
}
v___jp_994_:
{
lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_995_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___lam__0(v___x_931_, v_body_930_, v___x_995_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___x_996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_996_, 0, _res.v0);
}
v___y_916_ = v___x_996_;
goto v___jp_915_;
}
}
else
{
uint8_t v_tag_1005_; 
lean_dec_ref(v_arg_988_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v_tag_1005_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1005_};
return _res;
}
}
else
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1009_; 
lean_dec_ref(v_arg_988_);
lean_dec_ref(v_arg_947_);
v___x_1006_ = lean_box(v___x_950_);
v___x_1007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1006_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_1007_);
v___x_1009_ = v___x_927_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1007_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_snd_925_);
v___x_1009_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
uint8_t v_tag_1010_; 
v_tag_1010_ = 0;
struct lean_results_1 _res = {v___x_1009_, v_tag_1010_};
return _res;
}
}
}
else
{
uint8_t v_tag_1012_; 
lean_dec_ref(v_arg_988_);
lean_dec_ref(v_arg_947_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v_tag_1012_ = 1;
struct lean_results_1 _res = {v___y_989_, v_tag_1012_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1013_; 
lean_dec_ref(v___f_932_);
lean_dec_ref_known(v_snd_925_, 3);
lean_del_object(v___x_927_);
v_tag_1013_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_1013_};
return _res;
}
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1016_; 
v___x_1014_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___closed__4));
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_1014_);
v___x_1016_ = v___x_927_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1014_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_snd_925_);
v___x_1016_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
uint8_t v_tag_1017_; 
v_tag_1017_ = 0;
struct lean_results_1 _res = {v___x_1016_, v_tag_1017_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg___boxed(lean_object* v_e_1021_, lean_object* v_a_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
lean_object* v_res_1034_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg(v_e_1021_, v_a_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
lean_dec(v___y_1026_);
lean_dec_ref(v___y_1025_);
lean_dec(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v_e_1021_);
return v_res_1034_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent(lean_object* v_e_1042_, lean_object* v_parent_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v___y_1059_; uint8_t v___y_1060_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_parent_1043_, v_a_1051_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
if (v___y_1060_ == 0)
{
lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = l_Lean_Expr_cleanupAnnotations(v___y_1059_);
lean_dec(v___y_1059_);
v___x_1062_ = l_Lean_Expr_isApp(v___x_1061_);
if (v___x_1062_ == 0)
{
lean_dec_ref(v___x_1061_);
goto v___jp_1055_;
}
else
{
lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1063_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1061_);
v___x_1064_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___closed__3));
v___x_1065_ = l_Lean_Expr_isConstOf(v___x_1063_, v___x_1064_);
lean_dec_ref(v___x_1063_);
if (v___x_1065_ == 0)
{
lean_dec_ref(v___x_1061_);
goto v___jp_1055_;
}
else
{
lean_object* v_arg_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___y_1069_; uint8_t v___y_1070_; 
v_arg_1066_ = lean_ctor_get(v___x_1061_, 1);
lean_inc_ref(v_arg_1066_);
lean_dec_ref(v___x_1061_);
v___x_1067_ = lean_box(0);
v___x_1068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1067_);
lean_ctor_set(v___x_1068_, 1, v_arg_1066_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg(v_e_1042_, v___x_1068_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v___y_1069_ = _res.v0;
v___y_1070_ = _res.v1;
}
if (v___y_1070_ == 0)
{
lean_object* v_fst_1071_; 
v_fst_1071_ = lean_ctor_get(v___y_1069_, 0);
lean_inc(v_fst_1071_);
lean_dec(v___y_1069_);
if (!lean_is_scalar(v_fst_1071_))
{
lean_object* v_val_1075_; uint8_t v_tag_1076_; 
v_val_1075_ = lean_ctor_get(v_fst_1071_, 0);
lean_inc(v_val_1075_);
lean_dec_ref_known(v_fst_1071_, 1);
v_tag_1076_ = 0;
struct lean_results_1 _res = {v_val_1075_, v_tag_1076_};
return _res;
}
else
{
uint8_t v___x_1072_; uint8_t v_tag_1073_; lean_object* v___x_1074_; 
v___x_1072_ = 0;
v_tag_1073_ = 0;
v___x_1074_ = lean_box(v___x_1072_);
struct lean_results_1 _res = {v___x_1074_, v_tag_1073_};
return _res;
}
}
else
{
uint8_t v_tag_1077_; 
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___y_1069_, v_tag_1077_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1078_; 
v_tag_1078_ = 1;
struct lean_results_1 _res = {v___y_1059_, v_tag_1078_};
return _res;
}
v___jp_1055_:
{
uint8_t v___x_1056_; uint8_t v_tag_1057_; lean_object* v___x_1058_; 
v___x_1056_ = 0;
v_tag_1057_ = 0;
v___x_1058_ = lean_box(v___x_1056_);
struct lean_results_1 _res = {v___x_1058_, v_tag_1057_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent___boxed(lean_object* v_e_1079_, lean_object* v_parent_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v_res_1092_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent(v_e_1079_, v_parent_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_);
v_res_1092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1092_, 0, _res.v0);
}
lean_dec(v_a_1090_);
lean_dec_ref(v_a_1089_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec(v_a_1081_);
lean_dec_ref(v_e_1079_);
return v_res_1092_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0(lean_object* v_e_1093_, lean_object* v_inst_1094_, lean_object* v_a_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___redArg(v_e_1093_, v_a_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0___boxed(lean_object* v_e_1109_, lean_object* v_inst_1110_, lean_object* v_a_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent_spec__0(v_e_1109_, v_inst_1110_, v_a_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
v_res_1123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1123_, 0, _res.v0);
}
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v_e_1109_);
return v_res_1123_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(lean_object* v_msg_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v___x_1136_; lean_object* v___x_31015__overap_1137_; lean_object* v___x_1138_; 
v___x_1136_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__1___closed__0);
v___x_31015__overap_1137_ = lean_panic_fn_borrowed(v___x_1136_, v_msg_1124_);
lean_inc(v___y_1134_);
lean_inc_ref(v___y_1133_);
lean_inc(v___y_1132_);
lean_inc_ref(v___y_1131_);
lean_inc(v___y_1130_);
lean_inc_ref(v___y_1129_);
lean_inc(v___y_1128_);
lean_inc_ref(v___y_1127_);
lean_inc(v___y_1126_);
lean_inc(v___y_1125_);
v___x_1138_ = lean_apply_11(v___x_31015__overap_1137_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1138_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1138_);
lean_dec_ref(v___x_1138_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0___boxed(lean_object* v_msg_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v_res_1151_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v_msg_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v_res_1151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1151_, 0, _res.v0);
}
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec(v___y_1140_);
return v_res_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1(lean_object* v_msgData_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
lean_object* v___x_1158_; lean_object* v_env_1159_; uint8_t v___x_1160_; lean_object* v_env_1161_; lean_object* v___x_1162_; lean_object* v_toCold_1163_; lean_object* v_mctx_1164_; lean_object* v_lctx_1165_; lean_object* v_options_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v_tag_1169_; 
v___x_1158_ = lean_st_ref_get(v___y_1156_);
v_env_1159_ = lean_ctor_get(v___x_1158_, 0);
lean_inc_ref(v_env_1159_);
lean_dec(v___x_1158_);
v___x_1160_ = 0;
v_env_1161_ = l_Lean_Environment_setRecordingDeps(v_env_1159_, v___x_1160_);
v___x_1162_ = lean_st_ref_get(v___y_1154_);
v_toCold_1163_ = lean_ctor_get(v___y_1155_, 0);
v_mctx_1164_ = lean_ctor_get(v___x_1162_, 0);
lean_inc_ref(v_mctx_1164_);
lean_dec(v___x_1162_);
v_lctx_1165_ = lean_ctor_get(v___y_1153_, 2);
v_options_1166_ = lean_ctor_get(v_toCold_1163_, 2);
lean_inc_ref(v_options_1166_);
lean_inc_ref(v_lctx_1165_);
v___x_1167_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1167_, 0, v_env_1161_);
lean_ctor_set(v___x_1167_, 1, v_mctx_1164_);
lean_ctor_set(v___x_1167_, 2, v_lctx_1165_);
lean_ctor_set(v___x_1167_, 3, v_options_1166_);
v___x_1168_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v_msgData_1152_);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1169_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1___boxed(lean_object* v_msgData_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v_res_1176_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1(v_msgData_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v_res_1176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1176_, 0, _res.v0);
}
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
return v_res_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(lean_object* v_msg_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
lean_object* v_ref_1183_; lean_object* v___y_1184_; uint8_t v___y_1185_; lean_object* v___x_1186_; uint8_t v_tag_1187_; 
v_ref_1183_ = lean_ctor_get(v___y_1180_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1(v_msg_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v___y_1184_ = _res.v0;
v___y_1185_ = _res.v1;
}
lean_inc(v_ref_1183_);
v___x_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1186_, 0, v_ref_1183_);
lean_ctor_set(v___x_1186_, 1, v___y_1184_);
v_tag_1187_ = 1;
struct lean_results_1 _res = {v___x_1186_, v_tag_1187_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg___boxed(lean_object* v_msg_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(v_msg_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg(lean_object* v_e_1195_, uint8_t v_a_1196_, lean_object* v_as_1197_, size_t v_sz_1198_, size_t v_i_1199_, uint8_t v_b_1200_, lean_object* v___y_1201_){
_start:
{
uint8_t v___x_1203_; 
v___x_1203_ = lean_usize_dec_lt(v_i_1199_, v_sz_1198_);
if (v___x_1203_ == 0)
{
uint8_t v_tag_1204_; lean_object* v___x_1205_; 
v_tag_1204_ = 0;
v___x_1205_ = lean_box(v_b_1200_);
struct lean_results_1 _res = {v___x_1205_, v_tag_1204_};
return _res;
}
else
{
lean_object* v_a_1206_; lean_object* v___y_1207_; uint8_t v___y_1208_; 
v_a_1206_ = lean_array_uget_borrowed(v_as_1197_, v_i_1199_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_1195_, v_a_1206_, v___y_1201_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
uint8_t v___x_1209_; 
v___x_1209_ = lean_unbox(v___y_1207_);
lean_dec(v___y_1207_);
if (v___x_1209_ == 0)
{
size_t v___x_1210_; size_t v___x_1211_; 
v___x_1210_ = ((size_t)1ULL);
v___x_1211_ = lean_usize_add(v_i_1199_, v___x_1210_);
v_i_1199_ = v___x_1211_;
goto _start;
}
else
{
uint8_t v_tag_1214_; lean_object* v___x_1215_; 
v_tag_1214_ = 0;
v___x_1215_ = lean_box(v_a_1196_);
struct lean_results_1 _res = {v___x_1215_, v_tag_1214_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1207_, v___y_1208_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg___boxed(lean_object* v_e_1216_, lean_object* v_a_1217_, lean_object* v_as_1218_, lean_object* v_sz_1219_, lean_object* v_i_1220_, lean_object* v_b_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
uint8_t v_a_35800__boxed_1224_; size_t v_sz_boxed_1225_; size_t v_i_boxed_1226_; uint8_t v_b_boxed_1227_; lean_object* v_res_1228_; 
v_a_35800__boxed_1224_ = lean_unbox(v_a_1217_);
v_sz_boxed_1225_ = lean_unbox_usize(v_sz_1219_);
lean_dec(v_sz_1219_);
v_i_boxed_1226_ = lean_unbox_usize(v_i_1220_);
lean_dec(v_i_1220_);
v_b_boxed_1227_ = lean_unbox(v_b_1221_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg(v_e_1216_, v_a_35800__boxed_1224_, v_as_1218_, v_sz_boxed_1225_, v_i_boxed_1226_, v_b_boxed_1227_, v___y_1222_);
v_res_1228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1228_, 0, _res.v0);
}
lean_dec(v___y_1222_);
lean_dec_ref(v_as_1218_);
lean_dec_ref(v_e_1216_);
return v_res_1228_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1231_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__1));
v___x_1232_ = lean_unsigned_to_nat(10u);
v___x_1233_ = lean_unsigned_to_nat(119u);
v___x_1234_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__0));
v___x_1235_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_1236_ = l_mkPanicMessageWithDecl(v___x_1235_, v___x_1234_, v___x_1233_, v___x_1232_, v___x_1231_);
return v___x_1236_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1238_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__3));
v___x_1239_ = lean_unsigned_to_nat(8u);
v___x_1240_ = lean_unsigned_to_nat(101u);
v___x_1241_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__0));
v___x_1242_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_1243_ = l_mkPanicMessageWithDecl(v___x_1242_, v___x_1241_, v___x_1240_, v___x_1239_, v___x_1238_);
return v___x_1243_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1245_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__5));
v___x_1246_ = l_Lean_stringToMessageData(v___x_1245_);
return v___x_1246_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__7));
v___x_1249_ = l_Lean_stringToMessageData(v___x_1248_);
return v___x_1249_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg(lean_object* v_e_1250_, uint8_t v_a_1251_, lean_object* v_as_x27_1252_, lean_object* v_b_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
if (!lean_is_scalar(v_as_x27_1252_))
{
lean_object* v_head_1266_; lean_object* v_tail_1267_; lean_object* v___y_1269_; lean_object* v___x_1278_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1299_; lean_object* v___y_1300_; lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v___y_1304_; lean_object* v___y_1305_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1308_; uint8_t v_found_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1345_; uint8_t v_found_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1363_; uint8_t v___y_1364_; 
v_head_1266_ = lean_ctor_get(v_as_x27_1252_, 0);
v_tail_1267_ = lean_ctor_get(v_as_x27_1252_, 1);
v___x_1278_ = lean_box(0);
lean_inc(v_head_1266_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_useFunCC___redArg(v_head_1266_, v___y_1254_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
uint8_t v___y_1366_; lean_object* v___y_1367_; uint8_t v___x_1399_; 
v___x_1399_ = l_Lean_Expr_isApp(v_head_1266_);
if (v___x_1399_ == 0)
{
lean_dec(v___y_1363_);
goto v___jp_1380_;
}
else
{
uint8_t v___x_1400_; 
v___x_1400_ = lean_unbox(v___y_1363_);
lean_dec(v___y_1363_);
if (v___x_1400_ == 0)
{
goto v___jp_1380_;
}
else
{
v_as_x27_1252_ = v_tail_1267_;
v_b_1253_ = v___x_1278_;
goto _start;
}
}
v___jp_1365_:
{
size_t v_sz_1368_; size_t v___x_1369_; lean_object* v___y_1370_; uint8_t v___y_1371_; 
v_sz_1368_ = lean_array_size(v___y_1367_);
v___x_1369_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg(v_e_1250_, v_a_1251_, v___y_1367_, v_sz_1368_, v___x_1369_, v___y_1366_, v___y_1254_);
v___y_1370_ = _res.v0;
v___y_1371_ = _res.v1;
}
lean_dec_ref(v___y_1367_);
if (v___y_1371_ == 0)
{
if (lean_obj_tag(v_head_1266_) == 7)
{
lean_object* v_binderType_1372_; lean_object* v_body_1373_; lean_object* v___y_1374_; uint8_t v___y_1375_; uint8_t v___x_1376_; 
v_binderType_1372_ = lean_ctor_get(v_head_1266_, 1);
v_body_1373_ = lean_ctor_get(v_head_1266_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_1250_, v_binderType_1372_, v___y_1254_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
v___x_1376_ = lean_unbox(v___y_1374_);
lean_dec(v___y_1374_);
if (v___x_1376_ == 0)
{
uint8_t v___x_1377_; 
v___x_1377_ = lean_unbox(v___y_1370_);
lean_dec(v___y_1370_);
lean_inc_ref(v_body_1373_);
v___y_1345_ = v_body_1373_;
v_found_1346_ = v___x_1377_;
v___y_1347_ = v___y_1254_;
v___y_1348_ = v___y_1255_;
v___y_1349_ = v___y_1256_;
v___y_1350_ = v___y_1257_;
v___y_1351_ = v___y_1258_;
v___y_1352_ = v___y_1259_;
v___y_1353_ = v___y_1260_;
v___y_1354_ = v___y_1261_;
v___y_1355_ = v___y_1262_;
v___y_1356_ = v___y_1263_;
goto v___jp_1344_;
}
else
{
lean_dec(v___y_1370_);
lean_inc_ref(v_body_1373_);
v___y_1345_ = v_body_1373_;
v_found_1346_ = v_a_1251_;
v___y_1347_ = v___y_1254_;
v___y_1348_ = v___y_1255_;
v___y_1349_ = v___y_1256_;
v___y_1350_ = v___y_1257_;
v___y_1351_ = v___y_1258_;
v___y_1352_ = v___y_1259_;
v___y_1353_ = v___y_1260_;
v___y_1354_ = v___y_1261_;
v___y_1355_ = v___y_1262_;
v___y_1356_ = v___y_1263_;
goto v___jp_1344_;
}
}
else
{
uint8_t v___x_1378_; 
v___x_1378_ = lean_unbox(v___y_1370_);
lean_dec(v___y_1370_);
v_found_1318_ = v___x_1378_;
v___y_1319_ = v___y_1254_;
v___y_1320_ = v___y_1255_;
v___y_1321_ = v___y_1256_;
v___y_1322_ = v___y_1257_;
v___y_1323_ = v___y_1258_;
v___y_1324_ = v___y_1259_;
v___y_1325_ = v___y_1260_;
v___y_1326_ = v___y_1261_;
v___y_1327_ = v___y_1262_;
v___y_1328_ = v___y_1263_;
goto v___jp_1317_;
}
}
else
{
uint8_t v_tag_1379_; 
lean_dec_ref(v_e_1250_);
v_tag_1379_ = 1;
struct lean_results_1 _res = {v___y_1370_, v_tag_1379_};
return _res;
}
}
v___jp_1380_:
{
uint8_t v___x_1381_; 
v___x_1381_ = l_Lean_Meta_Grind_isMatchCond(v_head_1266_);
if (v___x_1381_ == 0)
{
uint8_t v___x_1382_; 
v___x_1382_ = l_Lean_Expr_isApp(v_head_1266_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; 
v___x_1383_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondNestedChild___closed__1));
v___y_1366_ = v___x_1381_;
v___y_1367_ = v___x_1383_;
goto v___jp_1365_;
}
else
{
lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1384_ = l_Lean_Expr_getAppNumArgs(v_head_1266_);
v___x_1385_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1384_, v_head_1266_);
lean_dec(v___x_1384_);
v___y_1366_ = v___x_1381_;
v___y_1367_ = v___x_1385_;
goto v___jp_1365_;
}
}
else
{
lean_object* v___y_1386_; uint8_t v___y_1387_; 
lean_inc(v_head_1266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent(v_e_1250_, v_head_1266_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1386_ = _res.v0;
v___y_1387_ = _res.v1;
}
if (v___y_1387_ == 0)
{
uint8_t v___x_1388_; 
v___x_1388_ = lean_unbox(v___y_1386_);
lean_dec(v___y_1386_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1389_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6);
v___x_1390_ = l_Lean_MessageData_ofExpr(v_e_1250_);
v___x_1391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1389_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
v___x_1392_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8);
v___x_1393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1391_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
lean_inc(v_head_1266_);
v___x_1394_ = l_Lean_MessageData_ofExpr(v_head_1266_);
v___x_1395_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1393_);
lean_ctor_set(v___x_1395_, 1, v___x_1394_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(v___x_1395_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
}
else
{
v___y_1299_ = v___y_1254_;
v___y_1300_ = v___y_1255_;
v___y_1301_ = v___y_1256_;
v___y_1302_ = v___y_1257_;
v___y_1303_ = v___y_1258_;
v___y_1304_ = v___y_1259_;
v___y_1305_ = v___y_1260_;
v___y_1306_ = v___y_1261_;
v___y_1307_ = v___y_1262_;
v___y_1308_ = v___y_1263_;
goto v___jp_1298_;
}
}
else
{
uint8_t v_tag_1398_; 
lean_dec_ref(v_e_1250_);
v_tag_1398_ = 1;
struct lean_results_1 _res = {v___y_1386_, v_tag_1398_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1403_; 
lean_dec_ref(v_e_1250_);
v_tag_1403_ = 1;
struct lean_results_1 _res = {v___y_1363_, v_tag_1403_};
return _res;
}
v___jp_1268_:
{
if (lean_ptr_tag(v___y_1269_) == 0)
{
lean_object* v_a_1270_; 
v_a_1270_ = lean_ctor_get(v___y_1269_, 0);
lean_inc(v_a_1270_);
lean_dec_ref_known(v___y_1269_, 1);
if (lean_obj_tag(v_a_1270_) == 0)
{
lean_object* v_a_1271_; uint8_t v_tag_1272_; 
lean_dec_ref(v_e_1250_);
v_a_1271_ = lean_ctor_get(v_a_1270_, 0);
lean_inc(v_a_1271_);
lean_dec_ref_known(v_a_1270_, 1);
v_tag_1272_ = 0;
struct lean_results_1 _res = {v_a_1271_, v_tag_1272_};
return _res;
}
else
{
lean_object* v_a_1273_; 
v_a_1273_ = lean_ctor_get(v_a_1270_, 0);
lean_inc(v_a_1273_);
lean_dec_ref_known(v_a_1270_, 1);
v_as_x27_1252_ = v_tail_1267_;
v_b_1253_ = v_a_1273_;
goto _start;
}
}
else
{
lean_object* v_a_1276_; uint8_t v_tag_1277_; 
lean_dec_ref(v_e_1250_);
v_a_1276_ = lean_ctor_get(v___y_1269_, 0);
lean_inc(v_a_1276_);
lean_dec_ref_known(v___y_1269_, 1);
v_tag_1277_ = 1;
struct lean_results_1 _res = {v_a_1276_, v_tag_1277_};
return _res;
}
}
v___jp_1279_:
{
lean_object* v___y_1291_; uint8_t v___y_1292_; uint8_t v___x_1293_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_1250_, v___y_1280_, v___y_1281_);
v___y_1291_ = _res.v0;
v___y_1292_ = _res.v1;
}
lean_dec_ref(v___y_1280_);
v___x_1293_ = lean_unbox(v___y_1291_);
lean_dec(v___y_1291_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1294_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_1294_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___x_1295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1295_, 0, _res.v0);
}
v___y_1269_ = v___x_1295_;
goto v___jp_1268_;
}
else
{
v_as_x27_1252_ = v_tail_1267_;
v_b_1253_ = v___x_1278_;
goto _start;
}
}
v___jp_1298_:
{
lean_object* v___y_1309_; uint8_t v___y_1310_; 
lean_inc(v_head_1266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkMatchCondParent(v_e_1250_, v_head_1266_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
v___y_1309_ = _res.v0;
v___y_1310_ = _res.v1;
}
if (v___y_1310_ == 0)
{
uint8_t v___x_1311_; 
v___x_1311_ = lean_unbox(v___y_1309_);
lean_dec(v___y_1309_);
if (v___x_1311_ == 0)
{
lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1312_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_1312_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
v___x_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1313_, 0, _res.v0);
}
v___y_1269_ = v___x_1313_;
goto v___jp_1268_;
}
else
{
v_as_x27_1252_ = v_tail_1267_;
v_b_1253_ = v___x_1278_;
goto _start;
}
}
else
{
uint8_t v_tag_1316_; 
lean_dec_ref(v_e_1250_);
v_tag_1316_ = 1;
struct lean_results_1 _res = {v___y_1309_, v_tag_1316_};
return _res;
}
}
v___jp_1317_:
{
if (v_found_1318_ == 0)
{
lean_object* v___x_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; uint8_t v___x_1332_; 
v___x_1329_ = l_Lean_Expr_getAppFn(v_head_1266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_1250_, v___x_1329_, v___y_1319_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
v___x_1332_ = lean_unbox(v___y_1330_);
lean_dec(v___y_1330_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
lean_dec_ref(v___x_1329_);
v___x_1333_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__6);
v___x_1334_ = l_Lean_MessageData_ofExpr(v_e_1250_);
v___x_1335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1333_);
lean_ctor_set(v___x_1335_, 1, v___x_1334_);
v___x_1336_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__8);
v___x_1337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1335_);
lean_ctor_set(v___x_1337_, 1, v___x_1336_);
lean_inc(v_head_1266_);
v___x_1338_ = l_Lean_MessageData_ofExpr(v_head_1266_);
v___x_1339_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1337_);
lean_ctor_set(v___x_1339_, 1, v___x_1338_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(v___x_1339_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
}
else
{
v___y_1280_ = v___x_1329_;
v___y_1281_ = v___y_1319_;
v___y_1282_ = v___y_1320_;
v___y_1283_ = v___y_1321_;
v___y_1284_ = v___y_1322_;
v___y_1285_ = v___y_1323_;
v___y_1286_ = v___y_1324_;
v___y_1287_ = v___y_1325_;
v___y_1288_ = v___y_1326_;
v___y_1289_ = v___y_1327_;
v___y_1290_ = v___y_1328_;
goto v___jp_1279_;
}
}
else
{
v_as_x27_1252_ = v_tail_1267_;
v_b_1253_ = v___x_1278_;
goto _start;
}
}
v___jp_1344_:
{
uint8_t v___x_1357_; 
v___x_1357_ = l_Lean_Expr_hasLooseBVars(v___y_1345_);
if (v___x_1357_ == 0)
{
lean_object* v___y_1358_; uint8_t v___y_1359_; uint8_t v___x_1360_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkChild___redArg(v_e_1250_, v___y_1345_, v___y_1347_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
lean_dec_ref(v___y_1345_);
v___x_1360_ = lean_unbox(v___y_1358_);
lean_dec(v___y_1358_);
if (v___x_1360_ == 0)
{
v_found_1318_ = v_found_1346_;
v___y_1319_ = v___y_1347_;
v___y_1320_ = v___y_1348_;
v___y_1321_ = v___y_1349_;
v___y_1322_ = v___y_1350_;
v___y_1323_ = v___y_1351_;
v___y_1324_ = v___y_1352_;
v___y_1325_ = v___y_1353_;
v___y_1326_ = v___y_1354_;
v___y_1327_ = v___y_1355_;
v___y_1328_ = v___y_1356_;
goto v___jp_1317_;
}
else
{
v_as_x27_1252_ = v_tail_1267_;
v_b_1253_ = v___x_1278_;
goto _start;
}
}
else
{
lean_dec_ref(v___y_1345_);
v_found_1318_ = v_found_1346_;
v___y_1319_ = v___y_1347_;
v___y_1320_ = v___y_1348_;
v___y_1321_ = v___y_1349_;
v___y_1322_ = v___y_1350_;
v___y_1323_ = v___y_1351_;
v___y_1324_ = v___y_1352_;
v___y_1325_ = v___y_1353_;
v___y_1326_ = v___y_1354_;
v___y_1327_ = v___y_1355_;
v___y_1328_ = v___y_1356_;
goto v___jp_1317_;
}
}
}
else
{
uint8_t v_tag_1265_; 
lean_dec_ref(v_e_1250_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v_b_1253_, v_tag_1265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___boxed(lean_object* v_e_1404_, lean_object* v_a_1405_, lean_object* v_as_x27_1406_, lean_object* v_b_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
uint8_t v_a_35925__boxed_1419_; lean_object* v_res_1420_; 
v_a_35925__boxed_1419_ = lean_unbox(v_a_1405_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg(v_e_1404_, v_a_35925__boxed_1419_, v_as_x27_1406_, v_b_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v_res_1420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1420_, 0, _res.v0);
}
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
lean_dec(v___y_1413_);
lean_dec_ref(v___y_1412_);
lean_dec(v___y_1411_);
lean_dec_ref(v___y_1410_);
lean_dec(v___y_1409_);
lean_dec(v___y_1408_);
lean_dec(v_as_x27_1406_);
return v_res_1420_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__1(void){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1422_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__0));
v___x_1423_ = lean_unsigned_to_nat(6u);
v___x_1424_ = lean_unsigned_to_nat(122u);
v___x_1425_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg___closed__0));
v___x_1426_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_1427_ = l_mkPanicMessageWithDecl(v___x_1426_, v___x_1425_, v___x_1424_, v___x_1423_, v___x_1422_);
return v___x_1427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(lean_object* v_e_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v___y_1440_; uint8_t v___y_1441_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isRoot___redArg(v_e_1428_, v_a_1429_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
if (v___y_1441_ == 0)
{
uint8_t v___x_1442_; 
v___x_1442_ = lean_unbox(v___y_1440_);
if (v___x_1442_ == 0)
{
lean_object* v___y_1443_; uint8_t v___y_1444_; 
lean_dec(v___y_1440_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_e_1428_, v_a_1429_);
v___y_1443_ = _res.v0;
v___y_1444_ = _res.v1;
}
lean_dec_ref(v_e_1428_);
if (v___y_1444_ == 0)
{
uint8_t v___x_1445_; 
v___x_1445_ = l_Lean_Meta_Grind_ParentSet_isEmpty(v___y_1443_);
lean_dec(v___y_1443_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
v___x_1446_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__1, &l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___closed__1);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__4(v___x_1446_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_);
}
else
{
lean_object* v___x_1449_; uint8_t v_tag_1450_; 
v___x_1449_ = lean_box(0);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
}
else
{
uint8_t v_tag_1451_; 
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1443_, v_tag_1451_};
return _res;
}
}
else
{
lean_object* v___y_1452_; uint8_t v___y_1453_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_e_1428_, v_a_1429_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; lean_object* v___y_1457_; uint8_t v___y_1458_; 
v___x_1454_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_1452_);
lean_dec(v___y_1452_);
v___x_1455_ = lean_box(0);
v___x_1456_ = lean_unbox(v___y_1440_);
lean_dec(v___y_1440_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg(v_e_1428_, v___x_1456_, v___x_1454_, v___x_1455_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_);
v___y_1457_ = _res.v0;
v___y_1458_ = _res.v1;
}
lean_dec(v___x_1454_);
if (v___y_1458_ == 0)
{
uint8_t v_tag_1459_; 
lean_dec(v___y_1457_);
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1455_, v_tag_1459_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1457_, v___y_1458_};
return _res;
}
}
else
{
uint8_t v_tag_1460_; 
lean_dec(v___y_1440_);
lean_dec_ref(v_e_1428_);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1460_};
return _res;
}
}
}
else
{
uint8_t v_tag_1461_; 
lean_dec_ref(v_e_1428_);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1440_, v_tag_1461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents___boxed(lean_object* v_e_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_){
_start:
{
lean_object* v_res_1474_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(v_e_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_);
v_res_1474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1474_, 0, _res.v0);
}
lean_dec(v_a_1472_);
lean_dec_ref(v_a_1471_);
lean_dec(v_a_1470_);
lean_dec_ref(v_a_1469_);
lean_dec(v_a_1468_);
lean_dec_ref(v_a_1467_);
lean_dec(v_a_1466_);
lean_dec_ref(v_a_1465_);
lean_dec(v_a_1464_);
lean_dec(v_a_1463_);
return v_res_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1(lean_object* v_00_u03b1_1475_, lean_object* v_msg_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(v_msg_1476_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___boxed(lean_object* v_00_u03b1_1490_, lean_object* v_msg_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v_res_1503_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1(v_00_u03b1_1490_, v_msg_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_);
v_res_1503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1503_, 0, _res.v0);
}
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec(v___y_1492_);
return v_res_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2(lean_object* v_e_1504_, uint8_t v_a_1505_, lean_object* v_as_1506_, size_t v_sz_1507_, size_t v_i_1508_, uint8_t v_b_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___redArg(v_e_1504_, v_a_1505_, v_as_1506_, v_sz_1507_, v_i_1508_, v_b_1509_, v___y_1510_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2___boxed(lean_object** _args){
lean_object* v_e_1523_ = _args[0];
lean_object* v_a_1524_ = _args[1];
lean_object* v_as_1525_ = _args[2];
lean_object* v_sz_1526_ = _args[3];
lean_object* v_i_1527_ = _args[4];
lean_object* v_b_1528_ = _args[5];
lean_object* v___y_1529_ = _args[6];
lean_object* v___y_1530_ = _args[7];
lean_object* v___y_1531_ = _args[8];
lean_object* v___y_1532_ = _args[9];
lean_object* v___y_1533_ = _args[10];
lean_object* v___y_1534_ = _args[11];
lean_object* v___y_1535_ = _args[12];
lean_object* v___y_1536_ = _args[13];
lean_object* v___y_1537_ = _args[14];
lean_object* v___y_1538_ = _args[15];
lean_object* v___y_1539_ = _args[16];
_start:
{
uint8_t v_a_36382__boxed_1540_; size_t v_sz_boxed_1541_; size_t v_i_boxed_1542_; uint8_t v_b_boxed_1543_; lean_object* v_res_1544_; 
v_a_36382__boxed_1540_ = lean_unbox(v_a_1524_);
v_sz_boxed_1541_ = lean_unbox_usize(v_sz_1526_);
lean_dec(v_sz_1526_);
v_i_boxed_1542_ = lean_unbox_usize(v_i_1527_);
lean_dec(v_i_1527_);
v_b_boxed_1543_ = lean_unbox(v_b_1528_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__2(v_e_1523_, v_a_36382__boxed_1540_, v_as_1525_, v_sz_boxed_1541_, v_i_boxed_1542_, v_b_boxed_1543_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
lean_dec(v___y_1532_);
lean_dec_ref(v___y_1531_);
lean_dec(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec_ref(v_as_1525_);
lean_dec_ref(v_e_1523_);
return v_res_1544_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3(lean_object* v_e_1545_, uint8_t v_a_1546_, lean_object* v_as_1547_, lean_object* v_as_x27_1548_, lean_object* v_b_1549_, lean_object* v_a_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___redArg(v_e_1545_, v_a_1546_, v_as_x27_1548_, v_b_1549_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3___boxed(lean_object** _args){
lean_object* v_e_1564_ = _args[0];
lean_object* v_a_1565_ = _args[1];
lean_object* v_as_1566_ = _args[2];
lean_object* v_as_x27_1567_ = _args[3];
lean_object* v_b_1568_ = _args[4];
lean_object* v_a_1569_ = _args[5];
lean_object* v___y_1570_ = _args[6];
lean_object* v___y_1571_ = _args[7];
lean_object* v___y_1572_ = _args[8];
lean_object* v___y_1573_ = _args[9];
lean_object* v___y_1574_ = _args[10];
lean_object* v___y_1575_ = _args[11];
lean_object* v___y_1576_ = _args[12];
lean_object* v___y_1577_ = _args[13];
lean_object* v___y_1578_ = _args[14];
lean_object* v___y_1579_ = _args[15];
lean_object* v___y_1580_ = _args[16];
_start:
{
uint8_t v_a_36424__boxed_1581_; lean_object* v_res_1582_; 
v_a_36424__boxed_1581_ = lean_unbox(v_a_1565_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__3(v_e_1564_, v_a_36424__boxed_1581_, v_as_1566_, v_as_x27_1567_, v_b_1568_, v_a_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
v_res_1582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1582_, 0, _res.v0);
}
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
lean_dec(v___y_1571_);
lean_dec(v___y_1570_);
lean_dec(v_as_x27_1567_);
lean_dec(v_as_1566_);
return v_res_1582_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1585_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__1));
v___x_1586_ = lean_unsigned_to_nat(6u);
v___x_1587_ = lean_unsigned_to_nat(133u);
v___x_1588_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__0));
v___x_1589_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_1590_ = l_mkPanicMessageWithDecl(v___x_1589_, v___x_1588_, v___x_1587_, v___x_1586_, v___x_1585_);
return v___x_1590_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1592_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__3));
v___x_1593_ = lean_unsigned_to_nat(6u);
v___x_1594_ = lean_unsigned_to_nat(131u);
v___x_1595_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__0));
v___x_1596_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_1597_ = l_mkPanicMessageWithDecl(v___x_1596_, v___x_1595_, v___x_1594_, v___x_1593_, v___x_1592_);
return v___x_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg(lean_object* v_upperBound_1598_, lean_object* v_a_1599_, lean_object* v___x_1600_, lean_object* v_a_1601_, lean_object* v_b_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v_a_1615_; lean_object* v___y_1621_; uint8_t v___x_1628_; 
v___x_1628_ = lean_nat_dec_lt(v_a_1601_, v_upperBound_1598_);
if (v___x_1628_ == 0)
{
uint8_t v_tag_1629_; 
lean_dec(v_a_1601_);
v_tag_1629_ = 0;
struct lean_results_1 _res = {v_b_1602_, v_tag_1629_};
return _res;
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1631_; size_t v___x_1632_; size_t v___x_1633_; uint8_t v___x_1634_; 
v___x_1630_ = l_Lean_instInhabitedExpr;
v___x_1631_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1630_, v_a_1599_, v_a_1601_);
v___x_1632_ = lean_ptr_addr(v___x_1600_);
v___x_1633_ = lean_ptr_addr(v___x_1631_);
v___x_1634_ = lean_usize_dec_eq(v___x_1632_, v___x_1633_);
if (v___x_1634_ == 0)
{
uint8_t v___x_1635_; 
v___x_1635_ = lean_expr_equal(v___x_1600_, v___x_1631_);
lean_dec(v___x_1631_);
if (v___x_1635_ == 0)
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_box(0);
v_a_1615_ = v___x_1636_;
goto v___jp_1614_;
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1637_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_1637_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___x_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1638_, 0, _res.v0);
}
v___y_1621_ = v___x_1638_;
goto v___jp_1620_;
}
}
else
{
lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_dec(v___x_1631_);
v___x_1639_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_1639_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___x_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1640_, 0, _res.v0);
}
v___y_1621_ = v___x_1640_;
goto v___jp_1620_;
}
}
v___jp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1616_ = lean_unsigned_to_nat(1u);
v___x_1617_ = lean_nat_add(v_a_1601_, v___x_1616_);
lean_dec(v_a_1601_);
v_a_1601_ = v___x_1617_;
v_b_1602_ = v_a_1615_;
goto _start;
}
v___jp_1620_:
{
if (lean_ptr_tag(v___y_1621_) == 0)
{
lean_object* v_a_1622_; 
v_a_1622_ = lean_ctor_get(v___y_1621_, 0);
lean_inc(v_a_1622_);
lean_dec_ref_known(v___y_1621_, 1);
if (lean_obj_tag(v_a_1622_) == 0)
{
lean_object* v_a_1623_; uint8_t v_tag_1624_; 
lean_dec(v_a_1601_);
v_a_1623_ = lean_ctor_get(v_a_1622_, 0);
lean_inc(v_a_1623_);
lean_dec_ref_known(v_a_1622_, 1);
v_tag_1624_ = 0;
struct lean_results_1 _res = {v_a_1623_, v_tag_1624_};
return _res;
}
else
{
lean_object* v_a_1625_; 
v_a_1625_ = lean_ctor_get(v_a_1622_, 0);
lean_inc(v_a_1625_);
lean_dec_ref_known(v_a_1622_, 1);
v_a_1615_ = v_a_1625_;
goto v___jp_1614_;
}
}
else
{
lean_object* v_a_1626_; uint8_t v_tag_1627_; 
lean_dec(v_a_1601_);
v_a_1626_ = lean_ctor_get(v___y_1621_, 0);
lean_inc(v_a_1626_);
lean_dec_ref_known(v___y_1621_, 1);
v_tag_1627_ = 1;
struct lean_results_1 _res = {v_a_1626_, v_tag_1627_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg___boxed(lean_object* v_upperBound_1641_, lean_object* v_a_1642_, lean_object* v___x_1643_, lean_object* v_a_1644_, lean_object* v_b_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_){
_start:
{
lean_object* v_res_1657_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg(v_upperBound_1641_, v_a_1642_, v___x_1643_, v_a_1644_, v_b_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v_res_1657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1657_, 0, _res.v0);
}
lean_dec(v___y_1655_);
lean_dec_ref(v___y_1654_);
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec_ref(v___x_1643_);
lean_dec_ref(v_a_1642_);
lean_dec(v_upperBound_1641_);
return v_res_1657_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg(lean_object* v_upperBound_1658_, lean_object* v___x_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_b_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
uint8_t v___x_1674_; 
v___x_1674_ = lean_nat_dec_lt(v_a_1661_, v_upperBound_1658_);
if (v___x_1674_ == 0)
{
uint8_t v_tag_1675_; 
lean_dec(v_a_1661_);
v_tag_1675_ = 0;
struct lean_results_1 _res = {v_b_1662_, v_tag_1675_};
return _res;
}
else
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___y_1681_; uint8_t v___y_1682_; 
v___x_1676_ = lean_box(0);
v___x_1677_ = l_Lean_instInhabitedExpr;
v___x_1678_ = lean_unsigned_to_nat(1u);
v___x_1679_ = lean_nat_add(v_a_1661_, v___x_1678_);
v___x_1680_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1677_, v_a_1660_, v_a_1661_);
lean_dec(v_a_1661_);
lean_inc(v___x_1679_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg(v___x_1659_, v_a_1660_, v___x_1680_, v___x_1679_, v___x_1676_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
v___y_1681_ = _res.v0;
v___y_1682_ = _res.v1;
}
lean_dec(v___x_1680_);
if (v___y_1682_ == 0)
{
lean_dec(v___y_1681_);
v_a_1661_ = v___x_1679_;
v_b_1662_ = v___x_1676_;
goto _start;
}
else
{
lean_dec(v___x_1679_);
struct lean_results_1 _res = {v___y_1681_, v___y_1682_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg___boxed(lean_object* v_upperBound_1685_, lean_object* v___x_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_b_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v_res_1701_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg(v_upperBound_1685_, v___x_1686_, v_a_1687_, v_a_1688_, v_b_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_);
v_res_1701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1701_, 0, _res.v0);
}
lean_dec(v___y_1699_);
lean_dec_ref(v___y_1698_);
lean_dec(v___y_1697_);
lean_dec_ref(v___y_1696_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec_ref(v_a_1687_);
lean_dec(v___x_1686_);
lean_dec(v_upperBound_1685_);
return v_res_1701_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq(lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v___y_1713_; uint8_t v___y_1714_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getExprs___redArg(v_a_1702_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
lean_object* v_size_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___y_1718_; uint8_t v___y_1719_; 
v_size_1715_ = lean_ctor_get(v___y_1713_, 2);
lean_inc(v_size_1715_);
v___x_1716_ = lean_unsigned_to_nat(0u);
v___x_1717_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg(v_size_1715_, v_size_1715_, v___y_1713_, v___x_1716_, v___x_1717_, v_a_1702_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_);
v___y_1718_ = _res.v0;
v___y_1719_ = _res.v1;
}
lean_dec(v___y_1713_);
lean_dec(v_size_1715_);
if (v___y_1719_ == 0)
{
uint8_t v_tag_1720_; 
lean_dec(v___y_1718_);
v_tag_1720_ = 0;
struct lean_results_1 _res = {v___x_1717_, v_tag_1720_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1718_, v___y_1719_};
return _res;
}
}
else
{
uint8_t v_tag_1721_; 
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___y_1713_, v_tag_1721_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq___boxed(lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_){
_start:
{
lean_object* v_res_1733_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq(v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_, v_a_1731_);
v_res_1733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1733_, 0, _res.v0);
}
lean_dec(v_a_1731_);
lean_dec_ref(v_a_1730_);
lean_dec(v_a_1729_);
lean_dec_ref(v_a_1728_);
lean_dec(v_a_1727_);
lean_dec_ref(v_a_1726_);
lean_dec(v_a_1725_);
lean_dec_ref(v_a_1724_);
lean_dec(v_a_1723_);
lean_dec(v_a_1722_);
return v_res_1733_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0(lean_object* v_upperBound_1734_, lean_object* v_a_1735_, lean_object* v___x_1736_, lean_object* v_inst_1737_, lean_object* v_R_1738_, lean_object* v_a_1739_, lean_object* v_b_1740_, lean_object* v_c_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___redArg(v_upperBound_1734_, v_a_1735_, v___x_1736_, v_a_1739_, v_b_1740_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0___boxed(lean_object** _args){
lean_object* v_upperBound_1755_ = _args[0];
lean_object* v_a_1756_ = _args[1];
lean_object* v___x_1757_ = _args[2];
lean_object* v_inst_1758_ = _args[3];
lean_object* v_R_1759_ = _args[4];
lean_object* v_a_1760_ = _args[5];
lean_object* v_b_1761_ = _args[6];
lean_object* v_c_1762_ = _args[7];
lean_object* v___y_1763_ = _args[8];
lean_object* v___y_1764_ = _args[9];
lean_object* v___y_1765_ = _args[10];
lean_object* v___y_1766_ = _args[11];
lean_object* v___y_1767_ = _args[12];
lean_object* v___y_1768_ = _args[13];
lean_object* v___y_1769_ = _args[14];
lean_object* v___y_1770_ = _args[15];
lean_object* v___y_1771_ = _args[16];
lean_object* v___y_1772_ = _args[17];
lean_object* v___y_1773_ = _args[18];
_start:
{
lean_object* v_res_1774_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__0(v_upperBound_1755_, v_a_1756_, v___x_1757_, v_inst_1758_, v_R_1759_, v_a_1760_, v_b_1761_, v_c_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_);
v_res_1774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1774_, 0, _res.v0);
}
lean_dec(v___y_1772_);
lean_dec_ref(v___y_1771_);
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec(v___y_1763_);
lean_dec_ref(v___x_1757_);
lean_dec_ref(v_a_1756_);
lean_dec(v_upperBound_1755_);
return v_res_1774_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1(lean_object* v_upperBound_1775_, lean_object* v___x_1776_, lean_object* v_a_1777_, lean_object* v_inst_1778_, lean_object* v_R_1779_, lean_object* v_a_1780_, lean_object* v_b_1781_, lean_object* v_c_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___redArg(v_upperBound_1775_, v___x_1776_, v_a_1777_, v_a_1780_, v_b_1781_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_1796_ = _args[0];
lean_object* v___x_1797_ = _args[1];
lean_object* v_a_1798_ = _args[2];
lean_object* v_inst_1799_ = _args[3];
lean_object* v_R_1800_ = _args[4];
lean_object* v_a_1801_ = _args[5];
lean_object* v_b_1802_ = _args[6];
lean_object* v_c_1803_ = _args[7];
lean_object* v___y_1804_ = _args[8];
lean_object* v___y_1805_ = _args[9];
lean_object* v___y_1806_ = _args[10];
lean_object* v___y_1807_ = _args[11];
lean_object* v___y_1808_ = _args[12];
lean_object* v___y_1809_ = _args[13];
lean_object* v___y_1810_ = _args[14];
lean_object* v___y_1811_ = _args[15];
lean_object* v___y_1812_ = _args[16];
lean_object* v___y_1813_ = _args[17];
lean_object* v___y_1814_ = _args[18];
_start:
{
lean_object* v_res_1815_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq_spec__1(v_upperBound_1796_, v___x_1797_, v_a_1798_, v_inst_1799_, v_R_1800_, v_a_1801_, v_b_1802_, v_c_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v_res_1815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1815_, 0, _res.v0);
}
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec(v___y_1804_);
lean_dec_ref(v_a_1798_);
lean_dec(v___x_1797_);
lean_dec(v_upperBound_1796_);
return v_res_1815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg(lean_object* v_cls_1819_, lean_object* v_msg_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v_ref_1826_; lean_object* v___y_1827_; uint8_t v___y_1828_; lean_object* v___x_1829_; lean_object* v_traceState_1830_; lean_object* v_env_1831_; lean_object* v_nextMacroScope_1832_; lean_object* v_ngen_1833_; lean_object* v_auxDeclNGen_1834_; lean_object* v_cache_1835_; lean_object* v_recordedDeps_1836_; lean_object* v_messages_1837_; lean_object* v_infoState_1838_; lean_object* v_snapshotTasks_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1867_; 
v_ref_1826_ = lean_ctor_get(v___y_1823_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1_spec__1(v_msg_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
v___x_1829_ = lean_st_ref_take(v___y_1824_);
v_traceState_1830_ = lean_ctor_get(v___x_1829_, 4);
v_env_1831_ = lean_ctor_get(v___x_1829_, 0);
v_nextMacroScope_1832_ = lean_ctor_get(v___x_1829_, 1);
v_ngen_1833_ = lean_ctor_get(v___x_1829_, 2);
v_auxDeclNGen_1834_ = lean_ctor_get(v___x_1829_, 3);
v_cache_1835_ = lean_ctor_get(v___x_1829_, 5);
v_recordedDeps_1836_ = lean_ctor_get(v___x_1829_, 6);
v_messages_1837_ = lean_ctor_get(v___x_1829_, 7);
v_infoState_1838_ = lean_ctor_get(v___x_1829_, 8);
v_snapshotTasks_1839_ = lean_ctor_get(v___x_1829_, 9);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1841_ = v___x_1829_;
v_isShared_1842_ = v_isSharedCheck_1867_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_snapshotTasks_1839_);
lean_inc(v_infoState_1838_);
lean_inc(v_messages_1837_);
lean_inc(v_recordedDeps_1836_);
lean_inc(v_cache_1835_);
lean_inc(v_traceState_1830_);
lean_inc(v_auxDeclNGen_1834_);
lean_inc(v_ngen_1833_);
lean_inc(v_nextMacroScope_1832_);
lean_inc(v_env_1831_);
lean_dec(v___x_1829_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1867_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
uint64_t v_tid_1843_; lean_object* v_traces_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1866_; 
v_tid_1843_ = lean_ctor_get_uint64(v_traceState_1830_, sizeof(void*)*1);
v_traces_1844_ = lean_ctor_get(v_traceState_1830_, 0);
v_isSharedCheck_1866_ = !lean_is_exclusive(v_traceState_1830_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1846_ = v_traceState_1830_;
v_isShared_1847_ = v_isSharedCheck_1866_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_traces_1844_);
lean_dec(v_traceState_1830_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1866_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; double v___x_1850_; uint8_t v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1859_; 
v___x_1848_ = lean_box(0);
v___x_1849_ = lean_box(0);
v___x_1850_ = lean_float_of_bits(0ULL);
v___x_1851_ = 0;
v___x_1852_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__0));
v___x_1853_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1853_, 0, v_cls_1819_);
lean_ctor_set(v___x_1853_, 1, v___x_1849_);
lean_ctor_set(v___x_1853_, 2, v___x_1852_);
lean_ctor_set_float(v___x_1853_, sizeof(void*)*3, v___x_1850_);
lean_ctor_set_float(v___x_1853_, sizeof(void*)*3 + 8, v___x_1850_);
lean_ctor_set_uint8(v___x_1853_, sizeof(void*)*3 + 16, v___x_1851_);
v___x_1854_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___closed__1));
v___x_1855_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1853_);
lean_ctor_set(v___x_1855_, 1, v___y_1827_);
lean_ctor_set(v___x_1855_, 2, v___x_1854_);
lean_inc(v_ref_1826_);
v___x_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1856_, 0, v_ref_1826_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = l_Lean_PersistentArray_push___redArg(v_traces_1844_, v___x_1856_);
if (v_isShared_1847_ == 0)
{
lean_ctor_set(v___x_1846_, 0, v___x_1857_);
v___x_1859_ = v___x_1846_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v___x_1857_);
lean_ctor_set_uint64(v_reuseFailAlloc_1865_, sizeof(void*)*1, v_tid_1843_);
v___x_1859_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1861_; 
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 4, v___x_1859_);
v___x_1861_ = v___x_1841_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v_env_1831_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_nextMacroScope_1832_);
lean_ctor_set(v_reuseFailAlloc_1864_, 2, v_ngen_1833_);
lean_ctor_set(v_reuseFailAlloc_1864_, 3, v_auxDeclNGen_1834_);
lean_ctor_set(v_reuseFailAlloc_1864_, 4, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1864_, 5, v_cache_1835_);
lean_ctor_set(v_reuseFailAlloc_1864_, 6, v_recordedDeps_1836_);
lean_ctor_set(v_reuseFailAlloc_1864_, 7, v_messages_1837_);
lean_ctor_set(v_reuseFailAlloc_1864_, 8, v_infoState_1838_);
lean_ctor_set(v_reuseFailAlloc_1864_, 9, v_snapshotTasks_1839_);
v___x_1861_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1862_; uint8_t v_tag_1863_; 
v___x_1862_ = lean_st_ref_put(v___y_1824_, v___x_1861_);
v_tag_1863_ = 0;
struct lean_results_1 _res = {v___x_1848_, v_tag_1863_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg___boxed(lean_object* v_cls_1868_, lean_object* v_msg_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
lean_object* v_res_1875_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg(v_cls_1868_, v_msg_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
v_res_1875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1875_, 0, _res.v0);
}
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
return v_res_1875_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6(void){
_start:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1886_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3));
v___x_1887_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__5));
v___x_1888_ = l_Lean_Name_append(v___x_1887_, v___x_1886_);
return v___x_1888_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__8(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__7));
v___x_1891_ = l_Lean_stringToMessageData(v___x_1890_);
return v___x_1891_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__10(void){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__9));
v___x_1894_ = l_Lean_stringToMessageData(v___x_1893_);
return v___x_1894_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg(lean_object* v_a_1895_, lean_object* v_as_x27_1896_, lean_object* v_b_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
if (!lean_is_scalar(v_as_x27_1896_))
{
lean_object* v_head_1910_; lean_object* v_tail_1911_; lean_object* v___x_1912_; size_t v___x_1913_; size_t v___x_1914_; uint8_t v___x_1915_; 
v_head_1910_ = lean_ctor_get(v_as_x27_1896_, 0);
v_tail_1911_ = lean_ctor_get(v_as_x27_1896_, 1);
v___x_1912_ = lean_box(0);
v___x_1913_ = lean_ptr_addr(v_a_1895_);
v___x_1914_ = lean_ptr_addr(v_head_1910_);
v___x_1915_ = lean_usize_dec_eq(v___x_1913_, v___x_1914_);
if (v___x_1915_ == 0)
{
lean_object* v___y_1916_; uint8_t v___y_1917_; 
lean_inc(v_head_1910_);
lean_inc_ref(v_a_1895_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqHEqProof(v_a_1895_, v_head_1910_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
lean_object* v_toCold_1918_; lean_object* v_options_1919_; lean_object* v_inheritedTraceOptions_1920_; uint8_t v_hasTrace_1921_; lean_object* v___x_1922_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; 
v_toCold_1918_ = lean_ctor_get(v___y_1906_, 0);
v_options_1919_ = lean_ctor_get(v_toCold_1918_, 2);
v_inheritedTraceOptions_1920_ = lean_ctor_get(v_toCold_1918_, 11);
v_hasTrace_1921_ = lean_ctor_get_uint8(v_options_1919_, sizeof(void*)*1);
v___x_1922_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__3));
if (v_hasTrace_1921_ == 0)
{
v___y_1924_ = v___y_1898_;
v___y_1925_ = v___y_1899_;
v___y_1926_ = v___y_1900_;
v___y_1927_ = v___y_1901_;
v___y_1928_ = v___y_1902_;
v___y_1929_ = v___y_1903_;
v___y_1930_ = v___y_1904_;
v___y_1931_ = v___y_1905_;
v___y_1932_ = v___y_1906_;
v___y_1933_ = v___y_1907_;
goto v___jp_1923_;
}
else
{
lean_object* v___x_1960_; uint8_t v___x_1961_; 
v___x_1960_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6);
v___x_1961_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1920_, v_options_1919_, v___x_1960_);
if (v___x_1961_ == 0)
{
v___y_1924_ = v___y_1898_;
v___y_1925_ = v___y_1899_;
v___y_1926_ = v___y_1900_;
v___y_1927_ = v___y_1901_;
v___y_1928_ = v___y_1902_;
v___y_1929_ = v___y_1903_;
v___y_1930_ = v___y_1904_;
v___y_1931_ = v___y_1905_;
v___y_1932_ = v___y_1906_;
v___y_1933_ = v___y_1907_;
goto v___jp_1923_;
}
else
{
lean_object* v___y_1962_; uint8_t v___y_1963_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
v___y_1962_ = _res.v0;
v___y_1963_ = _res.v1;
}
if (v___y_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___y_1969_; uint8_t v___y_1970_; 
lean_dec(v___y_1962_);
lean_inc_ref(v_a_1895_);
v___x_1964_ = l_Lean_MessageData_ofExpr(v_a_1895_);
v___x_1965_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__10, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__10_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__10);
v___x_1966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1964_);
lean_ctor_set(v___x_1966_, 1, v___x_1965_);
lean_inc(v_head_1910_);
v___x_1967_ = l_Lean_MessageData_ofExpr(v_head_1910_);
v___x_1968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1966_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg(v___x_1922_, v___x_1968_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
v___y_1969_ = _res.v0;
v___y_1970_ = _res.v1;
}
if (v___y_1970_ == 0)
{
lean_dec(v___y_1969_);
v___y_1924_ = v___y_1898_;
v___y_1925_ = v___y_1899_;
v___y_1926_ = v___y_1900_;
v___y_1927_ = v___y_1901_;
v___y_1928_ = v___y_1902_;
v___y_1929_ = v___y_1903_;
v___y_1930_ = v___y_1904_;
v___y_1931_ = v___y_1905_;
v___y_1932_ = v___y_1906_;
v___y_1933_ = v___y_1907_;
goto v___jp_1923_;
}
else
{
lean_dec(v___y_1916_);
lean_dec_ref(v_a_1895_);
struct lean_results_1 _res = {v___y_1969_, v___y_1970_};
return _res;
}
}
else
{
lean_dec(v___y_1916_);
lean_dec_ref(v_a_1895_);
struct lean_results_1 _res = {v___y_1962_, v___y_1963_};
return _res;
}
}
}
v___jp_1923_:
{
uint8_t v___x_1934_; lean_object* v___y_1935_; uint8_t v___y_1936_; 
v___x_1934_ = 0;
lean_inc(v___y_1916_);
{
struct lean_results_1 _res = l_Lean_Meta_check(v___y_1916_, v___x_1934_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v___y_1935_ = _res.v0;
v___y_1936_ = _res.v1;
}
if (v___y_1936_ == 0)
{
lean_object* v_toCold_1937_; lean_object* v_options_1938_; uint8_t v_hasTrace_1939_; 
lean_dec(v___y_1935_);
v_toCold_1937_ = lean_ctor_get(v___y_1932_, 0);
v_options_1938_ = lean_ctor_get(v_toCold_1937_, 2);
v_hasTrace_1939_ = lean_ctor_get_uint8(v_options_1938_, sizeof(void*)*1);
if (v_hasTrace_1939_ == 0)
{
lean_dec(v___y_1916_);
v_as_x27_1896_ = v_tail_1911_;
v_b_1897_ = v___x_1912_;
goto _start;
}
else
{
lean_object* v_inheritedTraceOptions_1942_; lean_object* v___x_1943_; uint8_t v___x_1944_; 
v_inheritedTraceOptions_1942_ = lean_ctor_get(v_toCold_1937_, 11);
v___x_1943_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__6);
v___x_1944_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1942_, v_options_1938_, v___x_1943_);
if (v___x_1944_ == 0)
{
lean_dec(v___y_1916_);
v_as_x27_1896_ = v_tail_1911_;
v_b_1897_ = v___x_1912_;
goto _start;
}
else
{
lean_object* v___y_1947_; uint8_t v___y_1948_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
if (v___y_1948_ == 0)
{
lean_object* v___x_1949_; 
lean_dec(v___y_1947_);
v___x_1949_ = lean_infer_type(v___y_1916_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
if (lean_ptr_tag(v___x_1949_) == 0)
{
lean_object* v_a_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___y_1954_; uint8_t v___y_1955_; 
v_a_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_a_1950_);
lean_dec_ref_known(v___x_1949_, 1);
v___x_1951_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__8, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__8_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___closed__8);
v___x_1952_ = l_Lean_MessageData_ofExpr(v_a_1950_);
v___x_1953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1951_);
lean_ctor_set(v___x_1953_, 1, v___x_1952_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg(v___x_1922_, v___x_1953_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
if (v___y_1955_ == 0)
{
lean_dec(v___y_1954_);
v_as_x27_1896_ = v_tail_1911_;
v_b_1897_ = v___x_1912_;
goto _start;
}
else
{
lean_dec_ref(v_a_1895_);
struct lean_results_1 _res = {v___y_1954_, v___y_1955_};
return _res;
}
}
else
{
lean_object* v_a_1958_; uint8_t v_tag_1959_; 
lean_dec_ref(v_a_1895_);
v_a_1958_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1949_, 1);
v_tag_1959_ = 1;
struct lean_results_1 _res = {v_a_1958_, v_tag_1959_};
return _res;
}
}
else
{
lean_dec(v___y_1916_);
lean_dec_ref(v_a_1895_);
struct lean_results_1 _res = {v___y_1947_, v___y_1948_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1916_);
lean_dec_ref(v_a_1895_);
struct lean_results_1 _res = {v___y_1935_, v___y_1936_};
return _res;
}
}
}
else
{
uint8_t v_tag_1971_; 
lean_dec_ref(v_a_1895_);
v_tag_1971_ = 1;
struct lean_results_1 _res = {v___y_1916_, v_tag_1971_};
return _res;
}
}
else
{
v_as_x27_1896_ = v_tail_1911_;
v_b_1897_ = v___x_1912_;
goto _start;
}
}
else
{
uint8_t v_tag_1909_; 
lean_dec_ref(v_a_1895_);
v_tag_1909_ = 0;
struct lean_results_1 _res = {v_b_1897_, v_tag_1909_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg___boxed(lean_object* v_a_1974_, lean_object* v_as_x27_1975_, lean_object* v_b_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
lean_object* v_res_1988_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg(v_a_1974_, v_as_x27_1975_, v_b_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v_res_1988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1988_, 0, _res.v0);
}
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec(v___y_1977_);
lean_dec(v_as_x27_1975_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg(lean_object* v_a_1989_, lean_object* v_as_x27_1990_, lean_object* v_b_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
if (!lean_is_scalar(v_as_x27_1990_))
{
lean_object* v_head_2004_; lean_object* v_tail_2005_; lean_object* v___x_2006_; lean_object* v___y_2007_; uint8_t v___y_2008_; 
v_head_2004_ = lean_ctor_get(v_as_x27_1990_, 0);
v_tail_2005_ = lean_ctor_get(v_as_x27_1990_, 1);
v___x_2006_ = lean_box(0);
lean_inc(v_head_2004_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg(v_head_2004_, v_a_1989_, v___x_2006_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
if (v___y_2008_ == 0)
{
lean_dec(v___y_2007_);
v_as_x27_1990_ = v_tail_2005_;
v_b_1991_ = v___x_2006_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2007_, v___y_2008_};
return _res;
}
}
else
{
uint8_t v_tag_2003_; 
v_tag_2003_ = 0;
struct lean_results_1 _res = {v_b_1991_, v_tag_2003_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg___boxed(lean_object* v_a_2011_, lean_object* v_as_x27_2012_, lean_object* v_b_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v_res_2025_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg(v_a_2011_, v_as_x27_2012_, v_b_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
v_res_2025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2025_, 0, _res.v0);
}
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec(v___y_2015_);
lean_dec(v___y_2014_);
lean_dec(v_as_x27_2012_);
lean_dec(v_a_2011_);
return v_res_2025_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg(lean_object* v_as_x27_2026_, lean_object* v_b_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
if (!lean_is_scalar(v_as_x27_2026_))
{
lean_object* v_head_2040_; lean_object* v_tail_2041_; lean_object* v___x_2042_; lean_object* v___y_2043_; uint8_t v___y_2044_; 
v_head_2040_ = lean_ctor_get(v_as_x27_2026_, 0);
v_tail_2041_ = lean_ctor_get(v_as_x27_2026_, 1);
v___x_2042_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg(v_head_2040_, v_head_2040_, v___x_2042_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
v___y_2043_ = _res.v0;
v___y_2044_ = _res.v1;
}
if (v___y_2044_ == 0)
{
lean_dec(v___y_2043_);
v_as_x27_2026_ = v_tail_2041_;
v_b_2027_ = v___x_2042_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2043_, v___y_2044_};
return _res;
}
}
else
{
uint8_t v_tag_2039_; 
v_tag_2039_ = 0;
struct lean_results_1 _res = {v_b_2027_, v_tag_2039_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg___boxed(lean_object* v_as_x27_2047_, lean_object* v_b_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_){
_start:
{
lean_object* v_res_2060_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg(v_as_x27_2047_, v_b_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
v_res_2060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2060_, 0, _res.v0);
}
lean_dec(v___y_2058_);
lean_dec_ref(v___y_2057_);
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec(v___y_2050_);
lean_dec(v___y_2049_);
lean_dec(v_as_x27_2047_);
return v_res_2060_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs(lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_){
_start:
{
lean_object* v___x_2072_; uint8_t v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___y_2076_; uint8_t v___y_2077_; 
v___x_2072_ = lean_st_ref_get(v_a_2061_);
v___x_2073_ = 0;
v___x_2074_ = l_Lean_Meta_Grind_Goal_getEqcs(v___x_2072_, v___x_2073_);
v___x_2075_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg(v___x_2074_, v___x_2075_, v_a_2061_, v_a_2062_, v_a_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
lean_dec(v___x_2074_);
if (v___y_2077_ == 0)
{
uint8_t v_tag_2078_; 
lean_dec(v___y_2076_);
v_tag_2078_ = 0;
struct lean_results_1 _res = {v___x_2075_, v_tag_2078_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2076_, v___y_2077_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs___boxed(lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_){
_start:
{
lean_object* v_res_2090_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs(v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_);
v_res_2090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2090_, 0, _res.v0);
}
lean_dec(v_a_2088_);
lean_dec_ref(v_a_2087_);
lean_dec(v_a_2086_);
lean_dec_ref(v_a_2085_);
lean_dec(v_a_2084_);
lean_dec_ref(v_a_2083_);
lean_dec(v_a_2082_);
lean_dec_ref(v_a_2081_);
lean_dec(v_a_2080_);
lean_dec(v_a_2079_);
return v_res_2090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0(lean_object* v_cls_2091_, lean_object* v_msg_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___redArg(v_cls_2091_, v_msg_2092_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0___boxed(lean_object* v_cls_2106_, lean_object* v_msg_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
lean_object* v_res_2119_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__0(v_cls_2106_, v_msg_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_);
v_res_2119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2119_, 0, _res.v0);
}
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
lean_dec(v___y_2109_);
lean_dec(v___y_2108_);
return v_res_2119_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1(lean_object* v_a_2120_, lean_object* v_as_2121_, lean_object* v_as_x27_2122_, lean_object* v_b_2123_, lean_object* v_a_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___redArg(v_a_2120_, v_as_x27_2122_, v_b_2123_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1___boxed(lean_object* v_a_2138_, lean_object* v_as_2139_, lean_object* v_as_x27_2140_, lean_object* v_b_2141_, lean_object* v_a_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
lean_object* v_res_2154_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__1(v_a_2138_, v_as_2139_, v_as_x27_2140_, v_b_2141_, v_a_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_);
v_res_2154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2154_, 0, _res.v0);
}
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec(v___y_2150_);
lean_dec_ref(v___y_2149_);
lean_dec(v___y_2148_);
lean_dec_ref(v___y_2147_);
lean_dec(v___y_2146_);
lean_dec_ref(v___y_2145_);
lean_dec(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec(v_as_x27_2140_);
lean_dec(v_as_2139_);
return v_res_2154_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2(lean_object* v_a_2155_, lean_object* v_as_2156_, lean_object* v_as_x27_2157_, lean_object* v_b_2158_, lean_object* v_a_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___redArg(v_a_2155_, v_as_x27_2157_, v_b_2158_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2___boxed(lean_object* v_a_2173_, lean_object* v_as_2174_, lean_object* v_as_x27_2175_, lean_object* v_b_2176_, lean_object* v_a_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v_res_2189_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__2(v_a_2173_, v_as_2174_, v_as_x27_2175_, v_b_2176_, v_a_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
v_res_2189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2189_, 0, _res.v0);
}
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
lean_dec(v___y_2181_);
lean_dec_ref(v___y_2180_);
lean_dec(v___y_2179_);
lean_dec(v___y_2178_);
lean_dec(v_as_x27_2175_);
lean_dec(v_as_2174_);
lean_dec(v_a_2173_);
return v_res_2189_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3(lean_object* v_as_2190_, lean_object* v_as_x27_2191_, lean_object* v_b_2192_, lean_object* v_a_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___redArg(v_as_x27_2191_, v_b_2192_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3___boxed(lean_object* v_as_2207_, lean_object* v_as_x27_2208_, lean_object* v_b_2209_, lean_object* v_a_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v_res_2222_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs_spec__3(v_as_2207_, v_as_x27_2208_, v_b_2209_, v_a_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2216_);
lean_dec_ref(v___y_2215_);
lean_dec(v___y_2214_);
lean_dec_ref(v___y_2213_);
lean_dec(v___y_2212_);
lean_dec(v___y_2211_);
lean_dec(v_as_x27_2208_);
lean_dec(v_as_2207_);
return v_res_2222_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2225_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__1));
v___x_2226_ = lean_unsigned_to_nat(4u);
v___x_2227_ = lean_unsigned_to_nat(156u);
v___x_2228_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__0));
v___x_2229_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_2230_ = l_mkPanicMessageWithDecl(v___x_2229_, v___x_2228_, v___x_2227_, v___x_2226_, v___x_2225_);
return v___x_2230_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; 
v___x_2232_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__3));
v___x_2233_ = l_Lean_stringToMessageData(v___x_2232_);
return v___x_2233_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__6(void){
_start:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2235_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__5));
v___x_2236_ = lean_unsigned_to_nat(4u);
v___x_2237_ = lean_unsigned_to_nat(159u);
v___x_2238_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__0));
v___x_2239_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_2240_ = l_mkPanicMessageWithDecl(v___x_2239_, v___x_2238_, v___x_2237_, v___x_2236_, v___x_2235_);
return v___x_2240_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg(lean_object* v___x_2241_, lean_object* v___x_2242_, lean_object* v_as_x27_2243_, lean_object* v_b_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
if (!lean_is_scalar(v_as_x27_2243_))
{
lean_object* v_head_2257_; lean_object* v_tail_2258_; lean_object* v___y_2260_; lean_object* v___x_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; 
v_head_2257_ = lean_ctor_get(v_as_x27_2243_, 0);
v_tail_2258_ = lean_ctor_get(v_as_x27_2243_, 1);
v___x_2269_ = lean_box(0);
lean_inc(v_head_2257_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_2257_, v___y_2245_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
if (v___y_2271_ == 0)
{
uint8_t v___x_2272_; 
v___x_2272_ = lean_unbox(v___y_2270_);
lean_dec(v___y_2270_);
if (v___x_2272_ == 0)
{
lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2273_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_2273_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___x_2274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2274_, 0, _res.v0);
}
v___y_2260_ = v___x_2274_;
goto v___jp_2259_;
}
else
{
lean_object* v___x_2275_; 
lean_inc(v_head_2257_);
v___x_2275_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__2___redArg(v___x_2241_, v___x_2242_, v_head_2257_);
if (!lean_is_scalar(v___x_2275_))
{
lean_object* v_val_2281_; lean_object* v_fst_2282_; size_t v___x_2283_; size_t v___x_2284_; uint8_t v___x_2285_; 
v_val_2281_ = lean_ctor_get(v___x_2275_, 0);
lean_inc(v_val_2281_);
lean_dec_ref_known(v___x_2275_, 1);
v_fst_2282_ = lean_ctor_get(v_val_2281_, 0);
lean_inc(v_fst_2282_);
lean_dec(v_val_2281_);
v___x_2283_ = lean_ptr_addr(v_head_2257_);
v___x_2284_ = lean_ptr_addr(v_fst_2282_);
lean_dec(v_fst_2282_);
v___x_2285_ = lean_usize_dec_eq(v___x_2283_, v___x_2284_);
if (v___x_2285_ == 0)
{
lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2286_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__6);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_2286_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v___x_2287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2287_, 0, _res.v0);
}
v___y_2260_ = v___x_2287_;
goto v___jp_2259_;
}
else
{
v_as_x27_2243_ = v_tail_2258_;
v_b_2244_ = v___x_2269_;
goto _start;
}
}
else
{
lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v___x_2276_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___closed__4);
lean_inc(v_head_2257_);
v___x_2277_ = l_Lean_indentExpr(v_head_2257_);
v___x_2278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2278_, 0, v___x_2276_);
lean_ctor_set(v___x_2278_, 1, v___x_2277_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__1___redArg(v___x_2278_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
}
}
}
else
{
uint8_t v_tag_2290_; 
v_tag_2290_ = 1;
struct lean_results_1 _res = {v___y_2270_, v_tag_2290_};
return _res;
}
v___jp_2259_:
{
if (lean_ptr_tag(v___y_2260_) == 0)
{
lean_object* v_a_2261_; 
v_a_2261_ = lean_ctor_get(v___y_2260_, 0);
lean_inc(v_a_2261_);
lean_dec_ref_known(v___y_2260_, 1);
if (lean_obj_tag(v_a_2261_) == 0)
{
lean_object* v_a_2262_; uint8_t v_tag_2263_; 
v_a_2262_ = lean_ctor_get(v_a_2261_, 0);
lean_inc(v_a_2262_);
lean_dec_ref_known(v_a_2261_, 1);
v_tag_2263_ = 0;
struct lean_results_1 _res = {v_a_2262_, v_tag_2263_};
return _res;
}
else
{
lean_object* v_a_2264_; 
v_a_2264_ = lean_ctor_get(v_a_2261_, 0);
lean_inc(v_a_2264_);
lean_dec_ref_known(v_a_2261_, 1);
v_as_x27_2243_ = v_tail_2258_;
v_b_2244_ = v_a_2264_;
goto _start;
}
}
else
{
lean_object* v_a_2267_; uint8_t v_tag_2268_; 
v_a_2267_ = lean_ctor_get(v___y_2260_, 0);
lean_inc(v_a_2267_);
lean_dec_ref_known(v___y_2260_, 1);
v_tag_2268_ = 1;
struct lean_results_1 _res = {v_a_2267_, v_tag_2268_};
return _res;
}
}
}
else
{
uint8_t v_tag_2256_; 
v_tag_2256_ = 0;
struct lean_results_1 _res = {v_b_2244_, v_tag_2256_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg___boxed(lean_object* v___x_2291_, lean_object* v___x_2292_, lean_object* v_as_x27_2293_, lean_object* v_b_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
lean_object* v_res_2306_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg(v___x_2291_, v___x_2292_, v_as_x27_2293_, v_b_2294_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v_res_2306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2306_, 0, _res.v0);
}
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
lean_dec(v___y_2296_);
lean_dec(v___y_2295_);
lean_dec(v_as_x27_2293_);
lean_dec_ref(v___x_2292_);
lean_dec_ref(v___x_2291_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__1(lean_object* v_a_2307_, lean_object* v_a_2308_){
_start:
{
if (!lean_is_scalar(v_a_2307_))
{
lean_object* v_head_2310_; lean_object* v_tail_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2320_; 
v_head_2310_ = lean_ctor_get(v_a_2307_, 0);
v_tail_2311_ = lean_ctor_get(v_a_2307_, 1);
v_isSharedCheck_2320_ = !lean_is_exclusive(v_a_2307_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2313_ = v_a_2307_;
v_isShared_2314_ = v_isSharedCheck_2320_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_tail_2311_);
lean_inc(v_head_2310_);
lean_dec(v_a_2307_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2320_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v_fst_2315_; lean_object* v___x_2317_; 
v_fst_2315_ = lean_ctor_get(v_head_2310_, 0);
lean_inc(v_fst_2315_);
lean_dec(v_head_2310_);
if (v_isShared_2314_ == 0)
{
lean_ctor_set(v___x_2313_, 1, v_a_2308_);
lean_ctor_set(v___x_2313_, 0, v_fst_2315_);
v___x_2317_ = v___x_2313_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v_fst_2315_);
lean_ctor_set(v_reuseFailAlloc_2319_, 1, v_a_2308_);
v___x_2317_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
v_a_2307_ = v_tail_2311_;
v_a_2308_ = v___x_2317_;
goto _start;
}
}
}
else
{
lean_object* v___x_2309_; 
v___x_2309_ = l_List_reverse___redArg(v_a_2308_);
return v___x_2309_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg(lean_object* v_f_2321_, lean_object* v_keys_2322_, lean_object* v_vals_2323_, lean_object* v_i_2324_, lean_object* v_acc_2325_){
_start:
{
lean_object* v___x_2326_; uint8_t v___x_2327_; 
v___x_2326_ = lean_array_get_size(v_keys_2322_);
v___x_2327_ = lean_nat_dec_lt(v_i_2324_, v___x_2326_);
if (v___x_2327_ == 0)
{
lean_dec(v_i_2324_);
lean_dec(v_f_2321_);
return v_acc_2325_;
}
else
{
lean_object* v_k_2328_; lean_object* v_v_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v_k_2328_ = lean_array_fget_borrowed(v_keys_2322_, v_i_2324_);
v_v_2329_ = lean_array_fget_borrowed(v_vals_2323_, v_i_2324_);
lean_inc(v_f_2321_);
lean_inc(v_v_2329_);
lean_inc(v_k_2328_);
v___x_2330_ = lean_apply_3(v_f_2321_, v_acc_2325_, v_k_2328_, v_v_2329_);
v___x_2331_ = lean_unsigned_to_nat(1u);
v___x_2332_ = lean_nat_add(v_i_2324_, v___x_2331_);
lean_dec(v_i_2324_);
v_i_2324_ = v___x_2332_;
v_acc_2325_ = v___x_2330_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_f_2334_, lean_object* v_keys_2335_, lean_object* v_vals_2336_, lean_object* v_i_2337_, lean_object* v_acc_2338_){
_start:
{
lean_object* v_res_2339_; 
v_res_2339_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg(v_f_2334_, v_keys_2335_, v_vals_2336_, v_i_2337_, v_acc_2338_);
lean_dec_ref(v_vals_2336_);
lean_dec_ref(v_keys_2335_);
return v_res_2339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(lean_object* v_f_2340_, lean_object* v_as_2341_, size_t v_i_2342_, size_t v_stop_2343_, lean_object* v_b_2344_){
_start:
{
lean_object* v___y_2346_; uint8_t v___x_2350_; 
v___x_2350_ = lean_usize_dec_eq(v_i_2342_, v_stop_2343_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_array_uget_borrowed(v_as_2341_, v_i_2342_);
switch(lean_obj_tag(v___x_2351_))
{
case 0:
{
lean_object* v_key_2352_; lean_object* v_val_2353_; lean_object* v___x_2354_; 
v_key_2352_ = lean_ctor_get(v___x_2351_, 0);
v_val_2353_ = lean_ctor_get(v___x_2351_, 1);
lean_inc(v_f_2340_);
lean_inc(v_val_2353_);
lean_inc(v_key_2352_);
v___x_2354_ = lean_apply_3(v_f_2340_, v_b_2344_, v_key_2352_, v_val_2353_);
v___y_2346_ = v___x_2354_;
goto v___jp_2345_;
}
case 1:
{
lean_object* v_node_2355_; lean_object* v___x_2356_; 
v_node_2355_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_f_2340_);
v___x_2356_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2340_, v_node_2355_, v_b_2344_);
v___y_2346_ = v___x_2356_;
goto v___jp_2345_;
}
case 2:
{
v___y_2346_ = v_b_2344_;
goto v___jp_2345_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_2340_);
return v_b_2344_;
}
v___jp_2345_:
{
size_t v___x_2347_; size_t v___x_2348_; 
v___x_2347_ = ((size_t)1ULL);
v___x_2348_ = lean_usize_add(v_i_2342_, v___x_2347_);
v_i_2342_ = v___x_2348_;
v_b_2344_ = v___y_2346_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_f_2357_, lean_object* v_x_2358_, lean_object* v_x_2359_){
_start:
{
if (lean_ptr_tag(v_x_2358_) == 0)
{
lean_object* v_es_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; uint8_t v___x_2363_; 
v_es_2360_ = lean_ctor_get(v_x_2358_, 0);
v___x_2361_ = lean_unsigned_to_nat(0u);
v___x_2362_ = lean_array_get_size(v_es_2360_);
v___x_2363_ = lean_nat_dec_lt(v___x_2361_, v___x_2362_);
if (v___x_2363_ == 0)
{
lean_dec(v_f_2357_);
return v_x_2359_;
}
else
{
size_t v___x_2364_; size_t v___x_2365_; lean_object* v___x_2366_; 
v___x_2364_ = ((size_t)0ULL);
v___x_2365_ = lean_usize_of_nat(v___x_2362_);
v___x_2366_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(v_f_2357_, v_es_2360_, v___x_2364_, v___x_2365_, v_x_2359_);
return v___x_2366_;
}
}
else
{
lean_object* v_ks_2367_; lean_object* v_vs_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
v_ks_2367_ = lean_ctor_get(v_x_2358_, 0);
v_vs_2368_ = lean_ctor_get(v_x_2358_, 1);
v___x_2369_ = lean_unsigned_to_nat(0u);
v___x_2370_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg(v_f_2357_, v_ks_2367_, v_vs_2368_, v___x_2369_, v_x_2359_);
return v___x_2370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_f_2371_, lean_object* v_x_2372_, lean_object* v_x_2373_){
_start:
{
lean_object* v_res_2374_; 
v_res_2374_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2371_, v_x_2372_, v_x_2373_);
lean_dec_ref(v_x_2372_);
return v_res_2374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___boxed(lean_object* v_f_2375_, lean_object* v_as_2376_, lean_object* v_i_2377_, lean_object* v_stop_2378_, lean_object* v_b_2379_){
_start:
{
size_t v_i_boxed_2380_; size_t v_stop_boxed_2381_; lean_object* v_res_2382_; 
v_i_boxed_2380_ = lean_unbox_usize(v_i_2377_);
lean_dec(v_i_2377_);
v_stop_boxed_2381_ = lean_unbox_usize(v_stop_2378_);
lean_dec(v_stop_2378_);
v_res_2382_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(v_f_2375_, v_as_2376_, v_i_boxed_2380_, v_stop_boxed_2381_, v_b_2379_);
lean_dec_ref(v_as_2376_);
return v_res_2382_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_f_2383_, lean_object* v_x1_2384_, lean_object* v_x2_2385_, lean_object* v_x3_2386_){
_start:
{
lean_object* v___x_2387_; 
v___x_2387_ = lean_apply_3(v_f_2383_, v_x1_2384_, v_x2_2385_, v_x3_2386_);
return v___x_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg(lean_object* v___x_2388_, lean_object* v_map_2389_, lean_object* v_f_2390_, lean_object* v_init_2391_){
_start:
{
lean_object* v___f_2392_; lean_object* v___x_2393_; 
v___f_2392_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2392_, 0, v_f_2390_);
v___x_2393_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v___f_2392_, v_map_2389_, v_init_2391_);
return v___x_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___x_2394_, lean_object* v_map_2395_, lean_object* v_f_2396_, lean_object* v_init_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg(v___x_2394_, v_map_2395_, v_f_2396_, v_init_2397_);
lean_dec_ref(v_map_2395_);
lean_dec_ref(v___x_2394_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___lam__0(lean_object* v_ps_2399_, lean_object* v_k_2400_, lean_object* v_v_2401_){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2402_, 0, v_k_2400_);
lean_ctor_set(v___x_2402_, 1, v_v_2401_);
v___x_2403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2402_);
lean_ctor_set(v___x_2403_, 1, v_ps_2399_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg(lean_object* v___x_2405_, lean_object* v_m_2406_){
_start:
{
lean_object* v___f_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___f_2407_ = ((lean_object*)(l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___closed__0));
v___x_2408_ = lean_box(0);
v___x_2409_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg(v___x_2405_, v_m_2406_, v___f_2407_, v___x_2408_);
return v___x_2409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg___boxed(lean_object* v___x_2410_, lean_object* v_m_2411_){
_start:
{
lean_object* v_res_2412_; 
v_res_2412_ = l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg(v___x_2410_, v_m_2411_);
lean_dec_ref(v_m_2411_);
lean_dec_ref(v___x_2410_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0(lean_object* v___x_2413_, lean_object* v_s_2414_){
_start:
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2415_ = l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg(v___x_2413_, v_s_2414_);
v___x_2416_ = lean_box(0);
v___x_2417_ = l_List_mapTR_loop___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__1(v___x_2415_, v___x_2416_);
return v___x_2417_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0___boxed(lean_object* v___x_2418_, lean_object* v_s_2419_){
_start:
{
lean_object* v_res_2420_; 
v_res_2420_ = l_Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0(v___x_2418_, v_s_2419_);
lean_dec_ref(v_s_2419_);
lean_dec_ref(v___x_2418_);
return v_res_2420_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable(lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v___x_2432_; lean_object* v_toGoalState_2433_; lean_object* v_enodeMap_2434_; lean_object* v_congrTable_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; 
v___x_2432_ = lean_st_ref_get(v_a_2421_);
v_toGoalState_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc_ref(v_toGoalState_2433_);
lean_dec(v___x_2432_);
v_enodeMap_2434_ = lean_ctor_get(v_toGoalState_2433_, 1);
lean_inc_ref(v_enodeMap_2434_);
v_congrTable_2435_ = lean_ctor_get(v_toGoalState_2433_, 4);
lean_inc_ref(v_congrTable_2435_);
lean_dec_ref(v_toGoalState_2433_);
v___x_2436_ = l_Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0(v_enodeMap_2434_, v_congrTable_2435_);
v___x_2437_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg(v_enodeMap_2434_, v_congrTable_2435_, v___x_2436_, v___x_2437_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
lean_dec(v___x_2436_);
lean_dec_ref(v_congrTable_2435_);
lean_dec_ref(v_enodeMap_2434_);
if (v___y_2439_ == 0)
{
uint8_t v_tag_2440_; 
lean_dec(v___y_2438_);
v_tag_2440_ = 0;
struct lean_results_1 _res = {v___x_2437_, v_tag_2440_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2438_, v___y_2439_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable___boxed(lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_){
_start:
{
lean_object* v_res_2452_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable(v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_, v_a_2450_);
v_res_2452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2452_, 0, _res.v0);
}
lean_dec(v_a_2450_);
lean_dec_ref(v_a_2449_);
lean_dec(v_a_2448_);
lean_dec_ref(v_a_2447_);
lean_dec(v_a_2446_);
lean_dec_ref(v_a_2445_);
lean_dec(v_a_2444_);
lean_dec_ref(v_a_2443_);
lean_dec(v_a_2442_);
lean_dec(v_a_2441_);
return v_res_2452_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1(lean_object* v___x_2453_, lean_object* v___x_2454_, lean_object* v_as_2455_, lean_object* v_as_x27_2456_, lean_object* v_b_2457_, lean_object* v_a_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___redArg(v___x_2453_, v___x_2454_, v_as_x27_2456_, v_b_2457_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1___boxed(lean_object** _args){
lean_object* v___x_2472_ = _args[0];
lean_object* v___x_2473_ = _args[1];
lean_object* v_as_2474_ = _args[2];
lean_object* v_as_x27_2475_ = _args[3];
lean_object* v_b_2476_ = _args[4];
lean_object* v_a_2477_ = _args[5];
lean_object* v___y_2478_ = _args[6];
lean_object* v___y_2479_ = _args[7];
lean_object* v___y_2480_ = _args[8];
lean_object* v___y_2481_ = _args[9];
lean_object* v___y_2482_ = _args[10];
lean_object* v___y_2483_ = _args[11];
lean_object* v___y_2484_ = _args[12];
lean_object* v___y_2485_ = _args[13];
lean_object* v___y_2486_ = _args[14];
lean_object* v___y_2487_ = _args[15];
lean_object* v___y_2488_ = _args[16];
_start:
{
lean_object* v_res_2489_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__1(v___x_2472_, v___x_2473_, v_as_2474_, v_as_x27_2475_, v_b_2476_, v_a_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_);
v_res_2489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2489_, 0, _res.v0);
}
lean_dec(v___y_2487_);
lean_dec_ref(v___y_2486_);
lean_dec(v___y_2485_);
lean_dec_ref(v___y_2484_);
lean_dec(v___y_2483_);
lean_dec_ref(v___y_2482_);
lean_dec(v___y_2481_);
lean_dec_ref(v___y_2480_);
lean_dec(v___y_2479_);
lean_dec(v___y_2478_);
lean_dec(v_as_x27_2475_);
lean_dec(v_as_2474_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2472_);
return v_res_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0(lean_object* v___x_2490_, lean_object* v_00_u03b2_2491_, lean_object* v_m_2492_){
_start:
{
lean_object* v___x_2493_; 
v___x_2493_ = l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___redArg(v___x_2490_, v_m_2492_);
return v___x_2493_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0___boxed(lean_object* v___x_2494_, lean_object* v_00_u03b2_2495_, lean_object* v_m_2496_){
_start:
{
lean_object* v_res_2497_; 
v_res_2497_ = l_Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0(v___x_2494_, v_00_u03b2_2495_, v_m_2496_);
lean_dec_ref(v_m_2496_);
lean_dec_ref(v___x_2494_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1(lean_object* v___x_2498_, lean_object* v_00_u03c3_2499_, lean_object* v_00_u03b2_2500_, lean_object* v_map_2501_, lean_object* v_f_2502_, lean_object* v_init_2503_){
_start:
{
lean_object* v___x_2504_; 
v___x_2504_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___redArg(v___x_2498_, v_map_2501_, v_f_2502_, v_init_2503_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1___boxed(lean_object* v___x_2505_, lean_object* v_00_u03c3_2506_, lean_object* v_00_u03b2_2507_, lean_object* v_map_2508_, lean_object* v_f_2509_, lean_object* v_init_2510_){
_start:
{
lean_object* v_res_2511_; 
v_res_2511_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1(v___x_2505_, v_00_u03c3_2506_, v_00_u03b2_2507_, v_map_2508_, v_f_2509_, v_init_2510_);
lean_dec_ref(v_map_2508_);
lean_dec_ref(v___x_2505_);
return v_res_2511_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_map_2512_, lean_object* v_f_2513_, lean_object* v_init_2514_){
_start:
{
lean_object* v___x_2515_; 
v___x_2515_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2513_, v_map_2512_, v_init_2514_);
return v___x_2515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_map_2516_, lean_object* v_f_2517_, lean_object* v_init_2518_){
_start:
{
lean_object* v_res_2519_; 
v_res_2519_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___redArg(v_map_2516_, v_f_2517_, v_init_2518_);
lean_dec_ref(v_map_2516_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3(lean_object* v___x_2520_, lean_object* v_00_u03c3_2521_, lean_object* v_00_u03b2_2522_, lean_object* v_map_2523_, lean_object* v_f_2524_, lean_object* v_init_2525_){
_start:
{
lean_object* v___x_2526_; 
v___x_2526_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2524_, v_map_2523_, v_init_2525_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v___x_2527_, lean_object* v_00_u03c3_2528_, lean_object* v_00_u03b2_2529_, lean_object* v_map_2530_, lean_object* v_f_2531_, lean_object* v_init_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3(v___x_2527_, v_00_u03c3_2528_, v_00_u03b2_2529_, v_map_2530_, v_f_2531_, v_init_2532_);
lean_dec_ref(v_map_2530_);
lean_dec_ref(v___x_2527_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03c3_2534_, lean_object* v_00_u03b1_2535_, lean_object* v_00_u03b2_2536_, lean_object* v_f_2537_, lean_object* v_x_2538_, lean_object* v_x_2539_){
_start:
{
lean_object* v___x_2540_; 
v___x_2540_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_f_2537_, v_x_2538_, v_x_2539_);
return v___x_2540_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03c3_2541_, lean_object* v_00_u03b1_2542_, lean_object* v_00_u03b2_2543_, lean_object* v_f_2544_, lean_object* v_x_2545_, lean_object* v_x_2546_){
_start:
{
lean_object* v_res_2547_; 
v_res_2547_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03c3_2541_, v_00_u03b1_2542_, v_00_u03b2_2543_, v_f_2544_, v_x_2545_, v_x_2546_);
lean_dec_ref(v_x_2545_);
return v_res_2547_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6(lean_object* v_00_u03b1_2548_, lean_object* v_00_u03b2_2549_, lean_object* v_00_u03c3_2550_, lean_object* v_f_2551_, lean_object* v_as_2552_, size_t v_i_2553_, size_t v_stop_2554_, lean_object* v_b_2555_){
_start:
{
lean_object* v___x_2556_; 
v___x_2556_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(v_f_2551_, v_as_2552_, v_i_2553_, v_stop_2554_, v_b_2555_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___boxed(lean_object* v_00_u03b1_2557_, lean_object* v_00_u03b2_2558_, lean_object* v_00_u03c3_2559_, lean_object* v_f_2560_, lean_object* v_as_2561_, lean_object* v_i_2562_, lean_object* v_stop_2563_, lean_object* v_b_2564_){
_start:
{
size_t v_i_boxed_2565_; size_t v_stop_boxed_2566_; lean_object* v_res_2567_; 
v_i_boxed_2565_ = lean_unbox_usize(v_i_2562_);
lean_dec(v_i_2562_);
v_stop_boxed_2566_ = lean_unbox_usize(v_stop_2563_);
lean_dec(v_stop_2563_);
v_res_2567_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6(v_00_u03b1_2557_, v_00_u03b2_2558_, v_00_u03c3_2559_, v_f_2560_, v_as_2561_, v_i_boxed_2565_, v_stop_boxed_2566_, v_b_2564_);
lean_dec_ref(v_as_2561_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7(lean_object* v_00_u03c3_2568_, lean_object* v_00_u03b1_2569_, lean_object* v_00_u03b2_2570_, lean_object* v_f_2571_, lean_object* v_keys_2572_, lean_object* v_vals_2573_, lean_object* v_heq_2574_, lean_object* v_i_2575_, lean_object* v_acc_2576_){
_start:
{
lean_object* v___x_2577_; 
v___x_2577_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___redArg(v_f_2571_, v_keys_2572_, v_vals_2573_, v_i_2575_, v_acc_2576_);
return v___x_2577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03c3_2578_, lean_object* v_00_u03b1_2579_, lean_object* v_00_u03b2_2580_, lean_object* v_f_2581_, lean_object* v_keys_2582_, lean_object* v_vals_2583_, lean_object* v_heq_2584_, lean_object* v_i_2585_, lean_object* v_acc_2586_){
_start:
{
lean_object* v_res_2587_; 
v_res_2587_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_PersistentHashSet_toList___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable_spec__0_spec__0_spec__1_spec__3_spec__5_spec__7(v_00_u03c3_2578_, v_00_u03b1_2579_, v_00_u03b2_2580_, v_f_2581_, v_keys_2582_, v_vals_2583_, v_heq_2584_, v_i_2585_, v_acc_2586_);
lean_dec_ref(v_vals_2583_);
lean_dec_ref(v_keys_2582_);
return v_res_2587_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Grind_checkInvariants_spec__0(lean_object* v_opts_2588_, lean_object* v_opt_2589_){
_start:
{
lean_object* v_name_2590_; lean_object* v_defValue_2591_; lean_object* v_map_2592_; lean_object* v___x_2593_; 
v_name_2590_ = lean_ctor_get(v_opt_2589_, 0);
v_defValue_2591_ = lean_ctor_get(v_opt_2589_, 1);
v_map_2592_ = lean_ctor_get(v_opts_2588_, 0);
v___x_2593_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2592_, v_name_2590_);
if (!lean_is_scalar(v___x_2593_))
{
lean_object* v_val_2595_; 
v_val_2595_ = lean_ctor_get(v___x_2593_, 0);
lean_inc(v_val_2595_);
lean_dec_ref_known(v___x_2593_, 1);
if (lean_obj_tag(v_val_2595_) == 1)
{
uint8_t v_v_2596_; 
v_v_2596_ = lean_ctor_get_uint8(v_val_2595_, 0);
lean_dec_ref_known(v_val_2595_, 0);
return v_v_2596_;
}
else
{
uint8_t v___x_2597_; 
lean_dec(v_val_2595_);
v___x_2597_ = lean_unbox(v_defValue_2591_);
return v___x_2597_;
}
}
else
{
uint8_t v___x_2594_; 
v___x_2594_ = lean_unbox(v_defValue_2591_);
return v___x_2594_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Grind_checkInvariants_spec__0___boxed(lean_object* v_opts_2598_, lean_object* v_opt_2599_){
_start:
{
uint8_t v_res_2600_; lean_object* v_r_2601_; 
v_res_2600_ = l_Lean_Option_get___at___00Lean_Meta_Grind_checkInvariants_spec__0(v_opts_2598_, v_opt_2599_);
lean_dec_ref(v_opt_2599_);
lean_dec_ref(v_opts_2598_);
v_r_2601_ = lean_box(v_res_2600_);
return v_r_2601_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2(void){
_start:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2604_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__1));
v___x_2605_ = lean_unsigned_to_nat(8u);
v___x_2606_ = lean_unsigned_to_nat(171u);
v___x_2607_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__0));
v___x_2608_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc_spec__3___redArg___lam__0___closed__0));
v___x_2609_ = l_mkPanicMessageWithDecl(v___x_2608_, v___x_2607_, v___x_2606_, v___x_2605_, v___x_2604_);
return v___x_2609_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5(lean_object* v_as_2610_, size_t v_sz_2611_, size_t v_i_2612_, lean_object* v_b_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_){
_start:
{
uint8_t v___x_2625_; 
v___x_2625_ = lean_usize_dec_lt(v_i_2612_, v_sz_2611_);
if (v___x_2625_ == 0)
{
uint8_t v_tag_2626_; 
v_tag_2626_ = 0;
struct lean_results_1 _res = {v_b_2613_, v_tag_2626_};
return _res;
}
else
{
lean_object* v_snd_2627_; lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2686_; 
v_snd_2627_ = lean_ctor_get(v_b_2613_, 1);
v_isSharedCheck_2686_ = !lean_is_exclusive(v_b_2613_);
if (v_isSharedCheck_2686_ == 0)
{
lean_object* v_unused_2687_; 
v_unused_2687_ = lean_ctor_get(v_b_2613_, 0);
lean_dec(v_unused_2687_);
v___x_2629_ = v_b_2613_;
v_isShared_2630_ = v_isSharedCheck_2686_;
goto v_resetjp_2628_;
}
else
{
lean_inc(v_snd_2627_);
lean_dec(v_b_2613_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2686_;
goto v_resetjp_2628_;
}
v_resetjp_2628_:
{
lean_object* v___x_2631_; lean_object* v_a_2633_; lean_object* v___x_2641_; lean_object* v_a_2642_; lean_object* v___x_2643_; lean_object* v___y_2644_; uint8_t v___y_2645_; 
v___x_2631_ = lean_box(0);
v___x_2641_ = lean_box(0);
v_a_2642_ = lean_array_uget_borrowed(v_as_2610_, v_i_2612_);
v___x_2643_ = lean_st_ref_get(v___y_2614_);
lean_inc(v_a_2642_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2643_, v_a_2642_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v___y_2644_ = _res.v0;
v___y_2645_ = _res.v1;
}
lean_dec(v___x_2643_);
if (v___y_2645_ == 0)
{
lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v_self_2661_; uint8_t v_interpreted_2662_; lean_object* v___y_2663_; uint8_t v___y_2664_; 
v_self_2661_ = lean_ctor_get(v___y_2644_, 0);
v_interpreted_2662_ = lean_ctor_get_uint8(v___y_2644_, sizeof(void*)*12 + 1);
lean_inc_ref(v_self_2661_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(v_self_2661_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v___y_2663_ = _res.v0;
v___y_2664_ = _res.v1;
}
if (v___y_2664_ == 0)
{
lean_dec(v___y_2663_);
if (v_interpreted_2662_ == 0)
{
lean_dec(v_snd_2627_);
v___y_2647_ = v___y_2614_;
v___y_2648_ = v___y_2615_;
v___y_2649_ = v___y_2616_;
v___y_2650_ = v___y_2617_;
v___y_2651_ = v___y_2618_;
v___y_2652_ = v___y_2619_;
v___y_2653_ = v___y_2620_;
v___y_2654_ = v___y_2621_;
v___y_2655_ = v___y_2622_;
v___y_2656_ = v___y_2623_;
goto v___jp_2646_;
}
else
{
lean_object* v___y_2665_; uint8_t v___y_2666_; 
lean_inc_ref(v_self_2661_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_self_2661_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v___y_2665_ = _res.v0;
v___y_2666_ = _res.v1;
}
if (v___y_2666_ == 0)
{
if (!lean_is_scalar(v___y_2665_))
{
lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2681_; 
lean_dec(v___y_2644_);
v_isSharedCheck_2681_ = !lean_is_exclusive(v___y_2665_);
if (v_isSharedCheck_2681_ == 0)
{
lean_object* v_unused_2682_; 
v_unused_2682_ = lean_ctor_get(v___y_2665_, 0);
lean_dec(v_unused_2682_);
v___x_2668_ = v___y_2665_;
v_isShared_2669_ = v_isSharedCheck_2681_;
goto v_resetjp_2667_;
}
else
{
lean_dec(v___y_2665_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2681_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v___x_2670_; lean_object* v___y_2671_; uint8_t v___y_2672_; 
v___x_2670_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_2670_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v___y_2671_ = _res.v0;
v___y_2672_ = _res.v1;
}
if (v___y_2672_ == 0)
{
if (lean_obj_tag(v___y_2671_) == 0)
{
lean_object* v_a_2673_; lean_object* v___x_2675_; 
lean_del_object(v___x_2629_);
v_a_2673_ = lean_ctor_get(v___y_2671_, 0);
lean_inc(v_a_2673_);
lean_dec_ref_known(v___y_2671_, 1);
if (v_isShared_2669_ == 0)
{
lean_ctor_set(v___x_2668_, 0, v_a_2673_);
v___x_2675_ = v___x_2668_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v_a_2673_);
v___x_2675_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
lean_object* v___x_2676_; uint8_t v_tag_2677_; 
v___x_2676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2675_);
lean_ctor_set(v___x_2676_, 1, v_snd_2627_);
v_tag_2677_ = 0;
struct lean_results_1 _res = {v___x_2676_, v_tag_2677_};
return _res;
}
}
else
{
lean_object* v_a_2679_; 
lean_del_object(v___x_2668_);
lean_dec(v_snd_2627_);
v_a_2679_ = lean_ctor_get(v___y_2671_, 0);
lean_inc(v_a_2679_);
lean_dec_ref_known(v___y_2671_, 1);
v_a_2633_ = v_a_2679_;
goto v___jp_2632_;
}
}
else
{
uint8_t v_tag_2680_; 
lean_del_object(v___x_2668_);
lean_del_object(v___x_2629_);
lean_dec(v_snd_2627_);
v_tag_2680_ = 1;
struct lean_results_1 _res = {v___y_2671_, v_tag_2680_};
return _res;
}
}
}
else
{
lean_dec(v_snd_2627_);
v___y_2647_ = v___y_2614_;
v___y_2648_ = v___y_2615_;
v___y_2649_ = v___y_2616_;
v___y_2650_ = v___y_2617_;
v___y_2651_ = v___y_2618_;
v___y_2652_ = v___y_2619_;
v___y_2653_ = v___y_2620_;
v___y_2654_ = v___y_2621_;
v___y_2655_ = v___y_2622_;
v___y_2656_ = v___y_2623_;
goto v___jp_2646_;
}
}
else
{
uint8_t v_tag_2683_; 
lean_dec(v___y_2644_);
lean_del_object(v___x_2629_);
lean_dec(v_snd_2627_);
v_tag_2683_ = 1;
struct lean_results_1 _res = {v___y_2665_, v_tag_2683_};
return _res;
}
}
}
else
{
uint8_t v_tag_2684_; 
lean_dec(v___y_2644_);
lean_del_object(v___x_2629_);
lean_dec(v_snd_2627_);
v_tag_2684_ = 1;
struct lean_results_1 _res = {v___y_2663_, v_tag_2684_};
return _res;
}
v___jp_2646_:
{
uint8_t v___x_2657_; 
v___x_2657_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_2644_);
if (v___x_2657_ == 0)
{
lean_dec(v___y_2644_);
v_a_2633_ = v___x_2641_;
goto v___jp_2632_;
}
else
{
lean_object* v___y_2658_; uint8_t v___y_2659_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(v___y_2644_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_, v___y_2656_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
lean_dec(v___y_2658_);
v_a_2633_ = v___x_2641_;
goto v___jp_2632_;
}
else
{
uint8_t v_tag_2660_; 
lean_del_object(v___x_2629_);
v_tag_2660_ = 1;
struct lean_results_1 _res = {v___y_2658_, v_tag_2660_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2685_; 
lean_del_object(v___x_2629_);
lean_dec(v_snd_2627_);
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___y_2644_, v_tag_2685_};
return _res;
}
v___jp_2632_:
{
lean_object* v___x_2635_; 
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 1, v_a_2633_);
lean_ctor_set(v___x_2629_, 0, v___x_2631_);
v___x_2635_ = v___x_2629_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2640_, 1, v_a_2633_);
v___x_2635_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
size_t v___x_2636_; size_t v___x_2637_; 
v___x_2636_ = ((size_t)1ULL);
v___x_2637_ = lean_usize_add(v_i_2612_, v___x_2636_);
v_i_2612_ = v___x_2637_;
v_b_2613_ = v___x_2635_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___boxed(lean_object* v_as_2688_, lean_object* v_sz_2689_, lean_object* v_i_2690_, lean_object* v_b_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_){
_start:
{
size_t v_sz_boxed_2703_; size_t v_i_boxed_2704_; lean_object* v_res_2705_; 
v_sz_boxed_2703_ = lean_unbox_usize(v_sz_2689_);
lean_dec(v_sz_2689_);
v_i_boxed_2704_ = lean_unbox_usize(v_i_2690_);
lean_dec(v_i_2690_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5(v_as_2688_, v_sz_boxed_2703_, v_i_boxed_2704_, v_b_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_);
v_res_2705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2705_, 0, _res.v0);
}
lean_dec(v___y_2701_);
lean_dec_ref(v___y_2700_);
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
lean_dec(v___y_2697_);
lean_dec_ref(v___y_2696_);
lean_dec(v___y_2695_);
lean_dec_ref(v___y_2694_);
lean_dec(v___y_2693_);
lean_dec(v___y_2692_);
lean_dec_ref(v_as_2688_);
return v_res_2705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2(lean_object* v_as_2706_, size_t v_sz_2707_, size_t v_i_2708_, lean_object* v_b_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_){
_start:
{
uint8_t v___x_2721_; 
v___x_2721_ = lean_usize_dec_lt(v_i_2708_, v_sz_2707_);
if (v___x_2721_ == 0)
{
uint8_t v_tag_2722_; 
v_tag_2722_ = 0;
struct lean_results_1 _res = {v_b_2709_, v_tag_2722_};
return _res;
}
else
{
lean_object* v_snd_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2782_; 
v_snd_2723_ = lean_ctor_get(v_b_2709_, 1);
v_isSharedCheck_2782_ = !lean_is_exclusive(v_b_2709_);
if (v_isSharedCheck_2782_ == 0)
{
lean_object* v_unused_2783_; 
v_unused_2783_ = lean_ctor_get(v_b_2709_, 0);
lean_dec(v_unused_2783_);
v___x_2725_ = v_b_2709_;
v_isShared_2726_ = v_isSharedCheck_2782_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_snd_2723_);
lean_dec(v_b_2709_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2782_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v_a_2730_; lean_object* v_a_2738_; lean_object* v___x_2739_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v___x_2727_ = lean_box(0);
v___x_2728_ = lean_box(0);
v_a_2738_ = lean_array_uget_borrowed(v_as_2706_, v_i_2708_);
v___x_2739_ = lean_st_ref_get(v___y_2710_);
lean_inc(v_a_2738_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2739_, v_a_2738_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
lean_dec(v___x_2739_);
if (v___y_2741_ == 0)
{
lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v_self_2757_; uint8_t v_interpreted_2758_; lean_object* v___y_2759_; uint8_t v___y_2760_; 
v_self_2757_ = lean_ctor_get(v___y_2740_, 0);
v_interpreted_2758_ = lean_ctor_get_uint8(v___y_2740_, sizeof(void*)*12 + 1);
lean_inc_ref(v_self_2757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(v_self_2757_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
v___y_2759_ = _res.v0;
v___y_2760_ = _res.v1;
}
if (v___y_2760_ == 0)
{
lean_dec(v___y_2759_);
if (v_interpreted_2758_ == 0)
{
lean_dec(v_snd_2723_);
v___y_2743_ = v___y_2710_;
v___y_2744_ = v___y_2711_;
v___y_2745_ = v___y_2712_;
v___y_2746_ = v___y_2713_;
v___y_2747_ = v___y_2714_;
v___y_2748_ = v___y_2715_;
v___y_2749_ = v___y_2716_;
v___y_2750_ = v___y_2717_;
v___y_2751_ = v___y_2718_;
v___y_2752_ = v___y_2719_;
goto v___jp_2742_;
}
else
{
lean_object* v___y_2761_; uint8_t v___y_2762_; 
lean_inc_ref(v_self_2757_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_self_2757_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
v___y_2761_ = _res.v0;
v___y_2762_ = _res.v1;
}
if (v___y_2762_ == 0)
{
if (!lean_is_scalar(v___y_2761_))
{
lean_object* v___x_2764_; uint8_t v_isShared_2765_; uint8_t v_isSharedCheck_2777_; 
lean_dec(v___y_2740_);
v_isSharedCheck_2777_ = !lean_is_exclusive(v___y_2761_);
if (v_isSharedCheck_2777_ == 0)
{
lean_object* v_unused_2778_; 
v_unused_2778_ = lean_ctor_get(v___y_2761_, 0);
lean_dec(v_unused_2778_);
v___x_2764_ = v___y_2761_;
v_isShared_2765_ = v_isSharedCheck_2777_;
goto v_resetjp_2763_;
}
else
{
lean_dec(v___y_2761_);
v___x_2764_ = lean_box(0);
v_isShared_2765_ = v_isSharedCheck_2777_;
goto v_resetjp_2763_;
}
v_resetjp_2763_:
{
lean_object* v___x_2766_; lean_object* v___y_2767_; uint8_t v___y_2768_; 
v___x_2766_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_2766_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
v___y_2767_ = _res.v0;
v___y_2768_ = _res.v1;
}
if (v___y_2768_ == 0)
{
if (lean_obj_tag(v___y_2767_) == 0)
{
lean_object* v_a_2769_; lean_object* v___x_2771_; 
lean_del_object(v___x_2725_);
v_a_2769_ = lean_ctor_get(v___y_2767_, 0);
lean_inc(v_a_2769_);
lean_dec_ref_known(v___y_2767_, 1);
if (v_isShared_2765_ == 0)
{
lean_ctor_set(v___x_2764_, 0, v_a_2769_);
v___x_2771_ = v___x_2764_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v_a_2769_);
v___x_2771_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
lean_object* v___x_2772_; uint8_t v_tag_2773_; 
v___x_2772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2771_);
lean_ctor_set(v___x_2772_, 1, v_snd_2723_);
v_tag_2773_ = 0;
struct lean_results_1 _res = {v___x_2772_, v_tag_2773_};
return _res;
}
}
else
{
lean_object* v_a_2775_; 
lean_del_object(v___x_2764_);
lean_dec(v_snd_2723_);
v_a_2775_ = lean_ctor_get(v___y_2767_, 0);
lean_inc(v_a_2775_);
lean_dec_ref_known(v___y_2767_, 1);
v_a_2730_ = v_a_2775_;
goto v___jp_2729_;
}
}
else
{
uint8_t v_tag_2776_; 
lean_del_object(v___x_2764_);
lean_del_object(v___x_2725_);
lean_dec(v_snd_2723_);
v_tag_2776_ = 1;
struct lean_results_1 _res = {v___y_2767_, v_tag_2776_};
return _res;
}
}
}
else
{
lean_dec(v_snd_2723_);
v___y_2743_ = v___y_2710_;
v___y_2744_ = v___y_2711_;
v___y_2745_ = v___y_2712_;
v___y_2746_ = v___y_2713_;
v___y_2747_ = v___y_2714_;
v___y_2748_ = v___y_2715_;
v___y_2749_ = v___y_2716_;
v___y_2750_ = v___y_2717_;
v___y_2751_ = v___y_2718_;
v___y_2752_ = v___y_2719_;
goto v___jp_2742_;
}
}
else
{
uint8_t v_tag_2779_; 
lean_dec(v___y_2740_);
lean_del_object(v___x_2725_);
lean_dec(v_snd_2723_);
v_tag_2779_ = 1;
struct lean_results_1 _res = {v___y_2761_, v_tag_2779_};
return _res;
}
}
}
else
{
uint8_t v_tag_2780_; 
lean_dec(v___y_2740_);
lean_del_object(v___x_2725_);
lean_dec(v_snd_2723_);
v_tag_2780_ = 1;
struct lean_results_1 _res = {v___y_2759_, v_tag_2780_};
return _res;
}
v___jp_2742_:
{
uint8_t v___x_2753_; 
v___x_2753_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_2740_);
if (v___x_2753_ == 0)
{
lean_dec(v___y_2740_);
v_a_2730_ = v___x_2727_;
goto v___jp_2729_;
}
else
{
lean_object* v___y_2754_; uint8_t v___y_2755_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(v___y_2740_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
v___y_2754_ = _res.v0;
v___y_2755_ = _res.v1;
}
if (v___y_2755_ == 0)
{
lean_dec(v___y_2754_);
v_a_2730_ = v___x_2727_;
goto v___jp_2729_;
}
else
{
uint8_t v_tag_2756_; 
lean_del_object(v___x_2725_);
v_tag_2756_ = 1;
struct lean_results_1 _res = {v___y_2754_, v_tag_2756_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2781_; 
lean_del_object(v___x_2725_);
lean_dec(v_snd_2723_);
v_tag_2781_ = 1;
struct lean_results_1 _res = {v___y_2740_, v_tag_2781_};
return _res;
}
v___jp_2729_:
{
lean_object* v___x_2732_; 
if (v_isShared_2726_ == 0)
{
lean_ctor_set(v___x_2725_, 1, v_a_2730_);
lean_ctor_set(v___x_2725_, 0, v___x_2728_);
v___x_2732_ = v___x_2725_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v___x_2728_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v_a_2730_);
v___x_2732_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
size_t v___x_2733_; size_t v___x_2734_; 
v___x_2733_ = ((size_t)1ULL);
v___x_2734_ = lean_usize_add(v_i_2708_, v___x_2733_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5(v_as_2706_, v_sz_2707_, v___x_2734_, v___x_2732_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2___boxed(lean_object* v_as_2784_, lean_object* v_sz_2785_, lean_object* v_i_2786_, lean_object* v_b_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
size_t v_sz_boxed_2799_; size_t v_i_boxed_2800_; lean_object* v_res_2801_; 
v_sz_boxed_2799_ = lean_unbox_usize(v_sz_2785_);
lean_dec(v_sz_2785_);
v_i_boxed_2800_ = lean_unbox_usize(v_i_2786_);
lean_dec(v_i_2786_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2(v_as_2784_, v_sz_boxed_2799_, v_i_boxed_2800_, v_b_2787_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_);
v_res_2801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2801_, 0, _res.v0);
}
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2792_);
lean_dec(v___y_2791_);
lean_dec_ref(v___y_2790_);
lean_dec(v___y_2789_);
lean_dec(v___y_2788_);
lean_dec_ref(v_as_2784_);
return v_res_2801_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_2802_, size_t v_sz_2803_, size_t v_i_2804_, lean_object* v_b_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_){
_start:
{
uint8_t v___x_2817_; 
v___x_2817_ = lean_usize_dec_lt(v_i_2804_, v_sz_2803_);
if (v___x_2817_ == 0)
{
uint8_t v_tag_2818_; 
v_tag_2818_ = 0;
struct lean_results_1 _res = {v_b_2805_, v_tag_2818_};
return _res;
}
else
{
lean_object* v_snd_2819_; lean_object* v___x_2821_; uint8_t v_isShared_2822_; uint8_t v_isSharedCheck_2877_; 
v_snd_2819_ = lean_ctor_get(v_b_2805_, 1);
v_isSharedCheck_2877_ = !lean_is_exclusive(v_b_2805_);
if (v_isSharedCheck_2877_ == 0)
{
lean_object* v_unused_2878_; 
v_unused_2878_ = lean_ctor_get(v_b_2805_, 0);
lean_dec(v_unused_2878_);
v___x_2821_ = v_b_2805_;
v_isShared_2822_ = v_isSharedCheck_2877_;
goto v_resetjp_2820_;
}
else
{
lean_inc(v_snd_2819_);
lean_dec(v_b_2805_);
v___x_2821_ = lean_box(0);
v_isShared_2822_ = v_isSharedCheck_2877_;
goto v_resetjp_2820_;
}
v_resetjp_2820_:
{
lean_object* v___x_2823_; lean_object* v_a_2825_; lean_object* v___x_2833_; lean_object* v_a_2834_; lean_object* v___x_2835_; lean_object* v___y_2836_; uint8_t v___y_2837_; 
v___x_2823_ = lean_box(0);
v___x_2833_ = lean_box(0);
v_a_2834_ = lean_array_uget_borrowed(v_as_2802_, v_i_2804_);
v___x_2835_ = lean_st_ref_get(v___y_2806_);
lean_inc(v_a_2834_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2835_, v_a_2834_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
lean_dec(v___x_2835_);
if (v___y_2837_ == 0)
{
lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v_self_2853_; uint8_t v_interpreted_2854_; lean_object* v___y_2855_; uint8_t v___y_2856_; 
v_self_2853_ = lean_ctor_get(v___y_2836_, 0);
v_interpreted_2854_ = lean_ctor_get_uint8(v___y_2836_, sizeof(void*)*12 + 1);
lean_inc_ref(v_self_2853_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(v_self_2853_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
v___y_2855_ = _res.v0;
v___y_2856_ = _res.v1;
}
if (v___y_2856_ == 0)
{
lean_dec(v___y_2855_);
if (v_interpreted_2854_ == 0)
{
lean_dec(v_snd_2819_);
v___y_2839_ = v___y_2806_;
v___y_2840_ = v___y_2807_;
v___y_2841_ = v___y_2808_;
v___y_2842_ = v___y_2809_;
v___y_2843_ = v___y_2810_;
v___y_2844_ = v___y_2811_;
v___y_2845_ = v___y_2812_;
v___y_2846_ = v___y_2813_;
v___y_2847_ = v___y_2814_;
v___y_2848_ = v___y_2815_;
goto v___jp_2838_;
}
else
{
lean_object* v___y_2857_; uint8_t v___y_2858_; 
lean_inc_ref(v_self_2853_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_self_2853_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
v___y_2857_ = _res.v0;
v___y_2858_ = _res.v1;
}
if (v___y_2858_ == 0)
{
if (!lean_is_scalar(v___y_2857_))
{
lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2872_; 
lean_dec(v___y_2836_);
v_isSharedCheck_2872_ = !lean_is_exclusive(v___y_2857_);
if (v_isSharedCheck_2872_ == 0)
{
lean_object* v_unused_2873_; 
v_unused_2873_ = lean_ctor_get(v___y_2857_, 0);
lean_dec(v_unused_2873_);
v___x_2860_ = v___y_2857_;
v_isShared_2861_ = v_isSharedCheck_2872_;
goto v_resetjp_2859_;
}
else
{
lean_dec(v___y_2857_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2872_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
lean_object* v___x_2862_; lean_object* v___y_2863_; uint8_t v___y_2864_; 
v___x_2862_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_2862_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
if (v___y_2864_ == 0)
{
if (lean_obj_tag(v___y_2863_) == 0)
{
lean_object* v___x_2866_; 
lean_del_object(v___x_2821_);
if (v_isShared_2861_ == 0)
{
lean_ctor_set(v___x_2860_, 0, v___y_2863_);
v___x_2866_ = v___x_2860_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v___y_2863_);
v___x_2866_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
lean_object* v___x_2867_; uint8_t v_tag_2868_; 
v___x_2867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2867_, 0, v___x_2866_);
lean_ctor_set(v___x_2867_, 1, v_snd_2819_);
v_tag_2868_ = 0;
struct lean_results_1 _res = {v___x_2867_, v_tag_2868_};
return _res;
}
}
else
{
lean_object* v_a_2870_; 
lean_del_object(v___x_2860_);
lean_dec(v_snd_2819_);
v_a_2870_ = lean_ctor_get(v___y_2863_, 0);
lean_inc(v_a_2870_);
lean_dec_ref_known(v___y_2863_, 1);
v_a_2825_ = v_a_2870_;
goto v___jp_2824_;
}
}
else
{
uint8_t v_tag_2871_; 
lean_del_object(v___x_2860_);
lean_del_object(v___x_2821_);
lean_dec(v_snd_2819_);
v_tag_2871_ = 1;
struct lean_results_1 _res = {v___y_2863_, v_tag_2871_};
return _res;
}
}
}
else
{
lean_dec(v_snd_2819_);
v___y_2839_ = v___y_2806_;
v___y_2840_ = v___y_2807_;
v___y_2841_ = v___y_2808_;
v___y_2842_ = v___y_2809_;
v___y_2843_ = v___y_2810_;
v___y_2844_ = v___y_2811_;
v___y_2845_ = v___y_2812_;
v___y_2846_ = v___y_2813_;
v___y_2847_ = v___y_2814_;
v___y_2848_ = v___y_2815_;
goto v___jp_2838_;
}
}
else
{
uint8_t v_tag_2874_; 
lean_dec(v___y_2836_);
lean_del_object(v___x_2821_);
lean_dec(v_snd_2819_);
v_tag_2874_ = 1;
struct lean_results_1 _res = {v___y_2857_, v_tag_2874_};
return _res;
}
}
}
else
{
uint8_t v_tag_2875_; 
lean_dec(v___y_2836_);
lean_del_object(v___x_2821_);
lean_dec(v_snd_2819_);
v_tag_2875_ = 1;
struct lean_results_1 _res = {v___y_2855_, v_tag_2875_};
return _res;
}
v___jp_2838_:
{
uint8_t v___x_2849_; 
v___x_2849_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_2836_);
if (v___x_2849_ == 0)
{
lean_dec(v___y_2836_);
v_a_2825_ = v___x_2833_;
goto v___jp_2824_;
}
else
{
lean_object* v___y_2850_; uint8_t v___y_2851_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(v___y_2836_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_);
v___y_2850_ = _res.v0;
v___y_2851_ = _res.v1;
}
if (v___y_2851_ == 0)
{
lean_dec(v___y_2850_);
v_a_2825_ = v___x_2833_;
goto v___jp_2824_;
}
else
{
uint8_t v_tag_2852_; 
lean_del_object(v___x_2821_);
v_tag_2852_ = 1;
struct lean_results_1 _res = {v___y_2850_, v_tag_2852_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2876_; 
lean_del_object(v___x_2821_);
lean_dec(v_snd_2819_);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v___y_2836_, v_tag_2876_};
return _res;
}
v___jp_2824_:
{
lean_object* v___x_2827_; 
if (v_isShared_2822_ == 0)
{
lean_ctor_set(v___x_2821_, 1, v_a_2825_);
lean_ctor_set(v___x_2821_, 0, v___x_2823_);
v___x_2827_ = v___x_2821_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v___x_2823_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_a_2825_);
v___x_2827_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
size_t v___x_2828_; size_t v___x_2829_; 
v___x_2828_ = ((size_t)1ULL);
v___x_2829_ = lean_usize_add(v_i_2804_, v___x_2828_);
v_i_2804_ = v___x_2829_;
v_b_2805_ = v___x_2827_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_2879_, lean_object* v_sz_2880_, lean_object* v_i_2881_, lean_object* v_b_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_){
_start:
{
size_t v_sz_boxed_2894_; size_t v_i_boxed_2895_; lean_object* v_res_2896_; 
v_sz_boxed_2894_ = lean_unbox_usize(v_sz_2880_);
lean_dec(v_sz_2880_);
v_i_boxed_2895_ = lean_unbox_usize(v_i_2881_);
lean_dec(v_i_2881_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3_spec__4(v_as_2879_, v_sz_boxed_2894_, v_i_boxed_2895_, v_b_2882_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_);
v_res_2896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2896_, 0, _res.v0);
}
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec(v___y_2886_);
lean_dec_ref(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec_ref(v_as_2879_);
return v_res_2896_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3(lean_object* v_as_2897_, size_t v_sz_2898_, size_t v_i_2899_, lean_object* v_b_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_){
_start:
{
uint8_t v___x_2912_; 
v___x_2912_ = lean_usize_dec_lt(v_i_2899_, v_sz_2898_);
if (v___x_2912_ == 0)
{
uint8_t v_tag_2913_; 
v_tag_2913_ = 0;
struct lean_results_1 _res = {v_b_2900_, v_tag_2913_};
return _res;
}
else
{
lean_object* v_snd_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2972_; 
v_snd_2914_ = lean_ctor_get(v_b_2900_, 1);
v_isSharedCheck_2972_ = !lean_is_exclusive(v_b_2900_);
if (v_isSharedCheck_2972_ == 0)
{
lean_object* v_unused_2973_; 
v_unused_2973_ = lean_ctor_get(v_b_2900_, 0);
lean_dec(v_unused_2973_);
v___x_2916_ = v_b_2900_;
v_isShared_2917_ = v_isSharedCheck_2972_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_snd_2914_);
lean_dec(v_b_2900_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2972_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v_a_2921_; lean_object* v_a_2929_; lean_object* v___x_2930_; lean_object* v___y_2931_; uint8_t v___y_2932_; 
v___x_2918_ = lean_box(0);
v___x_2919_ = lean_box(0);
v_a_2929_ = lean_array_uget_borrowed(v_as_2897_, v_i_2899_);
v___x_2930_ = lean_st_ref_get(v___y_2901_);
lean_inc(v_a_2929_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2930_, v_a_2929_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_);
v___y_2931_ = _res.v0;
v___y_2932_ = _res.v1;
}
lean_dec(v___x_2930_);
if (v___y_2932_ == 0)
{
lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v_self_2948_; uint8_t v_interpreted_2949_; lean_object* v___y_2950_; uint8_t v___y_2951_; 
v_self_2948_ = lean_ctor_get(v___y_2931_, 0);
v_interpreted_2949_ = lean_ctor_get_uint8(v___y_2931_, sizeof(void*)*12 + 1);
lean_inc_ref(v_self_2948_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents(v_self_2948_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_);
v___y_2950_ = _res.v0;
v___y_2951_ = _res.v1;
}
if (v___y_2951_ == 0)
{
lean_dec(v___y_2950_);
if (v_interpreted_2949_ == 0)
{
lean_dec(v_snd_2914_);
v___y_2934_ = v___y_2901_;
v___y_2935_ = v___y_2902_;
v___y_2936_ = v___y_2903_;
v___y_2937_ = v___y_2904_;
v___y_2938_ = v___y_2905_;
v___y_2939_ = v___y_2906_;
v___y_2940_ = v___y_2907_;
v___y_2941_ = v___y_2908_;
v___y_2942_ = v___y_2909_;
v___y_2943_ = v___y_2910_;
goto v___jp_2933_;
}
else
{
lean_object* v___y_2952_; uint8_t v___y_2953_; 
lean_inc_ref(v_self_2948_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_self_2948_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_);
v___y_2952_ = _res.v0;
v___y_2953_ = _res.v1;
}
if (v___y_2953_ == 0)
{
if (!lean_is_scalar(v___y_2952_))
{
lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2967_; 
lean_dec(v___y_2931_);
v_isSharedCheck_2967_ = !lean_is_exclusive(v___y_2952_);
if (v_isSharedCheck_2967_ == 0)
{
lean_object* v_unused_2968_; 
v_unused_2968_ = lean_ctor_get(v___y_2952_, 0);
lean_dec(v_unused_2968_);
v___x_2955_ = v___y_2952_;
v_isShared_2956_ = v_isSharedCheck_2967_;
goto v_resetjp_2954_;
}
else
{
lean_dec(v___y_2952_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2967_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v___x_2957_; lean_object* v___y_2958_; uint8_t v___y_2959_; 
v___x_2957_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkParents_spec__0(v___x_2957_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_);
v___y_2958_ = _res.v0;
v___y_2959_ = _res.v1;
}
if (v___y_2959_ == 0)
{
if (lean_obj_tag(v___y_2958_) == 0)
{
lean_object* v___x_2961_; 
lean_del_object(v___x_2916_);
if (v_isShared_2956_ == 0)
{
lean_ctor_set(v___x_2955_, 0, v___y_2958_);
v___x_2961_ = v___x_2955_;
goto v_reusejp_2960_;
}
else
{
lean_object* v_reuseFailAlloc_2964_; 
v_reuseFailAlloc_2964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2964_, 0, v___y_2958_);
v___x_2961_ = v_reuseFailAlloc_2964_;
goto v_reusejp_2960_;
}
v_reusejp_2960_:
{
lean_object* v___x_2962_; uint8_t v_tag_2963_; 
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2961_);
lean_ctor_set(v___x_2962_, 1, v_snd_2914_);
v_tag_2963_ = 0;
struct lean_results_1 _res = {v___x_2962_, v_tag_2963_};
return _res;
}
}
else
{
lean_object* v_a_2965_; 
lean_del_object(v___x_2955_);
lean_dec(v_snd_2914_);
v_a_2965_ = lean_ctor_get(v___y_2958_, 0);
lean_inc(v_a_2965_);
lean_dec_ref_known(v___y_2958_, 1);
v_a_2921_ = v_a_2965_;
goto v___jp_2920_;
}
}
else
{
uint8_t v_tag_2966_; 
lean_del_object(v___x_2955_);
lean_del_object(v___x_2916_);
lean_dec(v_snd_2914_);
v_tag_2966_ = 1;
struct lean_results_1 _res = {v___y_2958_, v_tag_2966_};
return _res;
}
}
}
else
{
lean_dec(v_snd_2914_);
v___y_2934_ = v___y_2901_;
v___y_2935_ = v___y_2902_;
v___y_2936_ = v___y_2903_;
v___y_2937_ = v___y_2904_;
v___y_2938_ = v___y_2905_;
v___y_2939_ = v___y_2906_;
v___y_2940_ = v___y_2907_;
v___y_2941_ = v___y_2908_;
v___y_2942_ = v___y_2909_;
v___y_2943_ = v___y_2910_;
goto v___jp_2933_;
}
}
else
{
uint8_t v_tag_2969_; 
lean_dec(v___y_2931_);
lean_del_object(v___x_2916_);
lean_dec(v_snd_2914_);
v_tag_2969_ = 1;
struct lean_results_1 _res = {v___y_2952_, v_tag_2969_};
return _res;
}
}
}
else
{
uint8_t v_tag_2970_; 
lean_dec(v___y_2931_);
lean_del_object(v___x_2916_);
lean_dec(v_snd_2914_);
v_tag_2970_ = 1;
struct lean_results_1 _res = {v___y_2950_, v_tag_2970_};
return _res;
}
v___jp_2933_:
{
uint8_t v___x_2944_; 
v___x_2944_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_2931_);
if (v___x_2944_ == 0)
{
lean_dec(v___y_2931_);
v_a_2921_ = v___x_2918_;
goto v___jp_2920_;
}
else
{
lean_object* v___y_2945_; uint8_t v___y_2946_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkEqc(v___y_2931_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_);
v___y_2945_ = _res.v0;
v___y_2946_ = _res.v1;
}
if (v___y_2946_ == 0)
{
lean_dec(v___y_2945_);
v_a_2921_ = v___x_2918_;
goto v___jp_2920_;
}
else
{
uint8_t v_tag_2947_; 
lean_del_object(v___x_2916_);
v_tag_2947_ = 1;
struct lean_results_1 _res = {v___y_2945_, v_tag_2947_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2971_; 
lean_del_object(v___x_2916_);
lean_dec(v_snd_2914_);
v_tag_2971_ = 1;
struct lean_results_1 _res = {v___y_2931_, v_tag_2971_};
return _res;
}
v___jp_2920_:
{
lean_object* v___x_2923_; 
if (v_isShared_2917_ == 0)
{
lean_ctor_set(v___x_2916_, 1, v_a_2921_);
lean_ctor_set(v___x_2916_, 0, v___x_2919_);
v___x_2923_ = v___x_2916_;
goto v_reusejp_2922_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v___x_2919_);
lean_ctor_set(v_reuseFailAlloc_2928_, 1, v_a_2921_);
v___x_2923_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2922_;
}
v_reusejp_2922_:
{
size_t v___x_2924_; size_t v___x_2925_; 
v___x_2924_ = ((size_t)1ULL);
v___x_2925_ = lean_usize_add(v_i_2899_, v___x_2924_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3_spec__4(v_as_2897_, v_sz_2898_, v___x_2925_, v___x_2923_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3___boxed(lean_object* v_as_2974_, lean_object* v_sz_2975_, lean_object* v_i_2976_, lean_object* v_b_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_){
_start:
{
size_t v_sz_boxed_2989_; size_t v_i_boxed_2990_; lean_object* v_res_2991_; 
v_sz_boxed_2989_ = lean_unbox_usize(v_sz_2975_);
lean_dec(v_sz_2975_);
v_i_boxed_2990_ = lean_unbox_usize(v_i_2976_);
lean_dec(v_i_2976_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3(v_as_2974_, v_sz_boxed_2989_, v_i_boxed_2990_, v_b_2977_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v_res_2991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2991_, 0, _res.v0);
}
lean_dec(v___y_2987_);
lean_dec_ref(v___y_2986_);
lean_dec(v___y_2985_);
lean_dec_ref(v___y_2984_);
lean_dec(v___y_2983_);
lean_dec_ref(v___y_2982_);
lean_dec(v___y_2981_);
lean_dec_ref(v___y_2980_);
lean_dec(v___y_2979_);
lean_dec(v___y_2978_);
lean_dec_ref(v_as_2974_);
return v_res_2991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1(lean_object* v_init_2992_, lean_object* v_n_2993_, lean_object* v_b_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_){
_start:
{
if (lean_ptr_tag(v_n_2993_) == 0)
{
lean_object* v_cs_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; size_t v_sz_3009_; size_t v___x_3010_; lean_object* v___y_3011_; uint8_t v___y_3012_; 
v_cs_3006_ = lean_ctor_get(v_n_2993_, 0);
v___x_3007_ = lean_box(0);
v___x_3008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3007_);
lean_ctor_set(v___x_3008_, 1, v_b_2994_);
v_sz_3009_ = lean_array_size(v_cs_3006_);
v___x_3010_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__2(v_init_2992_, v_cs_3006_, v_sz_3009_, v___x_3010_, v___x_3008_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_);
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
if (v___y_3012_ == 0)
{
lean_object* v_fst_3013_; 
v_fst_3013_ = lean_ctor_get(v___y_3011_, 0);
if (!lean_is_scalar(v_fst_3013_))
{
lean_object* v_val_3017_; uint8_t v_tag_3018_; 
lean_inc_ref(v_fst_3013_);
lean_dec(v___y_3011_);
v_val_3017_ = lean_ctor_get(v_fst_3013_, 0);
lean_inc(v_val_3017_);
lean_dec_ref_known(v_fst_3013_, 1);
v_tag_3018_ = 0;
struct lean_results_1 _res = {v_val_3017_, v_tag_3018_};
return _res;
}
else
{
lean_object* v_snd_3014_; lean_object* v___x_3015_; uint8_t v_tag_3016_; 
v_snd_3014_ = lean_ctor_get(v___y_3011_, 1);
lean_inc(v_snd_3014_);
lean_dec(v___y_3011_);
v___x_3015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3015_, 0, v_snd_3014_);
v_tag_3016_ = 0;
struct lean_results_1 _res = {v___x_3015_, v_tag_3016_};
return _res;
}
}
else
{
uint8_t v_tag_3019_; 
v_tag_3019_ = 1;
struct lean_results_1 _res = {v___y_3011_, v_tag_3019_};
return _res;
}
}
else
{
lean_object* v_vs_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; size_t v_sz_3023_; size_t v___x_3024_; lean_object* v___y_3025_; uint8_t v___y_3026_; 
v_vs_3020_ = lean_ctor_get(v_n_2993_, 0);
v___x_3021_ = lean_box(0);
v___x_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
lean_ctor_set(v___x_3022_, 1, v_b_2994_);
v_sz_3023_ = lean_array_size(v_vs_3020_);
v___x_3024_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__3(v_vs_3020_, v_sz_3023_, v___x_3024_, v___x_3022_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_);
v___y_3025_ = _res.v0;
v___y_3026_ = _res.v1;
}
if (v___y_3026_ == 0)
{
lean_object* v_fst_3027_; 
v_fst_3027_ = lean_ctor_get(v___y_3025_, 0);
if (!lean_is_scalar(v_fst_3027_))
{
lean_object* v_val_3031_; uint8_t v_tag_3032_; 
lean_inc_ref(v_fst_3027_);
lean_dec(v___y_3025_);
v_val_3031_ = lean_ctor_get(v_fst_3027_, 0);
lean_inc(v_val_3031_);
lean_dec_ref_known(v_fst_3027_, 1);
v_tag_3032_ = 0;
struct lean_results_1 _res = {v_val_3031_, v_tag_3032_};
return _res;
}
else
{
lean_object* v_snd_3028_; lean_object* v___x_3029_; uint8_t v_tag_3030_; 
v_snd_3028_ = lean_ctor_get(v___y_3025_, 1);
lean_inc(v_snd_3028_);
lean_dec(v___y_3025_);
v___x_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3029_, 0, v_snd_3028_);
v_tag_3030_ = 0;
struct lean_results_1 _res = {v___x_3029_, v_tag_3030_};
return _res;
}
}
else
{
uint8_t v_tag_3033_; 
v_tag_3033_ = 1;
struct lean_results_1 _res = {v___y_3025_, v_tag_3033_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__2(lean_object* v_init_3034_, lean_object* v_as_3035_, size_t v_sz_3036_, size_t v_i_3037_, lean_object* v_b_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_){
_start:
{
uint8_t v___x_3050_; 
v___x_3050_ = lean_usize_dec_lt(v_i_3037_, v_sz_3036_);
if (v___x_3050_ == 0)
{
uint8_t v_tag_3051_; 
v_tag_3051_ = 0;
struct lean_results_1 _res = {v_b_3038_, v_tag_3051_};
return _res;
}
else
{
lean_object* v_snd_3052_; lean_object* v___x_3054_; uint8_t v_isShared_3055_; uint8_t v_isSharedCheck_3074_; 
v_snd_3052_ = lean_ctor_get(v_b_3038_, 1);
v_isSharedCheck_3074_ = !lean_is_exclusive(v_b_3038_);
if (v_isSharedCheck_3074_ == 0)
{
lean_object* v_unused_3075_; 
v_unused_3075_ = lean_ctor_get(v_b_3038_, 0);
lean_dec(v_unused_3075_);
v___x_3054_ = v_b_3038_;
v_isShared_3055_ = v_isSharedCheck_3074_;
goto v_resetjp_3053_;
}
else
{
lean_inc(v_snd_3052_);
lean_dec(v_b_3038_);
v___x_3054_ = lean_box(0);
v_isShared_3055_ = v_isSharedCheck_3074_;
goto v_resetjp_3053_;
}
v_resetjp_3053_:
{
lean_object* v___x_3056_; lean_object* v_a_3057_; lean_object* v___y_3058_; uint8_t v___y_3059_; 
v___x_3056_ = lean_box(0);
v_a_3057_ = lean_array_uget_borrowed(v_as_3035_, v_i_3037_);
lean_inc(v_snd_3052_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1(v_init_3034_, v_a_3057_, v_snd_3052_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_);
v___y_3058_ = _res.v0;
v___y_3059_ = _res.v1;
}
if (v___y_3059_ == 0)
{
if (lean_obj_tag(v___y_3058_) == 0)
{
lean_object* v___x_3060_; lean_object* v___x_3062_; 
v___x_3060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3060_, 0, v___y_3058_);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 0, v___x_3060_);
v___x_3062_ = v___x_3054_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v___x_3060_);
lean_ctor_set(v_reuseFailAlloc_3064_, 1, v_snd_3052_);
v___x_3062_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
uint8_t v_tag_3063_; 
v_tag_3063_ = 0;
struct lean_results_1 _res = {v___x_3062_, v_tag_3063_};
return _res;
}
}
else
{
lean_object* v_a_3065_; lean_object* v___x_3067_; 
lean_dec(v_snd_3052_);
v_a_3065_ = lean_ctor_get(v___y_3058_, 0);
lean_inc(v_a_3065_);
lean_dec_ref_known(v___y_3058_, 1);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 1, v_a_3065_);
lean_ctor_set(v___x_3054_, 0, v___x_3056_);
v___x_3067_ = v___x_3054_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_a_3065_);
v___x_3067_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
size_t v___x_3068_; size_t v___x_3069_; 
v___x_3068_ = ((size_t)1ULL);
v___x_3069_ = lean_usize_add(v_i_3037_, v___x_3068_);
v_i_3037_ = v___x_3069_;
v_b_3038_ = v___x_3067_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3073_; 
lean_del_object(v___x_3054_);
lean_dec(v_snd_3052_);
v_tag_3073_ = 1;
struct lean_results_1 _res = {v___y_3058_, v_tag_3073_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__2___boxed(lean_object* v_init_3076_, lean_object* v_as_3077_, lean_object* v_sz_3078_, lean_object* v_i_3079_, lean_object* v_b_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
size_t v_sz_boxed_3092_; size_t v_i_boxed_3093_; lean_object* v_res_3094_; 
v_sz_boxed_3092_ = lean_unbox_usize(v_sz_3078_);
lean_dec(v_sz_3078_);
v_i_boxed_3093_ = lean_unbox_usize(v_i_3079_);
lean_dec(v_i_3079_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1_spec__2(v_init_3076_, v_as_3077_, v_sz_boxed_3092_, v_i_boxed_3093_, v_b_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_);
v_res_3094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3094_, 0, _res.v0);
}
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
lean_dec(v___y_3086_);
lean_dec_ref(v___y_3085_);
lean_dec(v___y_3084_);
lean_dec_ref(v___y_3083_);
lean_dec(v___y_3082_);
lean_dec(v___y_3081_);
lean_dec_ref(v_as_3077_);
return v_res_3094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1___boxed(lean_object* v_init_3095_, lean_object* v_n_3096_, lean_object* v_b_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_){
_start:
{
lean_object* v_res_3109_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1(v_init_3095_, v_n_3096_, v_b_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_);
v_res_3109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3109_, 0, _res.v0);
}
lean_dec(v___y_3107_);
lean_dec_ref(v___y_3106_);
lean_dec(v___y_3105_);
lean_dec_ref(v___y_3104_);
lean_dec(v___y_3103_);
lean_dec_ref(v___y_3102_);
lean_dec(v___y_3101_);
lean_dec_ref(v___y_3100_);
lean_dec(v___y_3099_);
lean_dec(v___y_3098_);
lean_dec_ref(v_n_3096_);
return v_res_3109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1(lean_object* v_t_3110_, lean_object* v_init_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_){
_start:
{
lean_object* v_root_3123_; lean_object* v_tail_3124_; lean_object* v___y_3125_; uint8_t v___y_3126_; 
v_root_3123_ = lean_ctor_get(v_t_3110_, 0);
v_tail_3124_ = lean_ctor_get(v_t_3110_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__1(v_init_3111_, v_root_3123_, v_init_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_);
v___y_3125_ = _res.v0;
v___y_3126_ = _res.v1;
}
if (v___y_3126_ == 0)
{
if (lean_obj_tag(v___y_3125_) == 0)
{
lean_object* v_a_3127_; uint8_t v_tag_3128_; 
v_a_3127_ = lean_ctor_get(v___y_3125_, 0);
lean_inc(v_a_3127_);
lean_dec_ref_known(v___y_3125_, 1);
v_tag_3128_ = 0;
struct lean_results_1 _res = {v_a_3127_, v_tag_3128_};
return _res;
}
else
{
lean_object* v_a_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; size_t v_sz_3132_; size_t v___x_3133_; lean_object* v___y_3134_; uint8_t v___y_3135_; 
v_a_3129_ = lean_ctor_get(v___y_3125_, 0);
lean_inc(v_a_3129_);
lean_dec_ref_known(v___y_3125_, 1);
v___x_3130_ = lean_box(0);
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3130_);
lean_ctor_set(v___x_3131_, 1, v_a_3129_);
v_sz_3132_ = lean_array_size(v_tail_3124_);
v___x_3133_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1_spec__2(v_tail_3124_, v_sz_3132_, v___x_3133_, v___x_3131_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_);
v___y_3134_ = _res.v0;
v___y_3135_ = _res.v1;
}
if (v___y_3135_ == 0)
{
lean_object* v_fst_3136_; 
v_fst_3136_ = lean_ctor_get(v___y_3134_, 0);
if (!lean_is_scalar(v_fst_3136_))
{
lean_object* v_val_3139_; uint8_t v_tag_3140_; 
lean_inc_ref(v_fst_3136_);
lean_dec(v___y_3134_);
v_val_3139_ = lean_ctor_get(v_fst_3136_, 0);
lean_inc(v_val_3139_);
lean_dec_ref_known(v_fst_3136_, 1);
v_tag_3140_ = 0;
struct lean_results_1 _res = {v_val_3139_, v_tag_3140_};
return _res;
}
else
{
lean_object* v_snd_3137_; uint8_t v_tag_3138_; 
v_snd_3137_ = lean_ctor_get(v___y_3134_, 1);
lean_inc(v_snd_3137_);
lean_dec(v___y_3134_);
v_tag_3138_ = 0;
struct lean_results_1 _res = {v_snd_3137_, v_tag_3138_};
return _res;
}
}
else
{
uint8_t v_tag_3141_; 
v_tag_3141_ = 1;
struct lean_results_1 _res = {v___y_3134_, v_tag_3141_};
return _res;
}
}
}
else
{
uint8_t v_tag_3142_; 
v_tag_3142_ = 1;
struct lean_results_1 _res = {v___y_3125_, v_tag_3142_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1___boxed(lean_object* v_t_3143_, lean_object* v_init_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_){
_start:
{
lean_object* v_res_3156_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1(v_t_3143_, v_init_3144_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
v_res_3156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3156_, 0, _res.v0);
}
lean_dec(v___y_3154_);
lean_dec_ref(v___y_3153_);
lean_dec(v___y_3152_);
lean_dec_ref(v___y_3151_);
lean_dec(v___y_3150_);
lean_dec_ref(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec_ref(v___y_3147_);
lean_dec(v___y_3146_);
lean_dec(v___y_3145_);
lean_dec_ref(v_t_3143_);
return v_res_3156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkInvariants(uint8_t v_expensive_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_){
_start:
{
lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; uint8_t v_debug_3201_; 
v_debug_3201_ = lean_ctor_get_uint8(v_a_3160_, sizeof(void*)*13 + 4);
if (v_debug_3201_ == 0)
{
v___y_3173_ = v_a_3158_;
v___y_3174_ = v_a_3159_;
v___y_3175_ = v_a_3160_;
v___y_3176_ = v_a_3161_;
v___y_3177_ = v_a_3162_;
v___y_3178_ = v_a_3163_;
v___y_3179_ = v_a_3164_;
v___y_3180_ = v_a_3165_;
v___y_3181_ = v_a_3166_;
v___y_3182_ = v_a_3167_;
goto v___jp_3172_;
}
else
{
lean_object* v___y_3202_; uint8_t v___y_3203_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkCongrTable(v_a_3158_, v_a_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_);
v___y_3202_ = _res.v0;
v___y_3203_ = _res.v1;
}
if (v___y_3203_ == 0)
{
lean_object* v___y_3204_; uint8_t v___y_3205_; 
lean_dec(v___y_3202_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getExprs___redArg(v_a_3158_);
v___y_3204_ = _res.v0;
v___y_3205_ = _res.v1;
}
if (v___y_3205_ == 0)
{
lean_object* v___x_3206_; lean_object* v___y_3207_; uint8_t v___y_3208_; 
v___x_3206_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_checkInvariants_spec__1(v___y_3204_, v___x_3206_, v_a_3158_, v_a_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_);
v___y_3207_ = _res.v0;
v___y_3208_ = _res.v1;
}
lean_dec(v___y_3204_);
if (v___y_3208_ == 0)
{
lean_dec(v___y_3207_);
if (v_expensive_3157_ == 0)
{
v___y_3189_ = v_a_3158_;
v___y_3190_ = v_a_3159_;
v___y_3191_ = v_a_3160_;
v___y_3192_ = v_a_3161_;
v___y_3193_ = v_a_3162_;
v___y_3194_ = v_a_3163_;
v___y_3195_ = v_a_3164_;
v___y_3196_ = v_a_3165_;
v___y_3197_ = v_a_3166_;
v___y_3198_ = v_a_3167_;
goto v___jp_3188_;
}
else
{
lean_object* v___y_3209_; uint8_t v___y_3210_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkPtrEqImpliesStructEq(v_a_3158_, v_a_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_);
v___y_3209_ = _res.v0;
v___y_3210_ = _res.v1;
}
if (v___y_3210_ == 0)
{
lean_dec(v___y_3209_);
v___y_3189_ = v_a_3158_;
v___y_3190_ = v_a_3159_;
v___y_3191_ = v_a_3160_;
v___y_3192_ = v_a_3161_;
v___y_3193_ = v_a_3162_;
v___y_3194_ = v_a_3163_;
v___y_3195_ = v_a_3164_;
v___y_3196_ = v_a_3165_;
v___y_3197_ = v_a_3166_;
v___y_3198_ = v_a_3167_;
goto v___jp_3188_;
}
else
{
struct lean_results_1 _res = {v___y_3209_, v___y_3210_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3207_, v___y_3208_};
return _res;
}
}
else
{
uint8_t v_tag_3211_; 
v_tag_3211_ = 1;
struct lean_results_1 _res = {v___y_3204_, v_tag_3211_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3202_, v___y_3203_};
return _res;
}
}
v___jp_3169_:
{
lean_object* v___x_3170_; uint8_t v_tag_3171_; 
v___x_3170_ = lean_box(0);
v_tag_3171_ = 0;
struct lean_results_1 _res = {v___x_3170_, v_tag_3171_};
return _res;
}
v___jp_3172_:
{
if (v_expensive_3157_ == 0)
{
goto v___jp_3169_;
}
else
{
lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v___x_3183_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3181_);
v___x_3184_ = l_Lean_Meta_Grind_grind_debug_proofs;
v___x_3185_ = l_Lean_Option_get___at___00Lean_Meta_Grind_checkInvariants_spec__0(v___x_3183_, v___x_3184_);
lean_dec_ref(v___x_3183_);
if (v___x_3185_ == 0)
{
goto v___jp_3169_;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Inv_0__Lean_Meta_Grind_checkProofs(v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_);
}
}
}
v___jp_3188_:
{
lean_object* v___y_3199_; uint8_t v___y_3200_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_checkInvariants(v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_);
v___y_3199_ = _res.v0;
v___y_3200_ = _res.v1;
}
if (v___y_3200_ == 0)
{
lean_dec(v___y_3199_);
v___y_3173_ = v___y_3189_;
v___y_3174_ = v___y_3190_;
v___y_3175_ = v___y_3191_;
v___y_3176_ = v___y_3192_;
v___y_3177_ = v___y_3193_;
v___y_3178_ = v___y_3194_;
v___y_3179_ = v___y_3195_;
v___y_3180_ = v___y_3196_;
v___y_3181_ = v___y_3197_;
v___y_3182_ = v___y_3198_;
goto v___jp_3172_;
}
else
{
struct lean_results_1 _res = {v___y_3199_, v___y_3200_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkInvariants___boxed(lean_object* v_expensive_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_){
_start:
{
uint8_t v_expensive_boxed_3224_; lean_object* v_res_3225_; 
v_expensive_boxed_3224_ = lean_unbox(v_expensive_3212_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkInvariants(v_expensive_boxed_3224_, v_a_3213_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_, v_a_3222_);
v_res_3225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3225_, 0, _res.v0);
}
lean_dec(v_a_3222_);
lean_dec_ref(v_a_3221_);
lean_dec(v_a_3220_);
lean_dec_ref(v_a_3219_);
lean_dec(v_a_3218_);
lean_dec_ref(v_a_3217_);
lean_dec(v_a_3216_);
lean_dec_ref(v_a_3215_);
lean_dec(v_a_3214_);
lean_dec(v_a_3213_);
return v_res_3225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___lam__0(lean_object* v_x_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_){
_start:
{
lean_object* v___x_3237_; 
lean_inc(v___y_3231_);
lean_inc_ref(v___y_3230_);
lean_inc(v___y_3229_);
lean_inc_ref(v___y_3228_);
lean_inc(v___y_3227_);
v___x_3237_ = lean_apply_10(v_x_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_, v___y_3235_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3237_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3237_);
lean_dec_ref(v___x_3237_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___lam__0___boxed(lean_object* v_x_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_){
_start:
{
lean_object* v_res_3249_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___lam__0(v_x_3238_, v___y_3239_, v___y_3240_, v___y_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_);
v_res_3249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3249_, 0, _res.v0);
}
lean_dec(v___y_3243_);
lean_dec_ref(v___y_3242_);
lean_dec(v___y_3241_);
lean_dec_ref(v___y_3240_);
lean_dec(v___y_3239_);
return v_res_3249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg(lean_object* v_mvarId_3250_, lean_object* v_x_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_){
_start:
{
lean_object* v___f_3262_; lean_object* v___y_3263_; uint8_t v___y_3264_; 
lean_inc(v___y_3256_);
lean_inc_ref(v___y_3255_);
lean_inc(v___y_3254_);
lean_inc_ref(v___y_3253_);
lean_inc(v___y_3252_);
v___f_3262_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_3262_, 0, v_x_3251_);
lean_closure_set(v___f_3262_, 1, v___y_3252_);
lean_closure_set(v___f_3262_, 2, v___y_3253_);
lean_closure_set(v___f_3262_, 3, v___y_3254_);
lean_closure_set(v___f_3262_, 4, v___y_3255_);
lean_closure_set(v___f_3262_, 5, v___y_3256_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3250_, v___f_3262_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3263_ = _res.v0;
v___y_3264_ = _res.v1;
}
if (v___y_3264_ == 0)
{
struct lean_results_1 _res = {v___y_3263_, v___y_3264_};
return _res;
}
else
{
uint8_t v_tag_3265_; 
v_tag_3265_ = 1;
struct lean_results_1 _res = {v___y_3263_, v_tag_3265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg___boxed(lean_object* v_mvarId_3266_, lean_object* v_x_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_){
_start:
{
lean_object* v_res_3278_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg(v_mvarId_3266_, v_x_3267_, v___y_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_);
v_res_3278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3278_, 0, _res.v0);
}
lean_dec(v___y_3276_);
lean_dec_ref(v___y_3275_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec(v___y_3272_);
lean_dec_ref(v___y_3271_);
lean_dec(v___y_3270_);
lean_dec_ref(v___y_3269_);
lean_dec(v___y_3268_);
return v_res_3278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0(lean_object* v_00_u03b1_3279_, lean_object* v_mvarId_3280_, lean_object* v_x_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg(v_mvarId_3280_, v_x_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___boxed(lean_object* v_00_u03b1_3294_, lean_object* v_mvarId_3295_, lean_object* v_x_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_){
_start:
{
lean_object* v_res_3307_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0(v_00_u03b1_3294_, v_mvarId_3295_, v_x_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_);
v_res_3307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3307_, 0, _res.v0);
}
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec(v___y_3301_);
lean_dec_ref(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3297_);
return v_res_3307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_checkInvariants___lam__0(lean_object* v_goal_3308_, uint8_t v_expensive_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_){
_start:
{
lean_object* v___x_3320_; lean_object* v___y_3321_; uint8_t v___y_3322_; 
v___x_3320_ = lean_st_mk_ref(v_goal_3308_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkInvariants(v_expensive_3309_, v___x_3320_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3321_ = _res.v0;
v___y_3322_ = _res.v1;
}
if (v___y_3322_ == 0)
{
lean_object* v___x_3323_; lean_object* v___x_3324_; uint8_t v_tag_3325_; 
lean_dec(v___y_3321_);
v___x_3323_ = lean_st_ref_get(v___x_3320_);
v___x_3324_ = lean_st_ref_get(v___x_3320_);
lean_dec(v___x_3320_);
lean_dec(v___x_3324_);
v_tag_3325_ = 0;
struct lean_results_1 _res = {v___x_3323_, v_tag_3325_};
return _res;
}
else
{
uint8_t v_tag_3326_; 
lean_dec(v___x_3320_);
v_tag_3326_ = 1;
struct lean_results_1 _res = {v___y_3321_, v_tag_3326_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_checkInvariants___lam__0___boxed(lean_object* v_goal_3327_, lean_object* v_expensive_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_){
_start:
{
uint8_t v_expensive_boxed_3339_; lean_object* v_res_3340_; 
v_expensive_boxed_3339_ = lean_unbox(v_expensive_3328_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_checkInvariants___lam__0(v_goal_3327_, v_expensive_boxed_3339_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
v_res_3340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3340_, 0, _res.v0);
}
lean_dec(v___y_3337_);
lean_dec_ref(v___y_3336_);
lean_dec(v___y_3335_);
lean_dec_ref(v___y_3334_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
return v_res_3340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_checkInvariants(lean_object* v_goal_3341_, uint8_t v_expensive_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_){
_start:
{
lean_object* v_mvarId_3353_; lean_object* v___x_3354_; lean_object* v___f_3355_; lean_object* v___x_3356_; lean_object* v___y_3357_; uint8_t v___y_3358_; 
v_mvarId_3353_ = lean_ctor_get(v_goal_3341_, 1);
lean_inc(v_mvarId_3353_);
v___x_3354_ = lean_box(v_expensive_3342_);
v___f_3355_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Goal_checkInvariants___lam__0___boxed), 12, 2);
lean_closure_set(v___f_3355_, 0, v_goal_3341_);
lean_closure_set(v___f_3355_, 1, v___x_3354_);
v___x_3356_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_Goal_checkInvariants_spec__0___redArg(v_mvarId_3353_, v___f_3355_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_);
v___y_3357_ = _res.v0;
v___y_3358_ = _res.v1;
}
if (v___y_3358_ == 0)
{
uint8_t v_tag_3359_; 
lean_dec(v___y_3357_);
v_tag_3359_ = 0;
struct lean_results_1 _res = {v___x_3356_, v_tag_3359_};
return _res;
}
else
{
uint8_t v_tag_3360_; 
v_tag_3360_ = 1;
struct lean_results_1 _res = {v___y_3357_, v_tag_3360_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_checkInvariants___boxed(lean_object* v_goal_3361_, lean_object* v_expensive_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_){
_start:
{
uint8_t v_expensive_boxed_3373_; lean_object* v_res_3374_; 
v_expensive_boxed_3373_ = lean_unbox(v_expensive_3362_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_checkInvariants(v_goal_3361_, v_expensive_boxed_3373_, v_a_3363_, v_a_3364_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_);
v_res_3374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3374_, 0, _res.v0);
}
lean_dec(v_a_3371_);
lean_dec_ref(v_a_3370_);
lean_dec(v_a_3369_);
lean_dec_ref(v_a_3368_);
lean_dec(v_a_3367_);
lean_dec_ref(v_a_3366_);
lean_dec(v_a_3365_);
lean_dec_ref(v_a_3364_);
lean_dec(v_a_3363_);
return v_res_3374_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Canon(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Inv(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Inv(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Canon(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Inv(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Inv(builtin);
}
#ifdef __cplusplus
}
#endif
