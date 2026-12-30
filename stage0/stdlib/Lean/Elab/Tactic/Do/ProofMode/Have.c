// Lean compiler output
// Module: Lean.Elab.Tactic.Do.ProofMode.Have
// Imports: public import Std.Tactic.Do.Syntax public import Lean.Elab.Tactic.Basic import Lean.Elab.Tactic.Do.ProofMode.Focus import Lean.Elab.Tactic.ElabTerm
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_elabTerm(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_mkApp10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHyp(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "SPred"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Have"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dup"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Hypothesis "};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " not found"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "mdup"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__3_value),LEAN_SCALAR_PTR_LITERAL(81, 112, 88, 152, 42, 238, 157, 119)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__5_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMDup(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ProofMode"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabMDup"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 237, 91, 55, 155, 74, 73, 223)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "have"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "mhave"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 47, 33, 106, 233, 48, 163, 59)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(162, 48, 62, 20, 172, 253, 5, 185)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabMHave"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 11, 27, 98, 145, 254, 24, 229)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "replace"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mreplace"};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(179, 100, 86, 218, 99, 164, 72, 83)}};
static const lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elabMReplace"};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 141, 64, 183, 187, 157, 254, 157)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 74, 68, 148, 0, 14, 81, 75)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value_aux_4),((lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 34, 48, 214, 220, 188, 132, 60)}};
static const lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___closed__0(void){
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg(){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___closed__0);
v_tag_6_ = 1;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg___boxed(lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0(lean_object* v_00_u03b1_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___boxed(lean_object* v_00_u03b1_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0(v_00_u03b1_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(lean_object* v___y_32_){
_start:
{
lean_object* v___x_34_; lean_object* v_ngen_35_; lean_object* v_namePrefix_36_; lean_object* v_idx_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_67_; 
v___x_34_ = lean_st_ref_get(v___y_32_);
v_ngen_35_ = lean_ctor_get(v___x_34_, 2);
lean_inc_ref(v_ngen_35_);
lean_dec(v___x_34_);
v_namePrefix_36_ = lean_ctor_get(v_ngen_35_, 0);
v_idx_37_ = lean_ctor_get(v_ngen_35_, 1);
v_isSharedCheck_67_ = !lean_is_exclusive(v_ngen_35_);
if (v_isSharedCheck_67_ == 0)
{
v___x_39_ = v_ngen_35_;
v_isShared_40_ = v_isSharedCheck_67_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_idx_37_);
lean_inc(v_namePrefix_36_);
lean_dec(v_ngen_35_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_67_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v_r_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_45_; 
lean_inc(v_idx_37_);
lean_inc(v_namePrefix_36_);
v_r_41_ = l_Lean_Name_num___override(v_namePrefix_36_, v_idx_37_);
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_nat_add(v_idx_37_, v___x_42_);
lean_dec(v_idx_37_);
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 1, v___x_43_);
v___x_45_ = v___x_39_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v_namePrefix_36_);
lean_ctor_set(v_reuseFailAlloc_66_, 1, v___x_43_);
v___x_45_ = v_reuseFailAlloc_66_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
lean_object* v___x_46_; lean_object* v_env_47_; lean_object* v_nextMacroScope_48_; lean_object* v_auxDeclNGen_49_; lean_object* v_traceState_50_; lean_object* v_cache_51_; lean_object* v_recordedDeps_52_; lean_object* v_messages_53_; lean_object* v_infoState_54_; lean_object* v_snapshotTasks_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_64_; 
v___x_46_ = lean_st_ref_take(v___y_32_);
v_env_47_ = lean_ctor_get(v___x_46_, 0);
v_nextMacroScope_48_ = lean_ctor_get(v___x_46_, 1);
v_auxDeclNGen_49_ = lean_ctor_get(v___x_46_, 3);
v_traceState_50_ = lean_ctor_get(v___x_46_, 4);
v_cache_51_ = lean_ctor_get(v___x_46_, 5);
v_recordedDeps_52_ = lean_ctor_get(v___x_46_, 6);
v_messages_53_ = lean_ctor_get(v___x_46_, 7);
v_infoState_54_ = lean_ctor_get(v___x_46_, 8);
v_snapshotTasks_55_ = lean_ctor_get(v___x_46_, 9);
v_isSharedCheck_64_ = !lean_is_exclusive(v___x_46_);
if (v_isSharedCheck_64_ == 0)
{
lean_object* v_unused_65_; 
v_unused_65_ = lean_ctor_get(v___x_46_, 2);
lean_dec(v_unused_65_);
v___x_57_ = v___x_46_;
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_snapshotTasks_55_);
lean_inc(v_infoState_54_);
lean_inc(v_messages_53_);
lean_inc(v_recordedDeps_52_);
lean_inc(v_cache_51_);
lean_inc(v_traceState_50_);
lean_inc(v_auxDeclNGen_49_);
lean_inc(v_nextMacroScope_48_);
lean_inc(v_env_47_);
lean_dec(v___x_46_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_64_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_60_; 
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 2, v___x_45_);
v___x_60_ = v___x_57_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v_env_47_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_nextMacroScope_48_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v___x_45_);
lean_ctor_set(v_reuseFailAlloc_63_, 3, v_auxDeclNGen_49_);
lean_ctor_set(v_reuseFailAlloc_63_, 4, v_traceState_50_);
lean_ctor_set(v_reuseFailAlloc_63_, 5, v_cache_51_);
lean_ctor_set(v_reuseFailAlloc_63_, 6, v_recordedDeps_52_);
lean_ctor_set(v_reuseFailAlloc_63_, 7, v_messages_53_);
lean_ctor_set(v_reuseFailAlloc_63_, 8, v_infoState_54_);
lean_ctor_set(v_reuseFailAlloc_63_, 9, v_snapshotTasks_55_);
v___x_60_ = v_reuseFailAlloc_63_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
lean_object* v___x_61_; uint8_t v_tag_62_; 
v___x_61_ = lean_st_ref_put(v___y_32_, v___x_60_);
v_tag_62_ = 0;
struct lean_results_1 _res = {v_r_41_, v_tag_62_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg___boxed(lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1(lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(v___y_78_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___boxed(lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1(v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
return v_res_91_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___lam__0(lean_object* v_x_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v___x_102_; 
lean_inc(v___y_96_);
lean_inc_ref(v___y_95_);
lean_inc(v___y_94_);
lean_inc_ref(v___y_93_);
v___x_102_ = lean_apply_9(v_x_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_102_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_102_);
lean_dec_ref(v___x_102_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___lam__0___boxed(lean_object* v_x_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___lam__0(v_x_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(lean_object* v_mvarId_114_, lean_object* v_x_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_){
_start:
{
lean_object* v___f_125_; lean_object* v___y_126_; uint8_t v___y_127_; 
lean_inc(v___y_119_);
lean_inc_ref(v___y_118_);
lean_inc(v___y_117_);
lean_inc_ref(v___y_116_);
v___f_125_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_125_, 0, v_x_115_);
lean_closure_set(v___f_125_, 1, v___y_116_);
lean_closure_set(v___f_125_, 2, v___y_117_);
lean_closure_set(v___f_125_, 3, v___y_118_);
lean_closure_set(v___f_125_, 4, v___y_119_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_114_, v___f_125_, v___y_120_, v___y_121_, v___y_122_, v___y_123_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
if (v___y_127_ == 0)
{
struct lean_results_1 _res = {v___y_126_, v___y_127_};
return _res;
}
else
{
uint8_t v_tag_128_; 
v_tag_128_ = 1;
struct lean_results_1 _res = {v___y_126_, v_tag_128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg___boxed(lean_object* v_mvarId_129_, lean_object* v_x_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(v_mvarId_129_, v_x_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
return v_res_140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4(lean_object* v_00_u03b1_141_, lean_object* v_mvarId_142_, lean_object* v_x_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(v_mvarId_142_, v_x_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___boxed(lean_object* v_00_u03b1_155_, lean_object* v_mvarId_156_, lean_object* v_x_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4(v_00_u03b1_155_, v_mvarId_156_, v_x_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(lean_object* v_x_168_, lean_object* v_x_169_, lean_object* v_x_170_, lean_object* v_x_171_){
_start:
{
lean_object* v_ks_172_; lean_object* v_vs_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_197_; 
v_ks_172_ = lean_ctor_get(v_x_168_, 0);
v_vs_173_ = lean_ctor_get(v_x_168_, 1);
v_isSharedCheck_197_ = !lean_is_exclusive(v_x_168_);
if (v_isSharedCheck_197_ == 0)
{
v___x_175_ = v_x_168_;
v_isShared_176_ = v_isSharedCheck_197_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_vs_173_);
lean_inc(v_ks_172_);
lean_dec(v_x_168_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_197_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = lean_array_get_size(v_ks_172_);
v___x_178_ = lean_nat_dec_lt(v_x_169_, v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_182_; 
lean_dec(v_x_169_);
v___x_179_ = lean_array_push(v_ks_172_, v_x_170_);
v___x_180_ = lean_array_push(v_vs_173_, v_x_171_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_180_);
lean_ctor_set(v___x_175_, 0, v___x_179_);
v___x_182_ = v___x_175_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v___x_180_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
else
{
lean_object* v_k_x27_184_; uint8_t v___x_185_; 
v_k_x27_184_ = lean_array_fget_borrowed(v_ks_172_, v_x_169_);
v___x_185_ = l_Lean_instBEqMVarId_beq(v_x_170_, v_k_x27_184_);
if (v___x_185_ == 0)
{
lean_object* v___x_187_; 
if (v_isShared_176_ == 0)
{
v___x_187_ = v___x_175_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_ks_172_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_vs_173_);
v___x_187_ = v_reuseFailAlloc_191_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v_x_169_, v___x_188_);
lean_dec(v_x_169_);
v_x_168_ = v___x_187_;
v_x_169_ = v___x_189_;
goto _start;
}
}
else
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_195_; 
v___x_192_ = lean_array_fset(v_ks_172_, v_x_169_, v_x_170_);
v___x_193_ = lean_array_fset(v_vs_173_, v_x_169_, v_x_171_);
lean_dec(v_x_169_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_193_);
lean_ctor_set(v___x_175_, 0, v___x_192_);
v___x_195_ = v___x_175_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v___x_193_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7___redArg(lean_object* v_n_198_, lean_object* v_k_199_, lean_object* v_v_200_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = lean_unsigned_to_nat(0u);
v___x_202_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(v_n_198_, v___x_201_, v_k_199_, v_v_200_);
return v___x_202_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(lean_object* v_x_204_, size_t v_x_205_, size_t v_x_206_, lean_object* v_x_207_, lean_object* v_x_208_){
_start:
{
if (lean_ptr_tag(v_x_204_) == 0)
{
lean_object* v_es_209_; size_t v___x_210_; size_t v___x_211_; lean_object* v_j_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v_es_209_ = lean_ctor_get(v_x_204_, 0);
v___x_210_ = ((size_t)31ULL);
v___x_211_ = lean_usize_land(v_x_205_, v___x_210_);
v_j_212_ = lean_usize_to_nat(v___x_211_);
v___x_213_ = lean_array_get_size(v_es_209_);
v___x_214_ = lean_nat_dec_lt(v_j_212_, v___x_213_);
if (v___x_214_ == 0)
{
lean_dec(v_j_212_);
lean_dec(v_x_208_);
lean_dec(v_x_207_);
return v_x_204_;
}
else
{
lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_254_; 
lean_inc_ref(v_es_209_);
v_isSharedCheck_254_ = !lean_is_exclusive(v_x_204_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v_x_204_, 0);
lean_dec(v_unused_255_);
v___x_216_ = v_x_204_;
v_isShared_217_ = v_isSharedCheck_254_;
goto v_resetjp_215_;
}
else
{
lean_dec(v_x_204_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_254_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v_xs_218_; lean_object* v_v_219_; lean_object* v___x_220_; lean_object* v_xs_x27_221_; lean_object* v___y_223_; 
v_xs_218_ = lean_ensure_exclusive_array(v_es_209_);
v_v_219_ = lean_array_fget_borrowed(v_xs_218_, v_j_212_);
v___x_220_ = lean_box(0);
v_xs_x27_221_ = lean_array_fset_exclusive_no_dec(v_xs_218_, v_j_212_, v___x_220_);
switch(lean_obj_tag(v_v_219_))
{
case 0:
{
lean_object* v_key_228_; lean_object* v_val_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_239_; 
v_key_228_ = lean_ctor_get(v_v_219_, 0);
v_val_229_ = lean_ctor_get(v_v_219_, 1);
v_isSharedCheck_239_ = !lean_is_exclusive(v_v_219_);
if (v_isSharedCheck_239_ == 0)
{
v___x_231_ = v_v_219_;
v_isShared_232_ = v_isSharedCheck_239_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_val_229_);
lean_inc(v_key_228_);
lean_dec(v_v_219_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_239_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
uint8_t v___x_233_; 
v___x_233_ = l_Lean_instBEqMVarId_beq(v_x_207_, v_key_228_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_235_; 
lean_del_object(v___x_231_);
v___x_234_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_228_, v_val_229_, v_x_207_, v_x_208_);
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
v___y_223_ = v___x_235_;
goto v___jp_222_;
}
else
{
lean_object* v___x_237_; 
lean_dec(v_val_229_);
lean_dec(v_key_228_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 1, v_x_208_);
lean_ctor_set(v___x_231_, 0, v_x_207_);
v___x_237_ = v___x_231_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_x_207_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_x_208_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
v___y_223_ = v___x_237_;
goto v___jp_222_;
}
}
}
}
case 1:
{
lean_object* v_node_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_252_; 
v_node_240_ = lean_ctor_get(v_v_219_, 0);
v_isSharedCheck_252_ = !lean_is_exclusive(v_v_219_);
if (v_isSharedCheck_252_ == 0)
{
v___x_242_ = v_v_219_;
v_isShared_243_ = v_isSharedCheck_252_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_node_240_);
lean_dec(v_v_219_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_252_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; lean_object* v___x_248_; lean_object* v___x_250_; 
v___x_244_ = ((size_t)5ULL);
v___x_245_ = lean_usize_shift_right(v_x_205_, v___x_244_);
v___x_246_ = ((size_t)1ULL);
v___x_247_ = lean_usize_add(v_x_206_, v___x_246_);
v___x_248_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(v_node_240_, v___x_245_, v___x_247_, v_x_207_, v_x_208_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 0, v___x_248_);
v___x_250_ = v___x_242_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_248_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
v___y_223_ = v___x_250_;
goto v___jp_222_;
}
}
}
case 2:
{
lean_object* v___x_253_; 
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v_x_207_);
lean_ctor_set(v___x_253_, 1, v_x_208_);
v___y_223_ = v___x_253_;
goto v___jp_222_;
}
default: LEAN_UNREACHABLE();
}
v___jp_222_:
{
lean_object* v___x_224_; lean_object* v___x_226_; 
v___x_224_ = lean_array_fset(v_xs_x27_221_, v_j_212_, v___y_223_);
lean_dec(v_j_212_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_224_);
v___x_226_ = v___x_216_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_224_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
}
}
else
{
lean_object* v_ks_256_; lean_object* v_vs_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_275_; 
v_ks_256_ = lean_ctor_get(v_x_204_, 0);
v_vs_257_ = lean_ctor_get(v_x_204_, 1);
v_isSharedCheck_275_ = !lean_is_exclusive(v_x_204_);
if (v_isSharedCheck_275_ == 0)
{
v___x_259_ = v_x_204_;
v_isShared_260_ = v_isSharedCheck_275_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_vs_257_);
lean_inc(v_ks_256_);
lean_dec(v_x_204_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_275_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_262_; 
if (v_isShared_260_ == 0)
{
v___x_262_ = v___x_259_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v_ks_256_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_vs_257_);
v___x_262_ = v_reuseFailAlloc_274_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v_newNode_263_; size_t v___x_264_; uint8_t v___x_265_; 
v_newNode_263_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7___redArg(v___x_262_, v_x_207_, v_x_208_);
v___x_264_ = ((size_t)7ULL);
v___x_265_ = lean_usize_dec_le(v___x_264_, v_x_206_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_266_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_263_);
v___x_267_ = lean_unsigned_to_nat(4u);
v___x_268_ = lean_nat_dec_lt(v___x_266_, v___x_267_);
lean_dec(v___x_266_);
if (v___x_268_ == 0)
{
lean_object* v_ks_269_; lean_object* v_vs_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v_ks_269_ = lean_ctor_get(v_newNode_263_, 0);
lean_inc_ref(v_ks_269_);
v_vs_270_ = lean_ctor_get(v_newNode_263_, 1);
lean_inc_ref(v_vs_270_);
lean_dec_ref(v_newNode_263_);
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_272_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___closed__0);
v___x_273_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg(v_x_206_, v_ks_269_, v_vs_270_, v___x_271_, v___x_272_);
lean_dec_ref(v_vs_270_);
lean_dec_ref(v_ks_269_);
return v___x_273_;
}
else
{
return v_newNode_263_;
}
}
else
{
return v_newNode_263_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg(size_t v_depth_276_, lean_object* v_keys_277_, lean_object* v_vals_278_, lean_object* v_i_279_, lean_object* v_entries_280_){
_start:
{
lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_281_ = lean_array_get_size(v_keys_277_);
v___x_282_ = lean_nat_dec_lt(v_i_279_, v___x_281_);
if (v___x_282_ == 0)
{
lean_dec(v_i_279_);
return v_entries_280_;
}
else
{
lean_object* v_k_283_; lean_object* v_v_284_; uint64_t v___x_285_; size_t v_h_286_; size_t v___x_287_; lean_object* v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; size_t v_h_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v_k_283_ = lean_array_fget_borrowed(v_keys_277_, v_i_279_);
v_v_284_ = lean_array_fget_borrowed(v_vals_278_, v_i_279_);
v___x_285_ = l_Lean_instHashableMVarId_hash(v_k_283_);
v_h_286_ = lean_uint64_to_usize(v___x_285_);
v___x_287_ = ((size_t)5ULL);
v___x_288_ = lean_unsigned_to_nat(1u);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_sub(v_depth_276_, v___x_289_);
v___x_291_ = lean_usize_mul(v___x_287_, v___x_290_);
v_h_292_ = lean_usize_shift_right(v_h_286_, v___x_291_);
v___x_293_ = lean_nat_add(v_i_279_, v___x_288_);
lean_dec(v_i_279_);
lean_inc(v_v_284_);
lean_inc(v_k_283_);
v___x_294_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(v_entries_280_, v_h_292_, v_depth_276_, v_k_283_, v_v_284_);
v_i_279_ = v___x_293_;
v_entries_280_ = v___x_294_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_depth_296_, lean_object* v_keys_297_, lean_object* v_vals_298_, lean_object* v_i_299_, lean_object* v_entries_300_){
_start:
{
size_t v_depth_boxed_301_; lean_object* v_res_302_; 
v_depth_boxed_301_ = lean_unbox_usize(v_depth_296_);
lean_dec(v_depth_296_);
v_res_302_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg(v_depth_boxed_301_, v_keys_297_, v_vals_298_, v_i_299_, v_entries_300_);
lean_dec_ref(v_vals_298_);
lean_dec_ref(v_keys_297_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg___boxed(lean_object* v_x_303_, lean_object* v_x_304_, lean_object* v_x_305_, lean_object* v_x_306_, lean_object* v_x_307_){
_start:
{
size_t v_x_5897__boxed_308_; size_t v_x_5898__boxed_309_; lean_object* v_res_310_; 
v_x_5897__boxed_308_ = lean_unbox_usize(v_x_304_);
lean_dec(v_x_304_);
v_x_5898__boxed_309_ = lean_unbox_usize(v_x_305_);
lean_dec(v_x_305_);
v_res_310_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(v_x_303_, v_x_5897__boxed_308_, v_x_5898__boxed_309_, v_x_306_, v_x_307_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2___redArg(lean_object* v_x_311_, lean_object* v_x_312_, lean_object* v_x_313_){
_start:
{
uint64_t v___x_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v___x_317_; 
v___x_314_ = l_Lean_instHashableMVarId_hash(v_x_312_);
v___x_315_ = lean_uint64_to_usize(v___x_314_);
v___x_316_ = ((size_t)1ULL);
v___x_317_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(v_x_311_, v___x_315_, v___x_316_, v_x_312_, v_x_313_);
return v___x_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(lean_object* v_mvarId_318_, lean_object* v_val_319_, lean_object* v___y_320_){
_start:
{
lean_object* v___x_322_; lean_object* v_mctx_323_; lean_object* v_cache_324_; lean_object* v_zetaDeltaFVarIds_325_; lean_object* v_postponed_326_; lean_object* v_diag_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_356_; 
v___x_322_ = lean_st_ref_take(v___y_320_);
v_mctx_323_ = lean_ctor_get(v___x_322_, 0);
v_cache_324_ = lean_ctor_get(v___x_322_, 1);
v_zetaDeltaFVarIds_325_ = lean_ctor_get(v___x_322_, 2);
v_postponed_326_ = lean_ctor_get(v___x_322_, 3);
v_diag_327_ = lean_ctor_get(v___x_322_, 4);
v_isSharedCheck_356_ = !lean_is_exclusive(v___x_322_);
if (v_isSharedCheck_356_ == 0)
{
v___x_329_ = v___x_322_;
v_isShared_330_ = v_isSharedCheck_356_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_diag_327_);
lean_inc(v_postponed_326_);
lean_inc(v_zetaDeltaFVarIds_325_);
lean_inc(v_cache_324_);
lean_inc(v_mctx_323_);
lean_dec(v___x_322_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_356_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v_depth_331_; lean_object* v_levelAssignDepth_332_; lean_object* v_lmvarCounter_333_; lean_object* v_mvarCounter_334_; lean_object* v_lDecls_335_; lean_object* v_decls_336_; lean_object* v_userNames_337_; lean_object* v_lAssignment_338_; lean_object* v_eAssignment_339_; lean_object* v_dAssignment_340_; lean_object* v_instanceTypedMVars_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_355_; 
v_depth_331_ = lean_ctor_get(v_mctx_323_, 0);
v_levelAssignDepth_332_ = lean_ctor_get(v_mctx_323_, 1);
v_lmvarCounter_333_ = lean_ctor_get(v_mctx_323_, 2);
v_mvarCounter_334_ = lean_ctor_get(v_mctx_323_, 3);
v_lDecls_335_ = lean_ctor_get(v_mctx_323_, 4);
v_decls_336_ = lean_ctor_get(v_mctx_323_, 5);
v_userNames_337_ = lean_ctor_get(v_mctx_323_, 6);
v_lAssignment_338_ = lean_ctor_get(v_mctx_323_, 7);
v_eAssignment_339_ = lean_ctor_get(v_mctx_323_, 8);
v_dAssignment_340_ = lean_ctor_get(v_mctx_323_, 9);
v_instanceTypedMVars_341_ = lean_ctor_get(v_mctx_323_, 10);
v_isSharedCheck_355_ = !lean_is_exclusive(v_mctx_323_);
if (v_isSharedCheck_355_ == 0)
{
v___x_343_ = v_mctx_323_;
v_isShared_344_ = v_isSharedCheck_355_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_instanceTypedMVars_341_);
lean_inc(v_dAssignment_340_);
lean_inc(v_eAssignment_339_);
lean_inc(v_lAssignment_338_);
lean_inc(v_userNames_337_);
lean_inc(v_decls_336_);
lean_inc(v_lDecls_335_);
lean_inc(v_mvarCounter_334_);
lean_inc(v_lmvarCounter_333_);
lean_inc(v_levelAssignDepth_332_);
lean_inc(v_depth_331_);
lean_dec(v_mctx_323_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_355_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_348_; 
v___x_345_ = lean_box(0);
v___x_346_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2___redArg(v_eAssignment_339_, v_mvarId_318_, v_val_319_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 8, v___x_346_);
v___x_348_ = v___x_343_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_depth_331_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_levelAssignDepth_332_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_lmvarCounter_333_);
lean_ctor_set(v_reuseFailAlloc_354_, 3, v_mvarCounter_334_);
lean_ctor_set(v_reuseFailAlloc_354_, 4, v_lDecls_335_);
lean_ctor_set(v_reuseFailAlloc_354_, 5, v_decls_336_);
lean_ctor_set(v_reuseFailAlloc_354_, 6, v_userNames_337_);
lean_ctor_set(v_reuseFailAlloc_354_, 7, v_lAssignment_338_);
lean_ctor_set(v_reuseFailAlloc_354_, 8, v___x_346_);
lean_ctor_set(v_reuseFailAlloc_354_, 9, v_dAssignment_340_);
lean_ctor_set(v_reuseFailAlloc_354_, 10, v_instanceTypedMVars_341_);
v___x_348_ = v_reuseFailAlloc_354_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
lean_object* v___x_350_; 
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 0, v___x_348_);
v___x_350_ = v___x_329_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_348_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_cache_324_);
lean_ctor_set(v_reuseFailAlloc_353_, 2, v_zetaDeltaFVarIds_325_);
lean_ctor_set(v_reuseFailAlloc_353_, 3, v_postponed_326_);
lean_ctor_set(v_reuseFailAlloc_353_, 4, v_diag_327_);
v___x_350_ = v_reuseFailAlloc_353_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_351_; uint8_t v_tag_352_; 
v___x_351_ = lean_st_ref_put(v___y_320_, v___x_350_);
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_352_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg___boxed(lean_object* v_mvarId_357_, lean_object* v_val_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
lean_object* v_res_361_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(v_mvarId_357_, v_val_358_, v___y_359_);
v_res_361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_361_, 0, _res.v0);
}
lean_dec(v___y_359_);
return v_res_361_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3_spec__4(lean_object* v_msgData_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v___x_368_; lean_object* v_env_369_; uint8_t v___x_370_; lean_object* v_env_371_; lean_object* v___x_372_; lean_object* v_toCold_373_; lean_object* v_mctx_374_; lean_object* v_lctx_375_; lean_object* v_options_376_; lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v_tag_379_; 
v___x_368_ = lean_st_ref_get(v___y_366_);
v_env_369_ = lean_ctor_get(v___x_368_, 0);
lean_inc_ref(v_env_369_);
lean_dec(v___x_368_);
v___x_370_ = 0;
v_env_371_ = l_Lean_Environment_setRecordingDeps(v_env_369_, v___x_370_);
v___x_372_ = lean_st_ref_get(v___y_364_);
v_toCold_373_ = lean_ctor_get(v___y_365_, 0);
v_mctx_374_ = lean_ctor_get(v___x_372_, 0);
lean_inc_ref(v_mctx_374_);
lean_dec(v___x_372_);
v_lctx_375_ = lean_ctor_get(v___y_363_, 2);
v_options_376_ = lean_ctor_get(v_toCold_373_, 2);
lean_inc_ref(v_options_376_);
lean_inc_ref(v_lctx_375_);
v___x_377_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_377_, 0, v_env_371_);
lean_ctor_set(v___x_377_, 1, v_mctx_374_);
lean_ctor_set(v___x_377_, 2, v_lctx_375_);
lean_ctor_set(v___x_377_, 3, v_options_376_);
v___x_378_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
lean_ctor_set(v___x_378_, 1, v_msgData_362_);
v_tag_379_ = 0;
struct lean_results_1 _res = {v___x_378_, v_tag_379_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3_spec__4___boxed(lean_object* v_msgData_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3_spec__4(v_msgData_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg(lean_object* v_msg_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_ref_393_; lean_object* v___y_394_; uint8_t v___y_395_; lean_object* v___x_396_; uint8_t v_tag_397_; 
v_ref_393_ = lean_ctor_get(v___y_390_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3_spec__4(v_msg_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v___y_394_ = _res.v0;
v___y_395_ = _res.v1;
}
lean_inc(v_ref_393_);
v___x_396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_396_, 0, v_ref_393_);
lean_ctor_set(v___x_396_, 1, v___y_394_);
v_tag_397_ = 1;
struct lean_results_1 _res = {v___x_396_, v_tag_397_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg___boxed(lean_object* v_msg_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v_res_404_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg(v_msg_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v_res_404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_404_, 0, _res.v0);
}
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
return v_res_404_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__5));
v___x_412_ = l_Lean_stringToMessageData(v___x_411_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__7));
v___x_415_ = l_Lean_stringToMessageData(v___x_414_);
return v___x_415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0(lean_object* v___x_416_, lean_object* v_snd_417_, lean_object* v___x_418_, lean_object* v___x_419_, uint8_t v___x_420_, lean_object* v___x_421_, lean_object* v_fst_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
if (lean_obj_tag(v___x_416_) == 1)
{
lean_object* v_val_432_; lean_object* v_u_433_; lean_object* v_00_u03c3s_434_; lean_object* v_hyps_435_; lean_object* v_target_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_482_; 
v_val_432_ = lean_ctor_get(v___x_416_, 0);
lean_inc(v_val_432_);
lean_dec_ref_known(v___x_416_, 1);
v_u_433_ = lean_ctor_get(v_snd_417_, 0);
v_00_u03c3s_434_ = lean_ctor_get(v_snd_417_, 1);
v_hyps_435_ = lean_ctor_get(v_snd_417_, 2);
v_target_436_ = lean_ctor_get(v_snd_417_, 3);
v_isSharedCheck_482_ = !lean_is_exclusive(v_snd_417_);
if (v_isSharedCheck_482_ == 0)
{
v___x_438_ = v_snd_417_;
v_isShared_439_ = v_isSharedCheck_482_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_target_436_);
lean_inc(v_hyps_435_);
lean_inc(v_00_u03c3s_434_);
lean_inc(v_u_433_);
lean_dec(v_snd_417_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_482_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v_focusHyp_440_; lean_object* v_restHyps_441_; lean_object* v_proof_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_481_; 
v_focusHyp_440_ = lean_ctor_get(v_val_432_, 0);
v_restHyps_441_ = lean_ctor_get(v_val_432_, 1);
v_proof_442_ = lean_ctor_get(v_val_432_, 2);
v_isSharedCheck_481_ = !lean_is_exclusive(v_val_432_);
if (v_isSharedCheck_481_ == 0)
{
v___x_444_ = v_val_432_;
v_isShared_445_ = v_isSharedCheck_481_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_proof_442_);
lean_inc(v_restHyps_441_);
lean_inc(v_focusHyp_440_);
lean_dec(v_val_432_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_481_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___y_446_; uint8_t v___y_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_451_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(v___y_430_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
v___x_448_ = l_Lean_Syntax_getId(v___x_418_);
v___x_449_ = l_Lean_Expr_consumeMData(v_focusHyp_440_);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 2, v___x_449_);
lean_ctor_set(v___x_444_, 1, v___y_446_);
lean_ctor_set(v___x_444_, 0, v___x_448_);
v___x_451_ = v___x_444_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_448_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v___y_446_);
lean_ctor_set(v_reuseFailAlloc_480_, 2, v___x_449_);
v___x_451_ = v_reuseFailAlloc_480_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___y_452_; uint8_t v___y_453_; 
lean_inc_ref(v___x_451_);
lean_inc_ref(v_00_u03c3s_434_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v___x_419_, v_00_u03c3s_434_, v___x_451_, v___x_420_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
lean_dec(v___y_452_);
v___x_454_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_451_);
lean_inc_ref(v_hyps_435_);
lean_inc_ref_n(v_00_u03c3s_434_, 2);
lean_inc_n(v_u_433_, 2);
v___x_455_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd_x21(v_u_433_, v_00_u03c3s_434_, v_hyps_435_, v___x_454_);
lean_inc_ref(v_target_436_);
if (v_isShared_439_ == 0)
{
lean_ctor_set(v___x_438_, 2, v___x_455_);
v___x_457_ = v___x_438_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_u_433_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_00_u03c3s_434_);
lean_ctor_set(v_reuseFailAlloc_479_, 2, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_479_, 3, v_target_436_);
v___x_457_ = v_reuseFailAlloc_479_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___y_460_; uint8_t v___y_461_; 
v___x_458_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_457_);
v___x_459_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_458_, v___x_459_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___y_472_; uint8_t v___y_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_462_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0));
v___x_463_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1));
v___x_464_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2));
v___x_465_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__3));
v___x_466_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__4));
v___x_467_ = l_Lean_Name_mkStr6(v___x_462_, v___x_463_, v___x_464_, v___x_421_, v___x_465_, v___x_466_);
v___x_468_ = lean_box(0);
v___x_469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_469_, 0, v_u_433_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
v___x_470_ = l_Lean_mkConst(v___x_467_, v___x_469_);
lean_inc(v___y_460_);
v___x_471_ = l_Lean_mkApp7(v___x_470_, v_00_u03c3s_434_, v_hyps_435_, v_restHyps_441_, v_focusHyp_440_, v_target_436_, v_proof_442_, v___y_460_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(v_fst_422_, v___x_471_, v___y_428_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
lean_dec(v___y_472_);
v___x_474_ = l_Lean_Expr_mvarId_x21(v___y_460_);
lean_dec(v___y_460_);
v___x_475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
lean_ctor_set(v___x_475_, 1, v___x_468_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_475_, v___y_424_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
else
{
uint8_t v_tag_478_; 
lean_dec_ref(v_proof_442_);
lean_dec_ref(v_restHyps_441_);
lean_dec_ref(v_focusHyp_440_);
lean_dec_ref(v_target_436_);
lean_dec_ref(v_hyps_435_);
lean_dec_ref(v_00_u03c3s_434_);
lean_dec(v_u_433_);
lean_dec(v_fst_422_);
lean_dec_ref(v___x_421_);
v_tag_478_ = 1;
struct lean_results_1 _res = {v___y_460_, v_tag_478_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_451_);
lean_dec_ref(v_proof_442_);
lean_dec_ref(v_restHyps_441_);
lean_dec_ref(v_focusHyp_440_);
lean_del_object(v___x_438_);
lean_dec_ref(v_target_436_);
lean_dec_ref(v_hyps_435_);
lean_dec_ref(v_00_u03c3s_434_);
lean_dec(v_u_433_);
lean_dec(v_fst_422_);
lean_dec_ref(v___x_421_);
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
lean_dec(v_fst_422_);
lean_dec_ref(v___x_421_);
lean_dec_ref(v_snd_417_);
lean_dec(v___x_416_);
v___x_483_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6, &l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6);
v___x_484_ = l_Lean_MessageData_ofSyntax(v___x_419_);
v___x_485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_485_, 0, v___x_483_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
v___x_486_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8);
v___x_487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_487_, 0, v___x_485_);
lean_ctor_set(v___x_487_, 1, v___x_486_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg(v___x_487_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___boxed(lean_object* v___x_490_, lean_object* v_snd_491_, lean_object* v___x_492_, lean_object* v___x_493_, lean_object* v___x_494_, lean_object* v___x_495_, lean_object* v_fst_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
uint8_t v___x_6202__boxed_506_; lean_object* v_res_507_; 
v___x_6202__boxed_506_ = lean_unbox(v___x_494_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0(v___x_490_, v_snd_491_, v___x_492_, v___x_493_, v___x_6202__boxed_506_, v___x_495_, v_fst_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___x_492_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMDup(lean_object* v_x_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_530_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2));
v___x_531_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4));
lean_inc(v_x_520_);
v___x_532_ = l_Lean_Syntax_isOfKind(v_x_520_, v___x_531_);
if (v___x_532_ == 0)
{
lean_dec(v_x_520_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_535_ = lean_unsigned_to_nat(1u);
v___x_536_ = l_Lean_Syntax_getArg(v_x_520_, v___x_535_);
v___x_537_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__6));
lean_inc(v___x_536_);
v___x_538_ = l_Lean_Syntax_isOfKind(v___x_536_, v___x_537_);
if (v___x_538_ == 0)
{
lean_dec(v___x_536_);
lean_dec(v_x_520_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_541_ = lean_unsigned_to_nat(3u);
v___x_542_ = l_Lean_Syntax_getArg(v_x_520_, v___x_541_);
lean_dec(v_x_520_);
lean_inc(v___x_542_);
v___x_543_ = l_Lean_Syntax_isOfKind(v___x_542_, v___x_537_);
if (v___x_543_ == 0)
{
lean_dec(v___x_542_);
lean_dec(v___x_536_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v___y_546_; uint8_t v___y_547_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
lean_object* v_fst_548_; lean_object* v_snd_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___y_553_; 
v_fst_548_ = lean_ctor_get(v___y_546_, 0);
lean_inc_n(v_fst_548_, 2);
v_snd_549_ = lean_ctor_get(v___y_546_, 1);
lean_inc_n(v_snd_549_, 2);
lean_dec(v___y_546_);
v___x_550_ = l_Lean_Syntax_getId(v___x_536_);
v___x_551_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHyp(v_snd_549_, v___x_550_);
lean_dec(v___x_550_);
v___x_552_ = lean_box(v___x_543_);
v___y_553_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___boxed), 16, 7);
lean_closure_set(v___y_553_, 0, v___x_551_);
lean_closure_set(v___y_553_, 1, v_snd_549_);
lean_closure_set(v___y_553_, 2, v___x_542_);
lean_closure_set(v___y_553_, 3, v___x_536_);
lean_closure_set(v___y_553_, 4, v___x_552_);
lean_closure_set(v___y_553_, 5, v___x_530_);
lean_closure_set(v___y_553_, 6, v_fst_548_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(v_fst_548_, v___y_553_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
}
else
{
uint8_t v_tag_556_; 
lean_dec(v___x_542_);
lean_dec(v___x_536_);
v_tag_556_ = 1;
struct lean_results_1 _res = {v___y_546_, v_tag_556_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___boxed(lean_object* v_x_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMDup(v_x_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
return v_res_567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2(lean_object* v_mvarId_568_, lean_object* v_val_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(v_mvarId_568_, v_val_569_, v___y_575_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___boxed(lean_object* v_mvarId_581_, lean_object* v_val_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2(v_mvarId_581_, v_val_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3(lean_object* v_00_u03b1_593_, lean_object* v_msg_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg(v_msg_594_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___boxed(lean_object* v_00_u03b1_606_, lean_object* v_msg_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3(v_00_u03b1_606_, v_msg_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2(lean_object* v_00_u03b2_618_, lean_object* v_x_619_, lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2___redArg(v_x_619_, v_x_620_, v_x_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4(lean_object* v_00_u03b2_623_, lean_object* v_x_624_, size_t v_x_625_, size_t v_x_626_, lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___redArg(v_x_624_, v_x_625_, v_x_626_, v_x_627_, v_x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4___boxed(lean_object* v_00_u03b2_630_, lean_object* v_x_631_, lean_object* v_x_632_, lean_object* v_x_633_, lean_object* v_x_634_, lean_object* v_x_635_){
_start:
{
size_t v_x_6541__boxed_636_; size_t v_x_6542__boxed_637_; lean_object* v_res_638_; 
v_x_6541__boxed_636_ = lean_unbox_usize(v_x_632_);
lean_dec(v_x_632_);
v_x_6542__boxed_637_ = lean_unbox_usize(v_x_633_);
lean_dec(v_x_633_);
v_res_638_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4(v_00_u03b2_630_, v_x_631_, v_x_6541__boxed_636_, v_x_6542__boxed_637_, v_x_634_, v_x_635_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_639_, lean_object* v_n_640_, lean_object* v_k_641_, lean_object* v_v_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7___redArg(v_n_640_, v_k_641_, v_v_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_644_, size_t v_depth_645_, lean_object* v_keys_646_, lean_object* v_vals_647_, lean_object* v_heq_648_, lean_object* v_i_649_, lean_object* v_entries_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___redArg(v_depth_645_, v_keys_646_, v_vals_647_, v_i_649_, v_entries_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_652_, lean_object* v_depth_653_, lean_object* v_keys_654_, lean_object* v_vals_655_, lean_object* v_heq_656_, lean_object* v_i_657_, lean_object* v_entries_658_){
_start:
{
size_t v_depth_boxed_659_; lean_object* v_res_660_; 
v_depth_boxed_659_ = lean_unbox_usize(v_depth_653_);
lean_dec(v_depth_653_);
v_res_660_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__8(v_00_u03b2_652_, v_depth_boxed_659_, v_keys_654_, v_vals_655_, v_heq_656_, v_i_657_, v_entries_658_);
lean_dec_ref(v_vals_655_);
lean_dec_ref(v_keys_654_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7_spec__8(lean_object* v_00_u03b2_661_, lean_object* v_x_662_, lean_object* v_x_663_, lean_object* v_x_664_, lean_object* v_x_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2_spec__2_spec__4_spec__7_spec__8___redArg(v_x_662_, v_x_663_, v_x_664_, v_x_665_);
return v___x_666_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1(){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_678_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_679_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__4));
v___x_680_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___closed__3));
v___x_681_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_678_, v___x_679_, v___x_680_, v___x_681_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___boxed(lean_object* v_a_684_){
_start:
{
lean_object* v_res_685_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1();
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0(lean_object* v___x_687_, lean_object* v_00_u03c3s_688_, uint8_t v___x_689_, lean_object* v_u_690_, lean_object* v_hyps_691_, lean_object* v___x_692_, lean_object* v_target_693_, lean_object* v___x_694_, lean_object* v___x_695_, lean_object* v___x_696_, lean_object* v___x_697_, lean_object* v___x_698_, lean_object* v_fst_699_, lean_object* v_H_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v___y_710_; uint8_t v___y_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___y_714_; uint8_t v___y_715_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(v___y_708_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
v___x_712_ = l_Lean_Syntax_getId(v___x_687_);
lean_inc_ref(v_H_700_);
v___x_713_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v___y_710_);
lean_ctor_set(v___x_713_, 2, v_H_700_);
lean_inc_ref(v___x_713_);
lean_inc_ref(v_00_u03c3s_688_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v___x_687_, v_00_u03c3s_688_, v___x_713_, v___x_689_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
if (v___y_715_ == 0)
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v_fst_718_; lean_object* v_snd_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_750_; 
lean_dec(v___y_714_);
v___x_716_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_713_);
lean_inc_ref(v___x_716_);
lean_inc_ref(v_hyps_691_);
lean_inc_ref(v_00_u03c3s_688_);
lean_inc(v_u_690_);
v___x_717_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd(v_u_690_, v_00_u03c3s_688_, v_hyps_691_, v___x_716_);
v_fst_718_ = lean_ctor_get(v___x_717_, 0);
v_snd_719_ = lean_ctor_get(v___x_717_, 1);
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_750_ == 0)
{
v___x_721_ = v___x_717_;
v_isShared_722_ = v_isSharedCheck_750_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_snd_719_);
lean_inc(v_fst_718_);
lean_dec(v___x_717_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_750_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; lean_object* v___y_727_; uint8_t v___y_728_; 
lean_inc_ref(v_hyps_691_);
lean_inc_ref(v_00_u03c3s_688_);
lean_inc(v_u_690_);
v___x_723_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_723_, 0, v_u_690_);
lean_ctor_set(v___x_723_, 1, v_00_u03c3s_688_);
lean_ctor_set(v___x_723_, 2, v_hyps_691_);
lean_ctor_set(v___x_723_, 3, v_H_700_);
v___x_724_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_723_);
v___x_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
v___x_726_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTermEnsuringType(v___x_692_, v___x_725_, v___x_726_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
v___y_727_ = _res.v0;
v___y_728_ = _res.v1;
}
if (v___y_728_ == 0)
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___y_732_; uint8_t v___y_733_; 
lean_inc_ref(v_target_693_);
lean_inc(v_fst_718_);
lean_inc_ref(v_00_u03c3s_688_);
v___x_729_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_729_, 0, v_u_690_);
lean_ctor_set(v___x_729_, 1, v_00_u03c3s_688_);
lean_ctor_set(v___x_729_, 2, v_fst_718_);
lean_ctor_set(v___x_729_, 3, v_target_693_);
v___x_730_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_729_);
v___x_731_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_730_, v___x_731_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
if (v___y_733_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___y_739_; uint8_t v___y_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_744_; 
v___x_734_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__3));
v___x_735_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___closed__0));
v___x_736_ = l_Lean_Name_mkStr6(v___x_694_, v___x_695_, v___x_696_, v___x_697_, v___x_734_, v___x_735_);
v___x_737_ = l_Lean_mkConst(v___x_736_, v___x_698_);
lean_inc(v___y_732_);
v___x_738_ = l_Lean_mkApp8(v___x_737_, v_00_u03c3s_688_, v_hyps_691_, v___x_716_, v_fst_718_, v_target_693_, v_snd_719_, v___y_727_, v___y_732_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(v_fst_699_, v___x_738_, v___y_706_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
lean_dec(v___y_739_);
v___x_741_ = l_Lean_Expr_mvarId_x21(v___y_732_);
lean_dec(v___y_732_);
v___x_742_ = lean_box(0);
if (v_isShared_722_ == 0)
{
lean_ctor_set_tag(v___x_721_, 1);
lean_ctor_set(v___x_721_, 1, v___x_742_);
lean_ctor_set(v___x_721_, 0, v___x_741_);
v___x_744_ = v___x_721_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v___x_742_);
v___x_744_ = v_reuseFailAlloc_747_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_744_, v___y_702_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
}
}
else
{
uint8_t v_tag_748_; 
lean_dec(v___y_727_);
lean_del_object(v___x_721_);
lean_dec(v_snd_719_);
lean_dec(v_fst_718_);
lean_dec_ref(v___x_716_);
lean_dec(v_fst_699_);
lean_dec(v___x_698_);
lean_dec_ref(v___x_697_);
lean_dec_ref(v___x_696_);
lean_dec_ref(v___x_695_);
lean_dec_ref(v___x_694_);
lean_dec_ref(v_target_693_);
lean_dec_ref(v_hyps_691_);
lean_dec_ref(v_00_u03c3s_688_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_732_, v_tag_748_};
return _res;
}
}
else
{
uint8_t v_tag_749_; 
lean_del_object(v___x_721_);
lean_dec(v_snd_719_);
lean_dec(v_fst_718_);
lean_dec_ref(v___x_716_);
lean_dec(v_fst_699_);
lean_dec(v___x_698_);
lean_dec_ref(v___x_697_);
lean_dec_ref(v___x_696_);
lean_dec_ref(v___x_695_);
lean_dec_ref(v___x_694_);
lean_dec_ref(v_target_693_);
lean_dec_ref(v_hyps_691_);
lean_dec(v_u_690_);
lean_dec_ref(v_00_u03c3s_688_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_727_, v_tag_749_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v___x_713_, 3);
lean_dec_ref(v_H_700_);
lean_dec(v_fst_699_);
lean_dec(v___x_698_);
lean_dec_ref(v___x_697_);
lean_dec_ref(v___x_696_);
lean_dec_ref(v___x_695_);
lean_dec_ref(v___x_694_);
lean_dec_ref(v_target_693_);
lean_dec(v___x_692_);
lean_dec_ref(v_hyps_691_);
lean_dec(v_u_690_);
lean_dec_ref(v_00_u03c3s_688_);
struct lean_results_1 _res = {v___y_714_, v___y_715_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___boxed(lean_object** _args){
lean_object* v___x_751_ = _args[0];
lean_object* v_00_u03c3s_752_ = _args[1];
lean_object* v___x_753_ = _args[2];
lean_object* v_u_754_ = _args[3];
lean_object* v_hyps_755_ = _args[4];
lean_object* v___x_756_ = _args[5];
lean_object* v_target_757_ = _args[6];
lean_object* v___x_758_ = _args[7];
lean_object* v___x_759_ = _args[8];
lean_object* v___x_760_ = _args[9];
lean_object* v___x_761_ = _args[10];
lean_object* v___x_762_ = _args[11];
lean_object* v_fst_763_ = _args[12];
lean_object* v_H_764_ = _args[13];
lean_object* v___y_765_ = _args[14];
lean_object* v___y_766_ = _args[15];
lean_object* v___y_767_ = _args[16];
lean_object* v___y_768_ = _args[17];
lean_object* v___y_769_ = _args[18];
lean_object* v___y_770_ = _args[19];
lean_object* v___y_771_ = _args[20];
lean_object* v___y_772_ = _args[21];
lean_object* v___y_773_ = _args[22];
_start:
{
uint8_t v___x_2154__boxed_774_; lean_object* v_res_775_; 
v___x_2154__boxed_774_ = lean_unbox(v___x_753_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0(v___x_751_, v_00_u03c3s_752_, v___x_2154__boxed_774_, v_u_754_, v_hyps_755_, v___x_756_, v_target_757_, v___x_758_, v___x_759_, v___x_760_, v___x_761_, v___x_762_, v_fst_763_, v_H_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
lean_dec(v___y_768_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__1(lean_object* v_ty_x3f_776_, lean_object* v___x_777_, lean_object* v___f_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
if (lean_obj_tag(v_ty_x3f_776_) == 1)
{
lean_object* v_val_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_800_; 
v_val_788_ = lean_ctor_get(v_ty_x3f_776_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v_ty_x3f_776_);
if (v_isSharedCheck_800_ == 0)
{
v___x_790_ = v_ty_x3f_776_;
v_isShared_791_ = v_isSharedCheck_800_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_val_788_);
lean_dec(v_ty_x3f_776_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_800_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 0, v___x_777_);
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_777_);
v___x_793_ = v_reuseFailAlloc_799_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
uint8_t v___x_794_; lean_object* v___y_795_; uint8_t v___y_796_; 
v___x_794_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTerm(v_val_788_, v___x_793_, v___x_794_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
lean_object* v___x_797_; 
lean_inc(v___y_786_);
lean_inc_ref(v___y_785_);
lean_inc(v___y_784_);
lean_inc_ref(v___y_783_);
lean_inc(v___y_782_);
lean_inc_ref(v___y_781_);
lean_inc(v___y_780_);
lean_inc_ref(v___y_779_);
v___x_797_ = lean_apply_10(v___f_778_, v___y_795_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_797_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_797_);
lean_dec_ref(v___x_797_);
return _res;
}
else
{
uint8_t v_tag_798_; 
lean_dec_ref(v___f_778_);
v_tag_798_ = 1;
struct lean_results_1 _res = {v___y_795_, v_tag_798_};
return _res;
}
}
}
}
else
{
lean_object* v___x_801_; uint8_t v___x_802_; lean_object* v___x_803_; lean_object* v___y_804_; uint8_t v___y_805_; 
lean_dec(v_ty_x3f_776_);
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v___x_777_);
v___x_802_ = 0;
v___x_803_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_801_, v___x_802_, v___x_803_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v___x_806_; 
lean_inc(v___y_786_);
lean_inc_ref(v___y_785_);
lean_inc(v___y_784_);
lean_inc_ref(v___y_783_);
lean_inc(v___y_782_);
lean_inc_ref(v___y_781_);
lean_inc(v___y_780_);
lean_inc_ref(v___y_779_);
v___x_806_ = lean_apply_10(v___f_778_, v___y_804_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_806_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_806_);
lean_dec_ref(v___x_806_);
return _res;
}
else
{
uint8_t v_tag_807_; 
lean_dec_ref(v___f_778_);
v_tag_807_ = 1;
struct lean_results_1 _res = {v___y_804_, v_tag_807_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__1___boxed(lean_object* v_ty_x3f_808_, lean_object* v___x_809_, lean_object* v___f_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v_res_820_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__1(v_ty_x3f_808_, v___x_809_, v___f_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMHave(lean_object* v_x_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; 
v___x_841_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2));
v___x_842_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1));
lean_inc(v_x_831_);
v___x_843_ = l_Lean_Syntax_isOfKind(v_x_831_, v___x_842_);
if (v___x_843_ == 0)
{
lean_dec(v_x_831_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v_ty_x3f_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v___x_846_ = lean_unsigned_to_nat(1u);
v___x_847_ = l_Lean_Syntax_getArg(v_x_831_, v___x_846_);
v___x_888_ = lean_unsigned_to_nat(2u);
v___x_889_ = l_Lean_Syntax_getArg(v_x_831_, v___x_888_);
v___x_890_ = l_Lean_Syntax_isNone(v___x_889_);
if (v___x_890_ == 0)
{
uint8_t v___x_891_; 
lean_inc(v___x_889_);
v___x_891_ = l_Lean_Syntax_matchesNull(v___x_889_, v___x_888_);
if (v___x_891_ == 0)
{
lean_dec(v___x_889_);
lean_dec(v___x_847_);
lean_dec(v_x_831_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v_ty_x3f_894_; lean_object* v___x_895_; 
v_ty_x3f_894_ = l_Lean_Syntax_getArg(v___x_889_, v___x_846_);
lean_dec(v___x_889_);
v___x_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_895_, 0, v_ty_x3f_894_);
v_ty_x3f_849_ = v___x_895_;
v___y_850_ = v_a_832_;
v___y_851_ = v_a_833_;
v___y_852_ = v_a_834_;
v___y_853_ = v_a_835_;
v___y_854_ = v_a_836_;
v___y_855_ = v_a_837_;
v___y_856_ = v_a_838_;
v___y_857_ = v_a_839_;
goto v___jp_848_;
}
}
else
{
lean_object* v___x_896_; 
lean_dec(v___x_889_);
v___x_896_ = lean_box(0);
v_ty_x3f_849_ = v___x_896_;
v___y_850_ = v_a_832_;
v___y_851_ = v_a_833_;
v___y_852_ = v_a_834_;
v___y_853_ = v_a_835_;
v___y_854_ = v_a_836_;
v___y_855_ = v_a_837_;
v___y_856_ = v_a_838_;
v___y_857_ = v_a_839_;
goto v___jp_848_;
}
v___jp_848_:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___y_860_; uint8_t v___y_861_; 
v___x_858_ = lean_unsigned_to_nat(4u);
v___x_859_ = l_Lean_Syntax_getArg(v_x_831_, v___x_858_);
lean_dec(v_x_831_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
if (v___y_861_ == 0)
{
lean_object* v_snd_862_; lean_object* v_fst_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_886_; 
v_snd_862_ = lean_ctor_get(v___y_860_, 1);
v_fst_863_ = lean_ctor_get(v___y_860_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v___y_860_);
if (v_isSharedCheck_886_ == 0)
{
v___x_865_ = v___y_860_;
v_isShared_866_ = v_isSharedCheck_886_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_snd_862_);
lean_inc(v_fst_863_);
lean_dec(v___y_860_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_886_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v_u_867_; lean_object* v_00_u03c3s_868_; lean_object* v_hyps_869_; lean_object* v_target_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_877_; 
v_u_867_ = lean_ctor_get(v_snd_862_, 0);
lean_inc_n(v_u_867_, 2);
v_00_u03c3s_868_ = lean_ctor_get(v_snd_862_, 1);
lean_inc_ref(v_00_u03c3s_868_);
v_hyps_869_ = lean_ctor_get(v_snd_862_, 2);
lean_inc_ref(v_hyps_869_);
v_target_870_ = lean_ctor_get(v_snd_862_, 3);
lean_inc_ref(v_target_870_);
lean_dec(v_snd_862_);
v___x_871_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0));
v___x_872_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1));
v___x_873_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2));
v___x_874_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2));
v___x_875_ = lean_box(0);
if (v_isShared_866_ == 0)
{
lean_ctor_set_tag(v___x_865_, 1);
lean_ctor_set(v___x_865_, 1, v___x_875_);
lean_ctor_set(v___x_865_, 0, v_u_867_);
v___x_877_ = v___x_865_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_u_867_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v___x_875_);
v___x_877_ = v_reuseFailAlloc_885_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
lean_object* v___x_878_; lean_object* v___f_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___y_882_; 
v___x_878_ = lean_box(v___x_843_);
lean_inc(v_fst_863_);
lean_inc_ref(v___x_877_);
lean_inc_ref(v_00_u03c3s_868_);
v___f_879_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__0___boxed), 23, 13);
lean_closure_set(v___f_879_, 0, v___x_847_);
lean_closure_set(v___f_879_, 1, v_00_u03c3s_868_);
lean_closure_set(v___f_879_, 2, v___x_878_);
lean_closure_set(v___f_879_, 3, v_u_867_);
lean_closure_set(v___f_879_, 4, v_hyps_869_);
lean_closure_set(v___f_879_, 5, v___x_859_);
lean_closure_set(v___f_879_, 6, v_target_870_);
lean_closure_set(v___f_879_, 7, v___x_871_);
lean_closure_set(v___f_879_, 8, v___x_872_);
lean_closure_set(v___f_879_, 9, v___x_873_);
lean_closure_set(v___f_879_, 10, v___x_841_);
lean_closure_set(v___f_879_, 11, v___x_877_);
lean_closure_set(v___f_879_, 12, v_fst_863_);
v___x_880_ = l_Lean_mkConst(v___x_874_, v___x_877_);
v___x_881_ = l_Lean_Expr_app___override(v___x_880_, v_00_u03c3s_868_);
v___y_882_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___lam__1___boxed), 12, 3);
lean_closure_set(v___y_882_, 0, v_ty_x3f_849_);
lean_closure_set(v___y_882_, 1, v___x_881_);
lean_closure_set(v___y_882_, 2, v___f_879_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(v_fst_863_, v___y_882_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
}
}
}
else
{
uint8_t v_tag_887_; 
lean_dec(v___x_859_);
lean_dec(v_ty_x3f_849_);
lean_dec(v___x_847_);
v_tag_887_ = 1;
struct lean_results_1 _res = {v___y_860_, v_tag_887_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___boxed(lean_object* v_x_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
lean_object* v_res_907_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMHave(v_x_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v_res_907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_907_, 0, _res.v0);
}
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
return v_res_907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1(){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_917_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_918_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__1));
v___x_919_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___closed__1));
v___x_920_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_917_, v___x_918_, v___x_919_, v___x_920_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___boxed(lean_object* v_a_923_){
_start:
{
lean_object* v_res_924_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1();
v_res_924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_924_, 0, _res.v0);
}
return v_res_924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0(lean_object* v___x_926_, lean_object* v_u_927_, lean_object* v___x_928_, lean_object* v___x_929_, lean_object* v_00_u03c3s_930_, uint8_t v___x_931_, lean_object* v_hyps_932_, lean_object* v___x_933_, lean_object* v_target_934_, lean_object* v___x_935_, lean_object* v_fst_936_, lean_object* v_ty_x3f_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
if (lean_obj_tag(v___x_926_) == 1)
{
lean_object* v_val_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_1038_; 
v_val_947_ = lean_ctor_get(v___x_926_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_926_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_949_ = v___x_926_;
v_isShared_950_ = v_isSharedCheck_1038_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_val_947_);
lean_dec(v___x_926_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_1038_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v_focusHyp_951_; lean_object* v_restHyps_952_; lean_object* v_proof_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_1037_; 
v_focusHyp_951_ = lean_ctor_get(v_val_947_, 0);
v_restHyps_952_ = lean_ctor_get(v_val_947_, 1);
v_proof_953_ = lean_ctor_get(v_val_947_, 2);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_val_947_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_955_ = v_val_947_;
v_isShared_956_ = v_isSharedCheck_1037_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_proof_953_);
lean_inc(v_restHyps_952_);
lean_inc(v_focusHyp_951_);
lean_dec(v_val_947_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_1037_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v_H_x27_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_957_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__0));
v___x_958_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__1));
v___x_959_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__2));
v___x_960_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMHave___closed__2));
v___x_961_ = lean_box(0);
lean_inc(v_u_927_);
v___x_962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_962_, 0, v_u_927_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
lean_inc_ref(v___x_962_);
v___x_1017_ = l_Lean_mkConst(v___x_960_, v___x_962_);
lean_inc_ref(v_00_u03c3s_930_);
v___x_1018_ = l_Lean_Expr_app___override(v___x_1017_, v_00_u03c3s_930_);
if (lean_obj_tag(v_ty_x3f_937_) == 1)
{
lean_object* v_val_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1030_; 
v_val_1019_ = lean_ctor_get(v_ty_x3f_937_, 0);
v_isSharedCheck_1030_ = !lean_is_exclusive(v_ty_x3f_937_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1021_ = v_ty_x3f_937_;
v_isShared_1022_ = v_isSharedCheck_1030_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_val_1019_);
lean_dec(v_ty_x3f_937_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1030_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1024_; 
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 0, v___x_1018_);
v___x_1024_ = v___x_1021_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___x_1018_);
v___x_1024_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
uint8_t v___x_1025_; lean_object* v___y_1026_; uint8_t v___y_1027_; 
v___x_1025_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTerm(v_val_1019_, v___x_1024_, v___x_1025_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v___y_1026_ = _res.v0;
v___y_1027_ = _res.v1;
}
if (v___y_1027_ == 0)
{
v_H_x27_964_ = v___y_1026_;
v___y_965_ = v___y_938_;
v___y_966_ = v___y_939_;
v___y_967_ = v___y_940_;
v___y_968_ = v___y_941_;
v___y_969_ = v___y_942_;
v___y_970_ = v___y_943_;
v___y_971_ = v___y_944_;
v___y_972_ = v___y_945_;
goto v___jp_963_;
}
else
{
uint8_t v_tag_1028_; 
lean_dec_ref_known(v___x_962_, 2);
lean_del_object(v___x_955_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_restHyps_952_);
lean_dec_ref(v_focusHyp_951_);
lean_del_object(v___x_949_);
lean_dec(v_fst_936_);
lean_dec_ref(v___x_935_);
lean_dec_ref(v_target_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_hyps_932_);
lean_dec_ref(v_00_u03c3s_930_);
lean_dec(v___x_929_);
lean_dec(v___x_928_);
lean_dec(v_u_927_);
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1026_, v_tag_1028_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1031_; uint8_t v___x_1032_; lean_object* v___x_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; 
lean_dec(v_ty_x3f_937_);
v___x_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1018_);
v___x_1032_ = 0;
v___x_1033_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1031_, v___x_1032_, v___x_1033_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
if (v___y_1035_ == 0)
{
v_H_x27_964_ = v___y_1034_;
v___y_965_ = v___y_938_;
v___y_966_ = v___y_939_;
v___y_967_ = v___y_940_;
v___y_968_ = v___y_941_;
v___y_969_ = v___y_942_;
v___y_970_ = v___y_943_;
v___y_971_ = v___y_944_;
v___y_972_ = v___y_945_;
goto v___jp_963_;
}
else
{
uint8_t v_tag_1036_; 
lean_dec_ref_known(v___x_962_, 2);
lean_del_object(v___x_955_);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_restHyps_952_);
lean_dec_ref(v_focusHyp_951_);
lean_del_object(v___x_949_);
lean_dec(v_fst_936_);
lean_dec_ref(v___x_935_);
lean_dec_ref(v_target_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_hyps_932_);
lean_dec_ref(v_00_u03c3s_930_);
lean_dec(v___x_929_);
lean_dec(v___x_928_);
lean_dec(v_u_927_);
v_tag_1036_ = 1;
struct lean_results_1 _res = {v___y_1034_, v_tag_1036_};
return _res;
}
}
v___jp_963_:
{
lean_object* v___y_973_; uint8_t v___y_974_; lean_object* v___x_976_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__1___redArg(v___y_972_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
lean_inc_ref(v_H_x27_964_);
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 2, v_H_x27_964_);
lean_ctor_set(v___x_955_, 1, v___y_973_);
lean_ctor_set(v___x_955_, 0, v___x_928_);
v___x_976_ = v___x_955_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v___y_973_);
lean_ctor_set(v_reuseFailAlloc_1016_, 2, v_H_x27_964_);
v___x_976_ = v_reuseFailAlloc_1016_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___y_977_; uint8_t v___y_978_; 
lean_inc_ref(v___x_976_);
lean_inc_ref(v_00_u03c3s_930_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_addHypInfo(v___x_929_, v_00_u03c3s_930_, v___x_976_, v___x_931_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
lean_dec(v___y_977_);
v___x_979_ = l_Lean_Elab_Tactic_Do_ProofMode_Hyp_toExpr(v___x_976_);
lean_inc_ref(v_hyps_932_);
lean_inc_ref(v_00_u03c3s_930_);
lean_inc(v_u_927_);
v___x_980_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_980_, 0, v_u_927_);
lean_ctor_set(v___x_980_, 1, v_00_u03c3s_930_);
lean_ctor_set(v___x_980_, 2, v_hyps_932_);
lean_ctor_set(v___x_980_, 3, v_H_x27_964_);
v___x_981_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_980_);
if (v_isShared_950_ == 0)
{
lean_ctor_set(v___x_949_, 0, v___x_981_);
v___x_983_ = v___x_949_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_981_);
v___x_983_ = v_reuseFailAlloc_1015_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
uint8_t v___x_984_; lean_object* v___y_985_; uint8_t v___y_986_; 
v___x_984_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_elabTermEnsuringType(v___x_933_, v___x_983_, v___x_984_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
if (v___y_986_ == 0)
{
lean_object* v___x_987_; lean_object* v_fst_988_; lean_object* v_snd_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1013_; 
lean_inc_ref(v___x_979_);
lean_inc_ref(v_restHyps_952_);
lean_inc_ref(v_00_u03c3s_930_);
lean_inc(v_u_927_);
v___x_987_ = l_Lean_Elab_Tactic_Do_ProofMode_SPred_mkAnd(v_u_927_, v_00_u03c3s_930_, v_restHyps_952_, v___x_979_);
v_fst_988_ = lean_ctor_get(v___x_987_, 0);
v_snd_989_ = lean_ctor_get(v___x_987_, 1);
v_isSharedCheck_1013_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_991_ = v___x_987_;
v_isShared_992_ = v_isSharedCheck_1013_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_snd_989_);
lean_inc(v_fst_988_);
lean_dec(v___x_987_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1013_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___y_996_; uint8_t v___y_997_; 
lean_inc_ref(v_target_934_);
lean_inc(v_fst_988_);
lean_inc_ref(v_00_u03c3s_930_);
v___x_993_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_993_, 0, v_u_927_);
lean_ctor_set(v___x_993_, 1, v_00_u03c3s_930_);
lean_ctor_set(v___x_993_, 2, v_fst_988_);
lean_ctor_set(v___x_993_, 3, v_target_934_);
v___x_994_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_toExpr(v___x_993_);
v___x_995_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_994_, v___x_995_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
if (v___y_997_ == 0)
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___y_1004_; uint8_t v___y_1005_; lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_998_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__3));
v___x_999_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___closed__0));
v___x_1000_ = l_Lean_Name_mkStr6(v___x_957_, v___x_958_, v___x_959_, v___x_935_, v___x_998_, v___x_999_);
v___x_1001_ = l_Lean_mkConst(v___x_1000_, v___x_962_);
v___x_1002_ = l_Lean_mkApp10(v___x_1001_, v_00_u03c3s_930_, v_restHyps_952_, v_focusHyp_951_, v___x_979_, v_hyps_932_, v_fst_988_, v_target_934_, v_proof_953_, v_snd_989_, v___y_985_);
lean_inc(v___y_996_);
v___x_1003_ = l_Lean_Expr_app___override(v___x_1002_, v___y_996_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__2___redArg(v_fst_936_, v___x_1003_, v___y_970_);
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
lean_dec(v___y_1004_);
v___x_1006_ = l_Lean_Expr_mvarId_x21(v___y_996_);
lean_dec(v___y_996_);
if (v_isShared_992_ == 0)
{
lean_ctor_set_tag(v___x_991_, 1);
lean_ctor_set(v___x_991_, 1, v___x_961_);
lean_ctor_set(v___x_991_, 0, v___x_1006_);
v___x_1008_ = v___x_991_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v___x_961_);
v___x_1008_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_1008_, v___y_966_, v___y_969_, v___y_970_, v___y_971_, v___y_972_);
}
}
else
{
uint8_t v_tag_1012_; 
lean_del_object(v___x_991_);
lean_dec(v_snd_989_);
lean_dec(v_fst_988_);
lean_dec(v___y_985_);
lean_dec_ref(v___x_979_);
lean_dec_ref_known(v___x_962_, 2);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_restHyps_952_);
lean_dec_ref(v_focusHyp_951_);
lean_dec(v_fst_936_);
lean_dec_ref(v___x_935_);
lean_dec_ref(v_target_934_);
lean_dec_ref(v_hyps_932_);
lean_dec_ref(v_00_u03c3s_930_);
v_tag_1012_ = 1;
struct lean_results_1 _res = {v___y_996_, v_tag_1012_};
return _res;
}
}
}
else
{
uint8_t v_tag_1014_; 
lean_dec_ref(v___x_979_);
lean_dec_ref_known(v___x_962_, 2);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_restHyps_952_);
lean_dec_ref(v_focusHyp_951_);
lean_dec(v_fst_936_);
lean_dec_ref(v___x_935_);
lean_dec_ref(v_target_934_);
lean_dec_ref(v_hyps_932_);
lean_dec_ref(v_00_u03c3s_930_);
lean_dec(v_u_927_);
v_tag_1014_ = 1;
struct lean_results_1 _res = {v___y_985_, v_tag_1014_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_976_);
lean_dec_ref(v_H_x27_964_);
lean_dec_ref_known(v___x_962_, 2);
lean_dec_ref(v_proof_953_);
lean_dec_ref(v_restHyps_952_);
lean_dec_ref(v_focusHyp_951_);
lean_del_object(v___x_949_);
lean_dec(v_fst_936_);
lean_dec_ref(v___x_935_);
lean_dec_ref(v_target_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_hyps_932_);
lean_dec_ref(v_00_u03c3s_930_);
lean_dec(v_u_927_);
struct lean_results_1 _res = {v___y_977_, v___y_978_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
lean_dec(v_ty_x3f_937_);
lean_dec(v_fst_936_);
lean_dec_ref(v___x_935_);
lean_dec_ref(v_target_934_);
lean_dec(v___x_933_);
lean_dec_ref(v_hyps_932_);
lean_dec_ref(v_00_u03c3s_930_);
lean_dec(v___x_928_);
lean_dec(v_u_927_);
lean_dec(v___x_926_);
v___x_1039_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6, &l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__6);
v___x_1040_ = l_Lean_MessageData_ofSyntax(v___x_929_);
v___x_1041_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1039_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8, &l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8_once, _init_l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___lam__0___closed__8);
v___x_1043_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1041_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__3___redArg(v___x_1043_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___boxed(lean_object** _args){
lean_object* v___x_1046_ = _args[0];
lean_object* v_u_1047_ = _args[1];
lean_object* v___x_1048_ = _args[2];
lean_object* v___x_1049_ = _args[3];
lean_object* v_00_u03c3s_1050_ = _args[4];
lean_object* v___x_1051_ = _args[5];
lean_object* v_hyps_1052_ = _args[6];
lean_object* v___x_1053_ = _args[7];
lean_object* v_target_1054_ = _args[8];
lean_object* v___x_1055_ = _args[9];
lean_object* v_fst_1056_ = _args[10];
lean_object* v_ty_x3f_1057_ = _args[11];
lean_object* v___y_1058_ = _args[12];
lean_object* v___y_1059_ = _args[13];
lean_object* v___y_1060_ = _args[14];
lean_object* v___y_1061_ = _args[15];
lean_object* v___y_1062_ = _args[16];
lean_object* v___y_1063_ = _args[17];
lean_object* v___y_1064_ = _args[18];
lean_object* v___y_1065_ = _args[19];
lean_object* v___y_1066_ = _args[20];
_start:
{
uint8_t v___x_2642__boxed_1067_; lean_object* v_res_1068_; 
v___x_2642__boxed_1067_ = lean_unbox(v___x_1051_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0(v___x_1046_, v_u_1047_, v___x_1048_, v___x_1049_, v_00_u03c3s_1050_, v___x_2642__boxed_1067_, v_hyps_1052_, v___x_1053_, v_target_1054_, v___x_1055_, v_fst_1056_, v_ty_x3f_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec_ref(v___y_1062_);
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace(lean_object* v_x_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; uint8_t v___x_1087_; 
v___x_1085_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMDup___closed__2));
v___x_1086_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1));
lean_inc(v_x_1075_);
v___x_1087_ = l_Lean_Syntax_isOfKind(v_x_1075_, v___x_1086_);
if (v___x_1087_ == 0)
{
lean_dec(v_x_1075_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v_ty_x3f_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1090_ = lean_unsigned_to_nat(1u);
v___x_1091_ = l_Lean_Syntax_getArg(v_x_1075_, v___x_1090_);
v___x_1119_ = lean_unsigned_to_nat(2u);
v___x_1120_ = l_Lean_Syntax_getArg(v_x_1075_, v___x_1119_);
v___x_1121_ = l_Lean_Syntax_isNone(v___x_1120_);
if (v___x_1121_ == 0)
{
uint8_t v___x_1122_; 
lean_inc(v___x_1120_);
v___x_1122_ = l_Lean_Syntax_matchesNull(v___x_1120_, v___x_1119_);
if (v___x_1122_ == 0)
{
lean_dec(v___x_1120_);
lean_dec(v___x_1091_);
lean_dec(v_x_1075_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__0___redArg();
}
else
{
lean_object* v_ty_x3f_1125_; lean_object* v___x_1126_; 
v_ty_x3f_1125_ = l_Lean_Syntax_getArg(v___x_1120_, v___x_1090_);
lean_dec(v___x_1120_);
v___x_1126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1126_, 0, v_ty_x3f_1125_);
v_ty_x3f_1093_ = v___x_1126_;
v___y_1094_ = v_a_1076_;
v___y_1095_ = v_a_1077_;
v___y_1096_ = v_a_1078_;
v___y_1097_ = v_a_1079_;
v___y_1098_ = v_a_1080_;
v___y_1099_ = v_a_1081_;
v___y_1100_ = v_a_1082_;
v___y_1101_ = v_a_1083_;
goto v___jp_1092_;
}
}
else
{
lean_object* v___x_1127_; 
lean_dec(v___x_1120_);
v___x_1127_ = lean_box(0);
v_ty_x3f_1093_ = v___x_1127_;
v___y_1094_ = v_a_1076_;
v___y_1095_ = v_a_1077_;
v___y_1096_ = v_a_1078_;
v___y_1097_ = v_a_1079_;
v___y_1098_ = v_a_1080_;
v___y_1099_ = v_a_1081_;
v___y_1100_ = v_a_1082_;
v___y_1101_ = v_a_1083_;
goto v___jp_1092_;
}
v___jp_1092_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___y_1104_; uint8_t v___y_1105_; 
v___x_1102_ = lean_unsigned_to_nat(4u);
v___x_1103_ = l_Lean_Syntax_getArg(v_x_1075_, v___x_1102_);
lean_dec(v_x_1075_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_ensureMGoal(v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
if (v___y_1105_ == 0)
{
lean_object* v_snd_1106_; lean_object* v_fst_1107_; lean_object* v_u_1108_; lean_object* v_00_u03c3s_1109_; lean_object* v_hyps_1110_; lean_object* v_target_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___y_1115_; 
v_snd_1106_ = lean_ctor_get(v___y_1104_, 1);
lean_inc(v_snd_1106_);
v_fst_1107_ = lean_ctor_get(v___y_1104_, 0);
lean_inc_n(v_fst_1107_, 2);
lean_dec(v___y_1104_);
v_u_1108_ = lean_ctor_get(v_snd_1106_, 0);
lean_inc(v_u_1108_);
v_00_u03c3s_1109_ = lean_ctor_get(v_snd_1106_, 1);
lean_inc_ref(v_00_u03c3s_1109_);
v_hyps_1110_ = lean_ctor_get(v_snd_1106_, 2);
lean_inc_ref(v_hyps_1110_);
v_target_1111_ = lean_ctor_get(v_snd_1106_, 3);
lean_inc_ref(v_target_1111_);
v___x_1112_ = l_Lean_Syntax_getId(v___x_1091_);
v___x_1113_ = l_Lean_Elab_Tactic_Do_ProofMode_MGoal_focusHyp(v_snd_1106_, v___x_1112_);
v___x_1114_ = lean_box(v___x_1087_);
v___y_1115_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___lam__0___boxed), 21, 12);
lean_closure_set(v___y_1115_, 0, v___x_1113_);
lean_closure_set(v___y_1115_, 1, v_u_1108_);
lean_closure_set(v___y_1115_, 2, v___x_1112_);
lean_closure_set(v___y_1115_, 3, v___x_1091_);
lean_closure_set(v___y_1115_, 4, v_00_u03c3s_1109_);
lean_closure_set(v___y_1115_, 5, v___x_1114_);
lean_closure_set(v___y_1115_, 6, v_hyps_1110_);
lean_closure_set(v___y_1115_, 7, v___x_1103_);
lean_closure_set(v___y_1115_, 8, v_target_1111_);
lean_closure_set(v___y_1115_, 9, v___x_1085_);
lean_closure_set(v___y_1115_, 10, v_fst_1107_);
lean_closure_set(v___y_1115_, 11, v_ty_x3f_1093_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_ProofMode_elabMDup_spec__4___redArg(v_fst_1107_, v___y_1115_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
}
else
{
uint8_t v_tag_1118_; 
lean_dec(v___x_1103_);
lean_dec(v_ty_x3f_1093_);
lean_dec(v___x_1091_);
v_tag_1118_ = 1;
struct lean_results_1 _res = {v___y_1104_, v_tag_1118_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___boxed(lean_object* v_x_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace(v_x_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec_ref(v_a_1133_);
lean_dec(v_a_1132_);
lean_dec_ref(v_a_1131_);
lean_dec(v_a_1130_);
lean_dec_ref(v_a_1129_);
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1(){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1148_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1149_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___closed__1));
v___x_1150_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___closed__1));
v___x_1151_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_ProofMode_elabMReplace___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1148_, v___x_1149_, v___x_1150_, v___x_1151_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___boxed(lean_object* v_a_1154_){
_start:
{
lean_object* v_res_1155_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1();
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
return v_res_1155_;
}
}
lean_object* runtime_initialize_Std_Tactic_Do_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Have(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Tactic_Do_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMDup___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMDup__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMHave___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMHave__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Do_ProofMode_Have_0__Lean_Elab_Tactic_Do_ProofMode_elabMReplace___regBuiltin_Lean_Elab_Tactic_Do_ProofMode_elabMReplace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_ProofMode_Have(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Tactic_Do_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_ElabTerm(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_ProofMode_Have(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Tactic_Do_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Do_ProofMode_Focus(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_ElabTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_ProofMode_Have(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_ProofMode_Have(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_ProofMode_Have(builtin);
}
#ifdef __cplusplus
}
#endif
