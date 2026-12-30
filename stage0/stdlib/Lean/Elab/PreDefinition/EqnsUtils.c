// Lean compiler output
// Module: Lean.Elab.PreDefinition.EqnsUtils
// Imports: public import Lean.Meta.Basic import Lean.Meta.Tactic.Split import Lean.Meta.Tactic.Refl import Lean.Meta.Tactic.Delta import Lean.Meta.Tactic.SplitIf import Lean.Meta.Tactic.Contradiction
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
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
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_delta_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpIfTarget(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Split_simpMatchTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_contradictionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Meta_smartUnfolding;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_simpMatch_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_simpMatch_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_simpIf_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_simpIf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Eqns_tryURefl_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Eqns_tryURefl_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Eqns_tryURefl___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryURefl___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Eqns_tryURefl___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Eqns_tryURefl___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__1_value;
static const lean_string_object l_Lean_Elab_Eqns_tryURefl___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Eqns_tryURefl___lam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Elab_Eqns_tryURefl___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__3_value;
static const lean_string_object l_Lean_Elab_Eqns_tryURefl___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "not definitionally equal"};
static const lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Eqns_tryURefl___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_tryURefl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Eqns_tryURefl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Eqns_tryURefl___closed__0;
static lean_once_cell_t l_Lean_Elab_Eqns_tryURefl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Eqns_tryURefl___closed__1;
static lean_once_cell_t l_Lean_Elab_Eqns_tryURefl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Eqns_tryURefl___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_tryURefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryURefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Eqns_deltaLHS___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "deltaLHS"};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 64, 102, 150, 180, 16, 252, 96)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__1_value;
static const lean_string_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "equality expected"};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__2_value)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__3_value)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__4_value)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__5_value;
static const lean_string_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "failed to delta reduce lhs"};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__6_value)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__7_value)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__8_value)}};
static const lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_deltaLHS___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_deltaLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_deltaLHS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Eqns_tryContradiction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(16) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_Eqns_tryContradiction___closed__0 = (const lean_object*)&l_Lean_Elab_Eqns_tryContradiction___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_tryContradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryContradiction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_simpMatch_x3f(lean_object* v_mvarId_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___y_7_; uint8_t v___y_8_; 
lean_inc(v_mvarId_1_);
{
struct lean_results_1 _res = l_Lean_Meta_Split_simpMatchTarget(v_mvarId_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
if (v___y_8_ == 0)
{
uint8_t v___x_9_; 
v___x_9_ = l_Lean_instBEqMVarId_beq(v_mvarId_1_, v___y_7_);
lean_dec(v_mvarId_1_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; uint8_t v_tag_11_; 
v___x_10_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_10_, 0, v___y_7_);
v_tag_11_ = 0;
struct lean_results_1 _res = {v___x_10_, v_tag_11_};
return _res;
}
else
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec(v___y_7_);
v___x_12_ = lean_box(0);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
}
else
{
uint8_t v_tag_14_; 
lean_dec(v_mvarId_1_);
v_tag_14_ = 1;
struct lean_results_1 _res = {v___y_7_, v_tag_14_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_simpMatch_x3f___boxed(lean_object* v_mvarId_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpMatch_x3f(v_mvarId_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
v_res_21_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_21_, 0, _res.v0);
}
lean_dec(v_a_19_);
lean_dec_ref(v_a_18_);
lean_dec(v_a_17_);
lean_dec_ref(v_a_16_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_simpIf_x3f(lean_object* v_mvarId_22_, uint8_t v_useNewSemantics_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
uint8_t v___x_29_; lean_object* v___y_30_; uint8_t v___y_31_; 
v___x_29_ = 1;
lean_inc(v_mvarId_22_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfTarget(v_mvarId_22_, v___x_29_, v_useNewSemantics_23_, v_a_24_, v_a_25_, v_a_26_, v_a_27_);
v___y_30_ = _res.v0;
v___y_31_ = _res.v1;
}
if (v___y_31_ == 0)
{
uint8_t v___x_32_; 
v___x_32_ = l_Lean_instBEqMVarId_beq(v_mvarId_22_, v___y_30_);
lean_dec(v_mvarId_22_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; uint8_t v_tag_34_; 
v___x_33_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_33_, 0, v___y_30_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
else
{
lean_object* v___x_35_; uint8_t v_tag_36_; 
lean_dec(v___y_30_);
v___x_35_ = lean_box(0);
v_tag_36_ = 0;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
else
{
uint8_t v_tag_37_; 
lean_dec(v_mvarId_22_);
v_tag_37_ = 1;
struct lean_results_1 _res = {v___y_30_, v_tag_37_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_simpIf_x3f___boxed(lean_object* v_mvarId_38_, lean_object* v_useNewSemantics_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
uint8_t v_useNewSemantics_boxed_45_; lean_object* v_res_46_; 
v_useNewSemantics_boxed_45_ = lean_unbox(v_useNewSemantics_39_);
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_simpIf_x3f(v_mvarId_38_, v_useNewSemantics_boxed_45_, v_a_40_, v_a_41_, v_a_42_, v_a_43_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg(lean_object* v_e_47_, lean_object* v___y_48_){
_start:
{
uint8_t v___x_50_; 
v___x_50_ = l_Lean_Expr_hasMVar(v_e_47_);
if (v___x_50_ == 0)
{
uint8_t v_tag_51_; 
v_tag_51_ = 0;
struct lean_results_1 _res = {v_e_47_, v_tag_51_};
return _res;
}
else
{
lean_object* v___x_52_; lean_object* v_mctx_53_; lean_object* v___x_54_; lean_object* v_fst_55_; lean_object* v_snd_56_; lean_object* v___x_57_; lean_object* v_cache_58_; lean_object* v_zetaDeltaFVarIds_59_; lean_object* v_postponed_60_; lean_object* v_diag_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_70_; 
v___x_52_ = lean_st_ref_get(v___y_48_);
v_mctx_53_ = lean_ctor_get(v___x_52_, 0);
lean_inc_ref(v_mctx_53_);
lean_dec(v___x_52_);
v___x_54_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_47_, v_mctx_53_);
v_fst_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc(v_fst_55_);
v_snd_56_ = lean_ctor_get(v___x_54_, 1);
lean_inc(v_snd_56_);
lean_dec_ref(v___x_54_);
v___x_57_ = lean_st_ref_take(v___y_48_);
v_cache_58_ = lean_ctor_get(v___x_57_, 1);
v_zetaDeltaFVarIds_59_ = lean_ctor_get(v___x_57_, 2);
v_postponed_60_ = lean_ctor_get(v___x_57_, 3);
v_diag_61_ = lean_ctor_get(v___x_57_, 4);
v_isSharedCheck_70_ = !lean_is_exclusive(v___x_57_);
if (v_isSharedCheck_70_ == 0)
{
lean_object* v_unused_71_; 
v_unused_71_ = lean_ctor_get(v___x_57_, 0);
lean_dec(v_unused_71_);
v___x_63_ = v___x_57_;
v_isShared_64_ = v_isSharedCheck_70_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_diag_61_);
lean_inc(v_postponed_60_);
lean_inc(v_zetaDeltaFVarIds_59_);
lean_inc(v_cache_58_);
lean_dec(v___x_57_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_70_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_66_; 
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 0, v_snd_56_);
v___x_66_ = v___x_63_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v_snd_56_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v_cache_58_);
lean_ctor_set(v_reuseFailAlloc_69_, 2, v_zetaDeltaFVarIds_59_);
lean_ctor_set(v_reuseFailAlloc_69_, 3, v_postponed_60_);
lean_ctor_set(v_reuseFailAlloc_69_, 4, v_diag_61_);
v___x_66_ = v_reuseFailAlloc_69_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
lean_object* v___x_67_; uint8_t v_tag_68_; 
v___x_67_ = lean_st_ref_put(v___y_48_, v___x_66_);
v_tag_68_ = 0;
struct lean_results_1 _res = {v_fst_55_, v_tag_68_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg___boxed(lean_object* v_e_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg(v_e_72_, v___y_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v___y_73_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0(lean_object* v_e_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg(v_e_76_, v___y_78_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___boxed(lean_object* v_e_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0(v_e_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Eqns_tryURefl_spec__4(lean_object* v_opts_91_, lean_object* v_opt_92_){
_start:
{
lean_object* v_name_93_; lean_object* v_defValue_94_; lean_object* v_map_95_; lean_object* v___x_96_; 
v_name_93_ = lean_ctor_get(v_opt_92_, 0);
v_defValue_94_ = lean_ctor_get(v_opt_92_, 1);
v_map_95_ = lean_ctor_get(v_opts_91_, 0);
v___x_96_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_95_, v_name_93_);
if (!lean_is_scalar(v___x_96_))
{
lean_object* v_val_97_; 
v_val_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_val_97_);
lean_dec_ref_known(v___x_96_, 1);
if (lean_obj_tag(v_val_97_) == 3)
{
lean_object* v_v_98_; 
v_v_98_ = lean_ctor_get(v_val_97_, 0);
lean_inc(v_v_98_);
lean_dec_ref_known(v_val_97_, 1);
return v_v_98_;
}
else
{
lean_dec(v_val_97_);
lean_inc(v_defValue_94_);
return v_defValue_94_;
}
}
else
{
lean_inc(v_defValue_94_);
return v_defValue_94_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Eqns_tryURefl_spec__4___boxed(lean_object* v_opts_99_, lean_object* v_opt_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l_Lean_Option_get___at___00Lean_Elab_Eqns_tryURefl_spec__4(v_opts_99_, v_opt_100_);
lean_dec_ref(v_opt_100_);
lean_dec_ref(v_opts_99_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(lean_object* v_mvarId_102_, lean_object* v_x_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
lean_object* v___y_109_; uint8_t v___y_110_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_102_, v_x_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
v___y_109_ = _res.v0;
v___y_110_ = _res.v1;
}
if (v___y_110_ == 0)
{
uint8_t v_tag_111_; 
v_tag_111_ = 0;
struct lean_results_1 _res = {v___y_109_, v_tag_111_};
return _res;
}
else
{
uint8_t v_tag_112_; 
v_tag_112_ = 1;
struct lean_results_1 _res = {v___y_109_, v_tag_112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg___boxed(lean_object* v_mvarId_113_, lean_object* v_x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(v_mvarId_113_, v_x_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v___y_118_);
lean_dec_ref(v___y_117_);
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5(lean_object* v_00_u03b1_121_, lean_object* v_mvarId_122_, lean_object* v_x_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(v_mvarId_122_, v_x_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___boxed(lean_object* v_00_u03b1_131_, lean_object* v_mvarId_132_, lean_object* v_x_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v_res_139_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5(v_00_u03b1_131_, v_mvarId_132_, v_x_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_);
v_res_139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_139_, 0, _res.v0);
}
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
return v_res_139_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Eqns_tryURefl___lam__0(lean_object* v_declName_140_, lean_object* v_x_141_){
_start:
{
uint8_t v___x_142_; 
v___x_142_ = lean_name_eq(v_x_141_, v_declName_140_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryURefl___lam__0___boxed(lean_object* v_declName_143_, lean_object* v_x_144_){
_start:
{
uint8_t v_res_145_; lean_object* v_r_146_; 
v_res_145_ = l_Lean_Elab_Eqns_tryURefl___lam__0(v_declName_143_, v_x_144_);
lean_dec(v_x_144_);
lean_dec(v_declName_143_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1_spec__1(lean_object* v_a_147_, lean_object* v_as_148_, size_t v_i_149_, size_t v_stop_150_){
_start:
{
uint8_t v___x_151_; 
v___x_151_ = lean_usize_dec_eq(v_i_149_, v_stop_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_uget_borrowed(v_as_148_, v_i_149_);
v___x_153_ = lean_name_eq(v_a_147_, v___x_152_);
if (v___x_153_ == 0)
{
size_t v___x_154_; size_t v___x_155_; 
v___x_154_ = ((size_t)1ULL);
v___x_155_ = lean_usize_add(v_i_149_, v___x_154_);
v_i_149_ = v___x_155_;
goto _start;
}
else
{
return v___x_153_;
}
}
else
{
uint8_t v___x_157_; 
v___x_157_ = 0;
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1_spec__1___boxed(lean_object* v_a_158_, lean_object* v_as_159_, lean_object* v_i_160_, lean_object* v_stop_161_){
_start:
{
size_t v_i_boxed_162_; size_t v_stop_boxed_163_; uint8_t v_res_164_; lean_object* v_r_165_; 
v_i_boxed_162_ = lean_unbox_usize(v_i_160_);
lean_dec(v_i_160_);
v_stop_boxed_163_ = lean_unbox_usize(v_stop_161_);
lean_dec(v_stop_161_);
v_res_164_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1_spec__1(v_a_158_, v_as_159_, v_i_boxed_162_, v_stop_boxed_163_);
lean_dec_ref(v_as_159_);
lean_dec(v_a_158_);
v_r_165_ = lean_box(v_res_164_);
return v_r_165_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1(lean_object* v_as_166_, lean_object* v_a_167_){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_168_ = lean_unsigned_to_nat(0u);
v___x_169_ = lean_array_get_size(v_as_166_);
v___x_170_ = lean_nat_dec_lt(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
return v___x_170_;
}
else
{
size_t v___x_171_; size_t v___x_172_; uint8_t v___x_173_; 
v___x_171_ = ((size_t)0ULL);
v___x_172_ = lean_usize_of_nat(v___x_169_);
v___x_173_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1_spec__1(v_a_167_, v_as_166_, v___x_171_, v___x_172_);
return v___x_173_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1___boxed(lean_object* v_as_174_, lean_object* v_a_175_){
_start:
{
uint8_t v_res_176_; lean_object* v_r_177_; 
v_res_176_ = l_Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1(v_as_174_, v_a_175_);
lean_dec(v_a_175_);
lean_dec_ref(v_as_174_);
v_r_177_ = lean_box(v_res_176_);
return v_r_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11_spec__12___redArg(lean_object* v_x_178_, lean_object* v_x_179_, lean_object* v_x_180_, lean_object* v_x_181_){
_start:
{
lean_object* v_ks_182_; lean_object* v_vs_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_207_; 
v_ks_182_ = lean_ctor_get(v_x_178_, 0);
v_vs_183_ = lean_ctor_get(v_x_178_, 1);
v_isSharedCheck_207_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_207_ == 0)
{
v___x_185_ = v_x_178_;
v_isShared_186_ = v_isSharedCheck_207_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_vs_183_);
lean_inc(v_ks_182_);
lean_dec(v_x_178_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_207_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_array_get_size(v_ks_182_);
v___x_188_ = lean_nat_dec_lt(v_x_179_, v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_192_; 
lean_dec(v_x_179_);
v___x_189_ = lean_array_push(v_ks_182_, v_x_180_);
v___x_190_ = lean_array_push(v_vs_183_, v_x_181_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 1, v___x_190_);
lean_ctor_set(v___x_185_, 0, v___x_189_);
v___x_192_ = v___x_185_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v___x_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
else
{
lean_object* v_k_x27_194_; uint8_t v___x_195_; 
v_k_x27_194_ = lean_array_fget_borrowed(v_ks_182_, v_x_179_);
v___x_195_ = l_Lean_instBEqMVarId_beq(v_x_180_, v_k_x27_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_197_; 
if (v_isShared_186_ == 0)
{
v___x_197_ = v___x_185_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_ks_182_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v_vs_183_);
v___x_197_ = v_reuseFailAlloc_201_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = lean_unsigned_to_nat(1u);
v___x_199_ = lean_nat_add(v_x_179_, v___x_198_);
lean_dec(v_x_179_);
v_x_178_ = v___x_197_;
v_x_179_ = v___x_199_;
goto _start;
}
}
else
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_202_ = lean_array_fset(v_ks_182_, v_x_179_, v_x_180_);
v___x_203_ = lean_array_fset(v_vs_183_, v_x_179_, v_x_181_);
lean_dec(v_x_179_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 1, v___x_203_);
lean_ctor_set(v___x_185_, 0, v___x_202_);
v___x_205_ = v___x_185_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11___redArg(lean_object* v_n_208_, lean_object* v_k_209_, lean_object* v_v_210_){
_start:
{
lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_211_ = lean_unsigned_to_nat(0u);
v___x_212_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11_spec__12___redArg(v_n_208_, v___x_211_, v_k_209_, v_v_210_);
return v___x_212_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(lean_object* v_x_214_, size_t v_x_215_, size_t v_x_216_, lean_object* v_x_217_, lean_object* v_x_218_){
_start:
{
if (lean_ptr_tag(v_x_214_) == 0)
{
lean_object* v_es_219_; size_t v___x_220_; size_t v___x_221_; lean_object* v_j_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v_es_219_ = lean_ctor_get(v_x_214_, 0);
v___x_220_ = ((size_t)31ULL);
v___x_221_ = lean_usize_land(v_x_215_, v___x_220_);
v_j_222_ = lean_usize_to_nat(v___x_221_);
v___x_223_ = lean_array_get_size(v_es_219_);
v___x_224_ = lean_nat_dec_lt(v_j_222_, v___x_223_);
if (v___x_224_ == 0)
{
lean_dec(v_j_222_);
lean_dec(v_x_218_);
lean_dec(v_x_217_);
return v_x_214_;
}
else
{
lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_264_; 
lean_inc_ref(v_es_219_);
v_isSharedCheck_264_ = !lean_is_exclusive(v_x_214_);
if (v_isSharedCheck_264_ == 0)
{
lean_object* v_unused_265_; 
v_unused_265_ = lean_ctor_get(v_x_214_, 0);
lean_dec(v_unused_265_);
v___x_226_ = v_x_214_;
v_isShared_227_ = v_isSharedCheck_264_;
goto v_resetjp_225_;
}
else
{
lean_dec(v_x_214_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_264_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v_xs_228_; lean_object* v_v_229_; lean_object* v___x_230_; lean_object* v_xs_x27_231_; lean_object* v___y_233_; 
v_xs_228_ = lean_ensure_exclusive_array(v_es_219_);
v_v_229_ = lean_array_fget_borrowed(v_xs_228_, v_j_222_);
v___x_230_ = lean_box(0);
v_xs_x27_231_ = lean_array_fset_exclusive_no_dec(v_xs_228_, v_j_222_, v___x_230_);
switch(lean_obj_tag(v_v_229_))
{
case 0:
{
lean_object* v_key_238_; lean_object* v_val_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_249_; 
v_key_238_ = lean_ctor_get(v_v_229_, 0);
v_val_239_ = lean_ctor_get(v_v_229_, 1);
v_isSharedCheck_249_ = !lean_is_exclusive(v_v_229_);
if (v_isSharedCheck_249_ == 0)
{
v___x_241_ = v_v_229_;
v_isShared_242_ = v_isSharedCheck_249_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_val_239_);
lean_inc(v_key_238_);
lean_dec(v_v_229_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_249_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
uint8_t v___x_243_; 
v___x_243_ = l_Lean_instBEqMVarId_beq(v_x_217_, v_key_238_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; lean_object* v___x_245_; 
lean_del_object(v___x_241_);
v___x_244_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_238_, v_val_239_, v_x_217_, v_x_218_);
v___x_245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
v___y_233_ = v___x_245_;
goto v___jp_232_;
}
else
{
lean_object* v___x_247_; 
lean_dec(v_val_239_);
lean_dec(v_key_238_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v_x_218_);
lean_ctor_set(v___x_241_, 0, v_x_217_);
v___x_247_ = v___x_241_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v_x_217_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_x_218_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
v___y_233_ = v___x_247_;
goto v___jp_232_;
}
}
}
}
case 1:
{
lean_object* v_node_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_262_; 
v_node_250_ = lean_ctor_get(v_v_229_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v_v_229_);
if (v_isSharedCheck_262_ == 0)
{
v___x_252_ = v_v_229_;
v_isShared_253_ = v_isSharedCheck_262_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_node_250_);
lean_dec(v_v_229_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_262_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; size_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_260_; 
v___x_254_ = ((size_t)5ULL);
v___x_255_ = lean_usize_shift_right(v_x_215_, v___x_254_);
v___x_256_ = ((size_t)1ULL);
v___x_257_ = lean_usize_add(v_x_216_, v___x_256_);
v___x_258_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(v_node_250_, v___x_255_, v___x_257_, v_x_217_, v_x_218_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 0, v___x_258_);
v___x_260_ = v___x_252_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_258_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
v___y_233_ = v___x_260_;
goto v___jp_232_;
}
}
}
case 2:
{
lean_object* v___x_263_; 
v___x_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_263_, 0, v_x_217_);
lean_ctor_set(v___x_263_, 1, v_x_218_);
v___y_233_ = v___x_263_;
goto v___jp_232_;
}
default: LEAN_UNREACHABLE();
}
v___jp_232_:
{
lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_234_ = lean_array_fset(v_xs_x27_231_, v_j_222_, v___y_233_);
lean_dec(v_j_222_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 0, v___x_234_);
v___x_236_ = v___x_226_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_234_);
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
else
{
lean_object* v_ks_266_; lean_object* v_vs_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_285_; 
v_ks_266_ = lean_ctor_get(v_x_214_, 0);
v_vs_267_ = lean_ctor_get(v_x_214_, 1);
v_isSharedCheck_285_ = !lean_is_exclusive(v_x_214_);
if (v_isSharedCheck_285_ == 0)
{
v___x_269_ = v_x_214_;
v_isShared_270_ = v_isSharedCheck_285_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_vs_267_);
lean_inc(v_ks_266_);
lean_dec(v_x_214_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_285_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_272_; 
if (v_isShared_270_ == 0)
{
v___x_272_ = v___x_269_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v_ks_266_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_vs_267_);
v___x_272_ = v_reuseFailAlloc_284_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
lean_object* v_newNode_273_; size_t v___x_274_; uint8_t v___x_275_; 
v_newNode_273_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11___redArg(v___x_272_, v_x_217_, v_x_218_);
v___x_274_ = ((size_t)7ULL);
v___x_275_ = lean_usize_dec_le(v___x_274_, v_x_216_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_276_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_273_);
v___x_277_ = lean_unsigned_to_nat(4u);
v___x_278_ = lean_nat_dec_lt(v___x_276_, v___x_277_);
lean_dec(v___x_276_);
if (v___x_278_ == 0)
{
lean_object* v_ks_279_; lean_object* v_vs_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v_ks_279_ = lean_ctor_get(v_newNode_273_, 0);
lean_inc_ref(v_ks_279_);
v_vs_280_ = lean_ctor_get(v_newNode_273_, 1);
lean_inc_ref(v_vs_280_);
lean_dec_ref(v_newNode_273_);
v___x_281_ = lean_unsigned_to_nat(0u);
v___x_282_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___closed__0);
v___x_283_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg(v_x_216_, v_ks_279_, v_vs_280_, v___x_281_, v___x_282_);
lean_dec_ref(v_vs_280_);
lean_dec_ref(v_ks_279_);
return v___x_283_;
}
else
{
return v_newNode_273_;
}
}
else
{
return v_newNode_273_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg(size_t v_depth_286_, lean_object* v_keys_287_, lean_object* v_vals_288_, lean_object* v_i_289_, lean_object* v_entries_290_){
_start:
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_array_get_size(v_keys_287_);
v___x_292_ = lean_nat_dec_lt(v_i_289_, v___x_291_);
if (v___x_292_ == 0)
{
lean_dec(v_i_289_);
return v_entries_290_;
}
else
{
lean_object* v_k_293_; lean_object* v_v_294_; uint64_t v___x_295_; size_t v_h_296_; size_t v___x_297_; lean_object* v___x_298_; size_t v___x_299_; size_t v___x_300_; size_t v___x_301_; size_t v_h_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v_k_293_ = lean_array_fget_borrowed(v_keys_287_, v_i_289_);
v_v_294_ = lean_array_fget_borrowed(v_vals_288_, v_i_289_);
v___x_295_ = l_Lean_instHashableMVarId_hash(v_k_293_);
v_h_296_ = lean_uint64_to_usize(v___x_295_);
v___x_297_ = ((size_t)5ULL);
v___x_298_ = lean_unsigned_to_nat(1u);
v___x_299_ = ((size_t)1ULL);
v___x_300_ = lean_usize_sub(v_depth_286_, v___x_299_);
v___x_301_ = lean_usize_mul(v___x_297_, v___x_300_);
v_h_302_ = lean_usize_shift_right(v_h_296_, v___x_301_);
v___x_303_ = lean_nat_add(v_i_289_, v___x_298_);
lean_dec(v_i_289_);
lean_inc(v_v_294_);
lean_inc(v_k_293_);
v___x_304_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(v_entries_290_, v_h_302_, v_depth_286_, v_k_293_, v_v_294_);
v_i_289_ = v___x_303_;
v_entries_290_ = v___x_304_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg___boxed(lean_object* v_depth_306_, lean_object* v_keys_307_, lean_object* v_vals_308_, lean_object* v_i_309_, lean_object* v_entries_310_){
_start:
{
size_t v_depth_boxed_311_; lean_object* v_res_312_; 
v_depth_boxed_311_ = lean_unbox_usize(v_depth_306_);
lean_dec(v_depth_306_);
v_res_312_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg(v_depth_boxed_311_, v_keys_307_, v_vals_308_, v_i_309_, v_entries_310_);
lean_dec_ref(v_vals_308_);
lean_dec_ref(v_keys_307_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_x_313_, lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v_x_316_, lean_object* v_x_317_){
_start:
{
size_t v_x_5450__boxed_318_; size_t v_x_5451__boxed_319_; lean_object* v_res_320_; 
v_x_5450__boxed_318_ = lean_unbox_usize(v_x_314_);
lean_dec(v_x_314_);
v_x_5451__boxed_319_ = lean_unbox_usize(v_x_315_);
lean_dec(v_x_315_);
v_res_320_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(v_x_313_, v_x_5450__boxed_318_, v_x_5451__boxed_319_, v_x_316_, v_x_317_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3___redArg(lean_object* v_x_321_, lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
uint64_t v___x_324_; size_t v___x_325_; size_t v___x_326_; lean_object* v___x_327_; 
v___x_324_ = l_Lean_instHashableMVarId_hash(v_x_322_);
v___x_325_ = lean_uint64_to_usize(v___x_324_);
v___x_326_ = ((size_t)1ULL);
v___x_327_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(v_x_321_, v___x_325_, v___x_326_, v_x_322_, v_x_323_);
return v___x_327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg(lean_object* v_mvarId_328_, lean_object* v_val_329_, lean_object* v___y_330_){
_start:
{
lean_object* v___x_332_; lean_object* v_mctx_333_; lean_object* v_cache_334_; lean_object* v_zetaDeltaFVarIds_335_; lean_object* v_postponed_336_; lean_object* v_diag_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_366_; 
v___x_332_ = lean_st_ref_take(v___y_330_);
v_mctx_333_ = lean_ctor_get(v___x_332_, 0);
v_cache_334_ = lean_ctor_get(v___x_332_, 1);
v_zetaDeltaFVarIds_335_ = lean_ctor_get(v___x_332_, 2);
v_postponed_336_ = lean_ctor_get(v___x_332_, 3);
v_diag_337_ = lean_ctor_get(v___x_332_, 4);
v_isSharedCheck_366_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_366_ == 0)
{
v___x_339_ = v___x_332_;
v_isShared_340_ = v_isSharedCheck_366_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_diag_337_);
lean_inc(v_postponed_336_);
lean_inc(v_zetaDeltaFVarIds_335_);
lean_inc(v_cache_334_);
lean_inc(v_mctx_333_);
lean_dec(v___x_332_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_366_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v_depth_341_; lean_object* v_levelAssignDepth_342_; lean_object* v_lmvarCounter_343_; lean_object* v_mvarCounter_344_; lean_object* v_lDecls_345_; lean_object* v_decls_346_; lean_object* v_userNames_347_; lean_object* v_lAssignment_348_; lean_object* v_eAssignment_349_; lean_object* v_dAssignment_350_; lean_object* v_instanceTypedMVars_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_365_; 
v_depth_341_ = lean_ctor_get(v_mctx_333_, 0);
v_levelAssignDepth_342_ = lean_ctor_get(v_mctx_333_, 1);
v_lmvarCounter_343_ = lean_ctor_get(v_mctx_333_, 2);
v_mvarCounter_344_ = lean_ctor_get(v_mctx_333_, 3);
v_lDecls_345_ = lean_ctor_get(v_mctx_333_, 4);
v_decls_346_ = lean_ctor_get(v_mctx_333_, 5);
v_userNames_347_ = lean_ctor_get(v_mctx_333_, 6);
v_lAssignment_348_ = lean_ctor_get(v_mctx_333_, 7);
v_eAssignment_349_ = lean_ctor_get(v_mctx_333_, 8);
v_dAssignment_350_ = lean_ctor_get(v_mctx_333_, 9);
v_instanceTypedMVars_351_ = lean_ctor_get(v_mctx_333_, 10);
v_isSharedCheck_365_ = !lean_is_exclusive(v_mctx_333_);
if (v_isSharedCheck_365_ == 0)
{
v___x_353_ = v_mctx_333_;
v_isShared_354_ = v_isSharedCheck_365_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_instanceTypedMVars_351_);
lean_inc(v_dAssignment_350_);
lean_inc(v_eAssignment_349_);
lean_inc(v_lAssignment_348_);
lean_inc(v_userNames_347_);
lean_inc(v_decls_346_);
lean_inc(v_lDecls_345_);
lean_inc(v_mvarCounter_344_);
lean_inc(v_lmvarCounter_343_);
lean_inc(v_levelAssignDepth_342_);
lean_inc(v_depth_341_);
lean_dec(v_mctx_333_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_365_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_355_ = lean_box(0);
v___x_356_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3___redArg(v_eAssignment_349_, v_mvarId_328_, v_val_329_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 8, v___x_356_);
v___x_358_ = v___x_353_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_depth_341_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_levelAssignDepth_342_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v_lmvarCounter_343_);
lean_ctor_set(v_reuseFailAlloc_364_, 3, v_mvarCounter_344_);
lean_ctor_set(v_reuseFailAlloc_364_, 4, v_lDecls_345_);
lean_ctor_set(v_reuseFailAlloc_364_, 5, v_decls_346_);
lean_ctor_set(v_reuseFailAlloc_364_, 6, v_userNames_347_);
lean_ctor_set(v_reuseFailAlloc_364_, 7, v_lAssignment_348_);
lean_ctor_set(v_reuseFailAlloc_364_, 8, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_364_, 9, v_dAssignment_350_);
lean_ctor_set(v_reuseFailAlloc_364_, 10, v_instanceTypedMVars_351_);
v___x_358_ = v_reuseFailAlloc_364_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_360_; 
if (v_isShared_340_ == 0)
{
lean_ctor_set(v___x_339_, 0, v___x_358_);
v___x_360_ = v___x_339_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_cache_334_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_zetaDeltaFVarIds_335_);
lean_ctor_set(v_reuseFailAlloc_363_, 3, v_postponed_336_);
lean_ctor_set(v_reuseFailAlloc_363_, 4, v_diag_337_);
v___x_360_ = v_reuseFailAlloc_363_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
lean_object* v___x_361_; uint8_t v_tag_362_; 
v___x_361_ = lean_st_ref_put(v___y_330_, v___x_360_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_355_, v_tag_362_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg___boxed(lean_object* v_mvarId_367_, lean_object* v_val_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg(v_mvarId_367_, v_val_368_, v___y_369_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec(v___y_369_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3_spec__5(lean_object* v_msgData_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v___x_378_; lean_object* v_env_379_; uint8_t v___x_380_; lean_object* v_env_381_; lean_object* v___x_382_; lean_object* v_toCold_383_; lean_object* v_mctx_384_; lean_object* v_lctx_385_; lean_object* v_options_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v_tag_389_; 
v___x_378_ = lean_st_ref_get(v___y_376_);
v_env_379_ = lean_ctor_get(v___x_378_, 0);
lean_inc_ref(v_env_379_);
lean_dec(v___x_378_);
v___x_380_ = 0;
v_env_381_ = l_Lean_Environment_setRecordingDeps(v_env_379_, v___x_380_);
v___x_382_ = lean_st_ref_get(v___y_374_);
v_toCold_383_ = lean_ctor_get(v___y_375_, 0);
v_mctx_384_ = lean_ctor_get(v___x_382_, 0);
lean_inc_ref(v_mctx_384_);
lean_dec(v___x_382_);
v_lctx_385_ = lean_ctor_get(v___y_373_, 2);
v_options_386_ = lean_ctor_get(v_toCold_383_, 2);
lean_inc_ref(v_options_386_);
lean_inc_ref(v_lctx_385_);
v___x_387_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_387_, 0, v_env_381_);
lean_ctor_set(v___x_387_, 1, v_mctx_384_);
lean_ctor_set(v___x_387_, 2, v_lctx_385_);
lean_ctor_set(v___x_387_, 3, v_options_386_);
v___x_388_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v_msgData_372_);
v_tag_389_ = 0;
struct lean_results_1 _res = {v___x_388_, v_tag_389_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3_spec__5___boxed(lean_object* v_msgData_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3_spec__5(v_msgData_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg(lean_object* v_msg_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v_ref_403_; lean_object* v___y_404_; uint8_t v___y_405_; lean_object* v___x_406_; uint8_t v_tag_407_; 
v_ref_403_ = lean_ctor_get(v___y_400_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3_spec__5(v_msg_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
v___y_404_ = _res.v0;
v___y_405_ = _res.v1;
}
lean_inc(v_ref_403_);
v___x_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_406_, 0, v_ref_403_);
lean_ctor_set(v___x_406_, 1, v___y_404_);
v_tag_407_ = 1;
struct lean_results_1 _res = {v___x_406_, v_tag_407_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg___boxed(lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg(v_msg_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
return v_res_414_;
}
}
static lean_object* _init_l_Lean_Elab_Eqns_tryURefl___lam__1___closed__5(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = ((lean_object*)(l_Lean_Elab_Eqns_tryURefl___lam__1___closed__4));
v___x_424_ = l_Lean_stringToMessageData(v___x_423_);
return v___x_424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_tryURefl___lam__1(lean_object* v_mvarId_425_, lean_object* v_declNames_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v___y_436_; uint8_t v___y_437_; 
lean_inc(v_mvarId_425_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_425_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
if (v___y_437_ == 0)
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = l_Lean_Expr_cleanupAnnotations(v___y_436_);
lean_dec(v___y_436_);
v___x_439_ = l_Lean_Expr_isApp(v___x_438_);
if (v___x_439_ == 0)
{
lean_dec_ref(v___x_438_);
goto v___jp_432_;
}
else
{
lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = l_Lean_Expr_appFnCleanup___redArg(v___x_438_);
v___x_441_ = l_Lean_Expr_isApp(v___x_440_);
if (v___x_441_ == 0)
{
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
goto v___jp_432_;
}
else
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = l_Lean_Expr_appFnCleanup___redArg(v___x_440_);
v___x_443_ = l_Lean_Expr_isApp(v___x_442_);
if (v___x_443_ == 0)
{
lean_dec_ref(v___x_442_);
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
goto v___jp_432_;
}
else
{
lean_object* v___x_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_444_ = l_Lean_Expr_appFnCleanup___redArg(v___x_442_);
v___x_445_ = ((lean_object*)(l_Lean_Elab_Eqns_tryURefl___lam__1___closed__1));
v___x_446_ = l_Lean_Expr_isConstOf(v___x_444_, v___x_445_);
if (v___x_446_ == 0)
{
lean_dec_ref(v___x_444_);
lean_dec_ref(v___x_442_);
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
goto v___jp_432_;
}
else
{
lean_object* v_arg_447_; lean_object* v_arg_448_; lean_object* v_arg_449_; lean_object* v___y_450_; uint8_t v___y_451_; lean_object* v___y_452_; uint8_t v___y_453_; lean_object* v___x_459_; 
v_arg_447_ = lean_ctor_get(v___x_438_, 1);
lean_inc_ref(v_arg_447_);
lean_dec_ref(v___x_438_);
v_arg_448_ = lean_ctor_get(v___x_440_, 1);
lean_inc_ref(v_arg_448_);
lean_dec_ref(v___x_440_);
v_arg_449_ = lean_ctor_get(v___x_442_, 1);
lean_inc_ref(v_arg_449_);
lean_dec_ref(v___x_442_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg(v_arg_448_, v___y_428_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Eqns_tryURefl_spec__0___redArg(v_arg_447_, v___y_428_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
v___x_459_ = l_Lean_Expr_getAppFn(v___y_450_);
if (lean_ptr_tag(v___x_459_) == 4)
{
lean_object* v_declName_460_; uint8_t v___x_461_; 
v_declName_460_ = lean_ctor_get(v___x_459_, 0);
lean_inc(v_declName_460_);
lean_dec_ref_known(v___x_459_, 2);
v___x_461_ = l_Array_contains___at___00Lean_Elab_Eqns_tryURefl_spec__1(v_declNames_426_, v_declName_460_);
if (v___x_461_ == 0)
{
lean_dec(v_declName_460_);
lean_dec(v___y_452_);
lean_dec(v___y_450_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
goto v___jp_454_;
}
else
{
uint8_t v___x_462_; 
v___x_462_ = l_Lean_Expr_isAppOf(v___y_452_, v_declName_460_);
if (v___x_462_ == 0)
{
lean_dec(v_declName_460_);
lean_dec(v___y_452_);
lean_dec(v___y_450_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
goto v___jp_454_;
}
else
{
lean_object* v___f_463_; uint8_t v___x_464_; lean_object* v___y_465_; uint8_t v___y_466_; 
v___f_463_ = lean_alloc_closure((void*)(l_Lean_Elab_Eqns_tryURefl___lam__0___boxed), 2, 1);
lean_closure_set(v___f_463_, 0, v_declName_460_);
v___x_464_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_delta_x3f(v___y_450_, v___f_463_, v___x_464_, v___y_429_, v___y_430_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
if (lean_obj_tag(v___y_465_) == 1)
{
lean_object* v_val_467_; lean_object* v___y_469_; lean_object* v___y_476_; uint8_t v___y_477_; 
v_val_467_ = lean_ctor_get(v___y_465_, 0);
lean_inc(v_val_467_);
lean_dec_ref_known(v___y_465_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_450_, v___y_452_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
uint8_t v___x_478_; 
v___x_478_ = lean_unbox(v___y_476_);
lean_dec(v___y_476_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; 
lean_dec(v_val_467_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
lean_dec(v_mvarId_425_);
v___x_479_ = lean_obj_once(&l_Lean_Elab_Eqns_tryURefl___lam__1___closed__5, &l_Lean_Elab_Eqns_tryURefl___lam__1___closed__5_once, _init_l_Lean_Elab_Eqns_tryURefl___lam__1___closed__5);
return l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg(v___x_479_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
else
{
v___y_469_ = v___y_428_;
goto v___jp_468_;
}
}
else
{
uint8_t v_tag_482_; 
lean_dec(v_val_467_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
lean_dec(v_mvarId_425_);
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_482_};
return _res;
}
v___jp_468_:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_470_ = ((lean_object*)(l_Lean_Elab_Eqns_tryURefl___lam__1___closed__3));
v___x_471_ = l_Lean_Expr_constLevels_x21(v___x_444_);
lean_dec_ref(v___x_444_);
v___x_472_ = l_Lean_mkConst(v___x_470_, v___x_471_);
v___x_473_ = l_Lean_mkAppB(v___x_472_, v_arg_449_, v_val_467_);
return l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg(v_mvarId_425_, v___x_473_, v___y_469_);
}
}
else
{
lean_dec(v___y_465_);
lean_dec(v___y_452_);
lean_dec(v___y_450_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
return l_Lean_MVarId_refl(v_mvarId_425_, v___x_446_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
}
else
{
uint8_t v_tag_485_; 
lean_dec(v___y_452_);
lean_dec(v___y_450_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
lean_dec(v_mvarId_425_);
v_tag_485_ = 1;
struct lean_results_1 _res = {v___y_465_, v_tag_485_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_459_);
lean_dec(v___y_452_);
lean_dec(v___y_450_);
lean_dec_ref(v_arg_449_);
lean_dec_ref(v___x_444_);
return l_Lean_MVarId_refl(v_mvarId_425_, v___x_446_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
v___jp_454_:
{
lean_object* v___y_455_; uint8_t v___y_456_; 
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_mvarId_425_, v___x_446_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
lean_object* v___x_457_; uint8_t v_tag_458_; 
lean_dec(v___y_455_);
v___x_457_ = lean_box(0);
v_tag_458_ = 0;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_455_, v___y_456_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_488_; 
lean_dec(v_mvarId_425_);
v_tag_488_ = 1;
struct lean_results_1 _res = {v___y_436_, v_tag_488_};
return _res;
}
v___jp_432_:
{
uint8_t v___x_433_; 
v___x_433_ = 1;
return l_Lean_MVarId_refl(v_mvarId_425_, v___x_433_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryURefl___lam__1___boxed(lean_object* v_mvarId_489_, lean_object* v_declNames_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
lean_object* v_res_496_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl___lam__1(v_mvarId_489_, v_declNames_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v_res_496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_496_, 0, _res.v0);
}
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec(v___y_492_);
lean_dec_ref(v___y_491_);
lean_dec_ref(v_declNames_490_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9(lean_object* v_o_500_, lean_object* v_k_501_, uint8_t v_v_502_){
_start:
{
lean_object* v_map_503_; uint8_t v_hasTrace_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_518_; 
v_map_503_ = lean_ctor_get(v_o_500_, 0);
v_hasTrace_504_ = lean_ctor_get_uint8(v_o_500_, sizeof(void*)*1);
v_isSharedCheck_518_ = !lean_is_exclusive(v_o_500_);
if (v_isSharedCheck_518_ == 0)
{
v___x_506_ = v_o_500_;
v_isShared_507_ = v_isSharedCheck_518_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_map_503_);
lean_dec(v_o_500_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_518_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_508_, 0, v_v_502_);
lean_inc(v_k_501_);
v___x_509_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_501_, v___x_508_, v_map_503_);
if (v_hasTrace_504_ == 0)
{
lean_object* v___x_510_; uint8_t v___x_511_; lean_object* v___x_513_; 
v___x_510_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___closed__1));
v___x_511_ = l_Lean_Name_isPrefixOf(v___x_510_, v_k_501_);
lean_dec(v_k_501_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 0, v___x_509_);
v___x_513_ = v___x_506_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v___x_509_);
v___x_513_ = v_reuseFailAlloc_514_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_ctor_set_uint8(v___x_513_, sizeof(void*)*1, v___x_511_);
return v___x_513_;
}
}
else
{
lean_object* v___x_516_; 
lean_dec(v_k_501_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 0, v___x_509_);
v___x_516_ = v___x_506_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_509_);
lean_ctor_set_uint8(v_reuseFailAlloc_517_, sizeof(void*)*1, v_hasTrace_504_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9___boxed(lean_object* v_o_519_, lean_object* v_k_520_, lean_object* v_v_521_){
_start:
{
uint8_t v_v_boxed_522_; lean_object* v_res_523_; 
v_v_boxed_522_ = lean_unbox(v_v_521_);
v_res_523_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9(v_o_519_, v_k_520_, v_v_boxed_522_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6(lean_object* v_opts_524_, lean_object* v_opt_525_, uint8_t v_val_526_){
_start:
{
lean_object* v_name_527_; lean_object* v___x_528_; 
v_name_527_ = lean_ctor_get(v_opt_525_, 0);
lean_inc(v_name_527_);
lean_dec_ref(v_opt_525_);
v___x_528_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6_spec__9(v_opts_524_, v_name_527_, v_val_526_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6___boxed(lean_object* v_opts_529_, lean_object* v_opt_530_, lean_object* v_val_531_){
_start:
{
uint8_t v_val_boxed_532_; lean_object* v_res_533_; 
v_val_boxed_532_ = lean_unbox(v_val_531_);
v_res_533_ = l_Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6(v_opts_529_, v_opt_530_, v_val_boxed_532_);
return v_res_533_;
}
}
static lean_object* _init_l_Lean_Elab_Eqns_tryURefl___closed__0(void){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_534_;
}
}
static lean_object* _init_l_Lean_Elab_Eqns_tryURefl___closed__1(void){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_535_ = lean_obj_once(&l_Lean_Elab_Eqns_tryURefl___closed__0, &l_Lean_Elab_Eqns_tryURefl___closed__0_once, _init_l_Lean_Elab_Eqns_tryURefl___closed__0);
v___x_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
return v___x_536_;
}
}
static lean_object* _init_l_Lean_Elab_Eqns_tryURefl___closed__2(void){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = lean_obj_once(&l_Lean_Elab_Eqns_tryURefl___closed__1, &l_Lean_Elab_Eqns_tryURefl___closed__1_once, _init_l_Lean_Elab_Eqns_tryURefl___closed__1);
v___x_538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_538_, 0, v___x_537_);
lean_ctor_set(v___x_538_, 1, v___x_537_);
return v___x_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_tryURefl(lean_object* v_mvarId_539_, lean_object* v_declNames_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_toCold_546_; lean_object* v_currRecDepth_547_; lean_object* v_ref_548_; uint8_t v_suppressElabErrors_549_; uint8_t v_checkDeprecated_550_; uint8_t v_isRecordingDeps_551_; lean_object* v_fileName_552_; lean_object* v_fileMap_553_; lean_object* v_options_554_; lean_object* v_currNamespace_555_; lean_object* v_openDecls_556_; lean_object* v_initHeartbeats_557_; lean_object* v_maxHeartbeats_558_; lean_object* v_quotContext_559_; lean_object* v_currMacroScope_560_; lean_object* v_cancelTk_x3f_561_; lean_object* v_inheritedTraceOptions_562_; lean_object* v___f_563_; lean_object* v___y_565_; uint16_t v___y_566_; lean_object* v_fileName_567_; lean_object* v_fileMap_568_; lean_object* v_currNamespace_569_; lean_object* v_openDecls_570_; lean_object* v_initHeartbeats_571_; lean_object* v_maxHeartbeats_572_; lean_object* v_quotContext_573_; lean_object* v_currMacroScope_574_; lean_object* v_cancelTk_x3f_575_; lean_object* v_inheritedTraceOptions_576_; lean_object* v_currRecDepth_577_; lean_object* v_ref_578_; uint8_t v_suppressElabErrors_579_; uint8_t v_checkDeprecated_580_; uint8_t v_isRecordingDeps_581_; lean_object* v___y_582_; lean_object* v___y_599_; uint8_t v___y_600_; uint16_t v___y_601_; lean_object* v___y_624_; 
v_toCold_546_ = lean_ctor_get(v_a_543_, 0);
v_currRecDepth_547_ = lean_ctor_get(v_a_543_, 1);
v_ref_548_ = lean_ctor_get(v_a_543_, 2);
v_suppressElabErrors_549_ = lean_ctor_get_uint8(v_a_543_, sizeof(void*)*3 + 2);
v_checkDeprecated_550_ = lean_ctor_get_uint8(v_a_543_, sizeof(void*)*3 + 3);
v_isRecordingDeps_551_ = lean_ctor_get_uint8(v_a_543_, sizeof(void*)*3 + 4);
v_fileName_552_ = lean_ctor_get(v_toCold_546_, 0);
v_fileMap_553_ = lean_ctor_get(v_toCold_546_, 1);
v_options_554_ = lean_ctor_get(v_toCold_546_, 2);
v_currNamespace_555_ = lean_ctor_get(v_toCold_546_, 4);
v_openDecls_556_ = lean_ctor_get(v_toCold_546_, 5);
v_initHeartbeats_557_ = lean_ctor_get(v_toCold_546_, 6);
v_maxHeartbeats_558_ = lean_ctor_get(v_toCold_546_, 7);
v_quotContext_559_ = lean_ctor_get(v_toCold_546_, 8);
v_currMacroScope_560_ = lean_ctor_get(v_toCold_546_, 9);
v_cancelTk_x3f_561_ = lean_ctor_get(v_toCold_546_, 10);
v_inheritedTraceOptions_562_ = lean_ctor_get(v_toCold_546_, 11);
lean_inc(v_mvarId_539_);
v___f_563_ = lean_alloc_closure((void*)(l_Lean_Elab_Eqns_tryURefl___lam__1___boxed), 7, 2);
lean_closure_set(v___f_563_, 0, v_mvarId_539_);
lean_closure_set(v___f_563_, 1, v_declNames_540_);
if (v_isRecordingDeps_551_ == 0)
{
lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_635_ = l_Lean_Meta_smartUnfolding;
lean_inc_ref(v_options_554_);
v___x_636_ = l_Lean_Option_set___at___00Lean_Elab_Eqns_tryURefl_spec__6(v_options_554_, v___x_635_, v_isRecordingDeps_551_);
v___y_624_ = v___x_636_;
goto v___jp_623_;
}
else
{
lean_object* v___x_637_; 
lean_inc_ref(v_options_554_);
v___x_637_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_554_);
v___y_624_ = v___x_637_;
goto v___jp_623_;
}
v___jp_564_:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___y_587_; uint8_t v___y_588_; 
v___x_583_ = l_Lean_maxRecDepth;
v___x_584_ = l_Lean_Option_get___at___00Lean_Elab_Eqns_tryURefl_spec__4(v___y_565_, v___x_583_);
v___x_585_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_585_, 0, v_fileName_567_);
lean_ctor_set(v___x_585_, 1, v_fileMap_568_);
lean_ctor_set(v___x_585_, 2, v___y_565_);
lean_ctor_set(v___x_585_, 3, v___x_584_);
lean_ctor_set(v___x_585_, 4, v_currNamespace_569_);
lean_ctor_set(v___x_585_, 5, v_openDecls_570_);
lean_ctor_set(v___x_585_, 6, v_initHeartbeats_571_);
lean_ctor_set(v___x_585_, 7, v_maxHeartbeats_572_);
lean_ctor_set(v___x_585_, 8, v_quotContext_573_);
lean_ctor_set(v___x_585_, 9, v_currMacroScope_574_);
lean_ctor_set(v___x_585_, 10, v_cancelTk_x3f_575_);
lean_ctor_set(v___x_585_, 11, v_inheritedTraceOptions_576_);
lean_inc(v_ref_578_);
lean_inc(v_currRecDepth_577_);
v___x_586_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v_currRecDepth_577_);
lean_ctor_set(v___x_586_, 2, v_ref_578_);
lean_ctor_set_uint16(v___x_586_, sizeof(void*)*3, v___y_566_);
lean_ctor_set_uint8(v___x_586_, sizeof(void*)*3 + 2, v_suppressElabErrors_579_);
lean_ctor_set_uint8(v___x_586_, sizeof(void*)*3 + 3, v_checkDeprecated_580_);
lean_ctor_set_uint8(v___x_586_, sizeof(void*)*3 + 4, v_isRecordingDeps_581_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(v_mvarId_539_, v___f_563_, v_a_541_, v_a_542_, v___x_586_, v___y_582_);
v___y_587_ = _res.v0;
v___y_588_ = _res.v1;
}
lean_dec_ref_known(v___x_586_, 3);
if (v___y_588_ == 0)
{
uint8_t v___x_589_; uint8_t v_tag_590_; lean_object* v___x_591_; 
lean_dec(v___y_587_);
v___x_589_ = 1;
v_tag_590_ = 0;
v___x_591_ = lean_box(v___x_589_);
struct lean_results_1 _res = {v___x_591_, v_tag_590_};
return _res;
}
else
{
uint8_t v___x_592_; 
v___x_592_ = l_Lean_Exception_isInterrupt(v___y_587_);
if (v___x_592_ == 0)
{
uint8_t v___x_593_; 
lean_inc(v___y_587_);
v___x_593_ = l_Lean_Exception_isRuntime(v___y_587_);
if (v___x_593_ == 0)
{
uint8_t v_tag_594_; lean_object* v___x_595_; 
lean_dec(v___y_587_);
v_tag_594_ = 0;
v___x_595_ = lean_box(v___x_593_);
struct lean_results_1 _res = {v___x_595_, v_tag_594_};
return _res;
}
else
{
uint8_t v_tag_596_; 
v_tag_596_ = 1;
struct lean_results_1 _res = {v___y_587_, v_tag_596_};
return _res;
}
}
else
{
uint8_t v_tag_597_; 
v_tag_597_ = 1;
struct lean_results_1 _res = {v___y_587_, v_tag_597_};
return _res;
}
}
}
v___jp_598_:
{
lean_object* v___x_602_; lean_object* v_env_603_; lean_object* v_nextMacroScope_604_; lean_object* v_ngen_605_; lean_object* v_auxDeclNGen_606_; lean_object* v_traceState_607_; lean_object* v_recordedDeps_608_; lean_object* v_messages_609_; lean_object* v_infoState_610_; lean_object* v_snapshotTasks_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_621_; 
v___x_602_ = lean_st_ref_take(v_a_544_);
v_env_603_ = lean_ctor_get(v___x_602_, 0);
v_nextMacroScope_604_ = lean_ctor_get(v___x_602_, 1);
v_ngen_605_ = lean_ctor_get(v___x_602_, 2);
v_auxDeclNGen_606_ = lean_ctor_get(v___x_602_, 3);
v_traceState_607_ = lean_ctor_get(v___x_602_, 4);
v_recordedDeps_608_ = lean_ctor_get(v___x_602_, 6);
v_messages_609_ = lean_ctor_get(v___x_602_, 7);
v_infoState_610_ = lean_ctor_get(v___x_602_, 8);
v_snapshotTasks_611_ = lean_ctor_get(v___x_602_, 9);
v_isSharedCheck_621_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_621_ == 0)
{
lean_object* v_unused_622_; 
v_unused_622_ = lean_ctor_get(v___x_602_, 5);
lean_dec(v_unused_622_);
v___x_613_ = v___x_602_;
v_isShared_614_ = v_isSharedCheck_621_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_snapshotTasks_611_);
lean_inc(v_infoState_610_);
lean_inc(v_messages_609_);
lean_inc(v_recordedDeps_608_);
lean_inc(v_traceState_607_);
lean_inc(v_auxDeclNGen_606_);
lean_inc(v_ngen_605_);
lean_inc(v_nextMacroScope_604_);
lean_inc(v_env_603_);
lean_dec(v___x_602_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_621_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_618_; 
v___x_615_ = l_Lean_Kernel_enableDiag(v_env_603_, v___y_600_);
v___x_616_ = lean_obj_once(&l_Lean_Elab_Eqns_tryURefl___closed__2, &l_Lean_Elab_Eqns_tryURefl___closed__2_once, _init_l_Lean_Elab_Eqns_tryURefl___closed__2);
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 5, v___x_616_);
lean_ctor_set(v___x_613_, 0, v___x_615_);
v___x_618_ = v___x_613_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_nextMacroScope_604_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v_ngen_605_);
lean_ctor_set(v_reuseFailAlloc_620_, 3, v_auxDeclNGen_606_);
lean_ctor_set(v_reuseFailAlloc_620_, 4, v_traceState_607_);
lean_ctor_set(v_reuseFailAlloc_620_, 5, v___x_616_);
lean_ctor_set(v_reuseFailAlloc_620_, 6, v_recordedDeps_608_);
lean_ctor_set(v_reuseFailAlloc_620_, 7, v_messages_609_);
lean_ctor_set(v_reuseFailAlloc_620_, 8, v_infoState_610_);
lean_ctor_set(v_reuseFailAlloc_620_, 9, v_snapshotTasks_611_);
v___x_618_ = v_reuseFailAlloc_620_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
lean_object* v___x_619_; 
v___x_619_ = lean_st_ref_put(v_a_544_, v___x_618_);
lean_inc_ref(v_inheritedTraceOptions_562_);
lean_inc(v_cancelTk_x3f_561_);
lean_inc(v_currMacroScope_560_);
lean_inc(v_quotContext_559_);
lean_inc(v_maxHeartbeats_558_);
lean_inc(v_initHeartbeats_557_);
lean_inc(v_openDecls_556_);
lean_inc(v_currNamespace_555_);
lean_inc_ref(v_fileMap_553_);
lean_inc_ref(v_fileName_552_);
v___y_565_ = v___y_599_;
v___y_566_ = v___y_601_;
v_fileName_567_ = v_fileName_552_;
v_fileMap_568_ = v_fileMap_553_;
v_currNamespace_569_ = v_currNamespace_555_;
v_openDecls_570_ = v_openDecls_556_;
v_initHeartbeats_571_ = v_initHeartbeats_557_;
v_maxHeartbeats_572_ = v_maxHeartbeats_558_;
v_quotContext_573_ = v_quotContext_559_;
v_currMacroScope_574_ = v_currMacroScope_560_;
v_cancelTk_x3f_575_ = v_cancelTk_x3f_561_;
v_inheritedTraceOptions_576_ = v_inheritedTraceOptions_562_;
v_currRecDepth_577_ = v_currRecDepth_547_;
v_ref_578_ = v_ref_548_;
v_suppressElabErrors_579_ = v_suppressElabErrors_549_;
v_checkDeprecated_580_ = v_checkDeprecated_550_;
v_isRecordingDeps_581_ = v_isRecordingDeps_551_;
v___y_582_ = v_a_544_;
goto v___jp_564_;
}
}
}
v___jp_623_:
{
uint16_t v___x_625_; lean_object* v___x_626_; lean_object* v_env_627_; uint8_t v___x_628_; uint16_t v___x_629_; uint16_t v___x_630_; uint16_t v___x_631_; uint8_t v___x_632_; 
v___x_625_ = l_Lean_OptionFlags_ofOptions(v___y_624_);
v___x_626_ = lean_st_ref_get(v_a_544_);
v_env_627_ = lean_ctor_get(v___x_626_, 0);
lean_inc_ref(v_env_627_);
lean_dec(v___x_626_);
v___x_628_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_627_);
lean_dec_ref(v_env_627_);
v___x_629_ = 512;
v___x_630_ = lean_uint16_land(v___x_625_, v___x_629_);
v___x_631_ = 0;
v___x_632_ = lean_uint16_dec_eq(v___x_630_, v___x_631_);
if (v___x_632_ == 0)
{
if (v___x_628_ == 0)
{
uint8_t v___x_633_; 
v___x_633_ = 1;
v___y_599_ = v___y_624_;
v___y_600_ = v___x_633_;
v___y_601_ = v___x_625_;
goto v___jp_598_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_562_);
lean_inc(v_cancelTk_x3f_561_);
lean_inc(v_currMacroScope_560_);
lean_inc(v_quotContext_559_);
lean_inc(v_maxHeartbeats_558_);
lean_inc(v_initHeartbeats_557_);
lean_inc(v_openDecls_556_);
lean_inc(v_currNamespace_555_);
lean_inc_ref(v_fileMap_553_);
lean_inc_ref(v_fileName_552_);
v___y_565_ = v___y_624_;
v___y_566_ = v___x_625_;
v_fileName_567_ = v_fileName_552_;
v_fileMap_568_ = v_fileMap_553_;
v_currNamespace_569_ = v_currNamespace_555_;
v_openDecls_570_ = v_openDecls_556_;
v_initHeartbeats_571_ = v_initHeartbeats_557_;
v_maxHeartbeats_572_ = v_maxHeartbeats_558_;
v_quotContext_573_ = v_quotContext_559_;
v_currMacroScope_574_ = v_currMacroScope_560_;
v_cancelTk_x3f_575_ = v_cancelTk_x3f_561_;
v_inheritedTraceOptions_576_ = v_inheritedTraceOptions_562_;
v_currRecDepth_577_ = v_currRecDepth_547_;
v_ref_578_ = v_ref_548_;
v_suppressElabErrors_579_ = v_suppressElabErrors_549_;
v_checkDeprecated_580_ = v_checkDeprecated_550_;
v_isRecordingDeps_581_ = v_isRecordingDeps_551_;
v___y_582_ = v_a_544_;
goto v___jp_564_;
}
}
else
{
if (v___x_628_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_562_);
lean_inc(v_cancelTk_x3f_561_);
lean_inc(v_currMacroScope_560_);
lean_inc(v_quotContext_559_);
lean_inc(v_maxHeartbeats_558_);
lean_inc(v_initHeartbeats_557_);
lean_inc(v_openDecls_556_);
lean_inc(v_currNamespace_555_);
lean_inc_ref(v_fileMap_553_);
lean_inc_ref(v_fileName_552_);
v___y_565_ = v___y_624_;
v___y_566_ = v___x_625_;
v_fileName_567_ = v_fileName_552_;
v_fileMap_568_ = v_fileMap_553_;
v_currNamespace_569_ = v_currNamespace_555_;
v_openDecls_570_ = v_openDecls_556_;
v_initHeartbeats_571_ = v_initHeartbeats_557_;
v_maxHeartbeats_572_ = v_maxHeartbeats_558_;
v_quotContext_573_ = v_quotContext_559_;
v_currMacroScope_574_ = v_currMacroScope_560_;
v_cancelTk_x3f_575_ = v_cancelTk_x3f_561_;
v_inheritedTraceOptions_576_ = v_inheritedTraceOptions_562_;
v_currRecDepth_577_ = v_currRecDepth_547_;
v_ref_578_ = v_ref_548_;
v_suppressElabErrors_579_ = v_suppressElabErrors_549_;
v_checkDeprecated_580_ = v_checkDeprecated_550_;
v_isRecordingDeps_581_ = v_isRecordingDeps_551_;
v___y_582_ = v_a_544_;
goto v___jp_564_;
}
else
{
uint8_t v___x_634_; 
v___x_634_ = 0;
v___y_599_ = v___y_624_;
v___y_600_ = v___x_634_;
v___y_601_ = v___x_625_;
goto v___jp_598_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryURefl___boxed(lean_object* v_mvarId_638_, lean_object* v_declNames_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryURefl(v_mvarId_638_, v_declNames_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
v_res_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_645_, 0, _res.v0);
}
lean_dec(v_a_643_);
lean_dec_ref(v_a_642_);
lean_dec(v_a_641_);
lean_dec_ref(v_a_640_);
return v_res_645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2(lean_object* v_mvarId_646_, lean_object* v_val_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___redArg(v_mvarId_646_, v_val_647_, v___y_649_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2___boxed(lean_object* v_mvarId_655_, lean_object* v_val_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2(v_mvarId_655_, v_val_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_);
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
lean_dec(v___y_660_);
lean_dec_ref(v___y_659_);
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3(lean_object* v_00_u03b1_663_, lean_object* v_msg_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___redArg(v_msg_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3___boxed(lean_object* v_00_u03b1_672_, lean_object* v_msg_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_res_679_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Eqns_tryURefl_spec__3(v_00_u03b1_672_, v_msg_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3(lean_object* v_00_u03b2_680_, lean_object* v_x_681_, lean_object* v_x_682_, lean_object* v_x_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3___redArg(v_x_681_, v_x_682_, v_x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_685_, lean_object* v_x_686_, size_t v_x_687_, size_t v_x_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___redArg(v_x_686_, v_x_687_, v_x_688_, v_x_689_, v_x_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_692_, lean_object* v_x_693_, lean_object* v_x_694_, lean_object* v_x_695_, lean_object* v_x_696_, lean_object* v_x_697_){
_start:
{
size_t v_x_6119__boxed_698_; size_t v_x_6120__boxed_699_; lean_object* v_res_700_; 
v_x_6119__boxed_698_ = lean_unbox_usize(v_x_694_);
lean_dec(v_x_694_);
v_x_6120__boxed_699_ = lean_unbox_usize(v_x_695_);
lean_dec(v_x_695_);
v_res_700_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6(v_00_u03b2_692_, v_x_693_, v_x_6119__boxed_698_, v_x_6120__boxed_699_, v_x_696_, v_x_697_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11(lean_object* v_00_u03b2_701_, lean_object* v_n_702_, lean_object* v_k_703_, lean_object* v_v_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11___redArg(v_n_702_, v_k_703_, v_v_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12(lean_object* v_00_u03b2_706_, size_t v_depth_707_, lean_object* v_keys_708_, lean_object* v_vals_709_, lean_object* v_heq_710_, lean_object* v_i_711_, lean_object* v_entries_712_){
_start:
{
lean_object* v___x_713_; 
v___x_713_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___redArg(v_depth_707_, v_keys_708_, v_vals_709_, v_i_711_, v_entries_712_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12___boxed(lean_object* v_00_u03b2_714_, lean_object* v_depth_715_, lean_object* v_keys_716_, lean_object* v_vals_717_, lean_object* v_heq_718_, lean_object* v_i_719_, lean_object* v_entries_720_){
_start:
{
size_t v_depth_boxed_721_; lean_object* v_res_722_; 
v_depth_boxed_721_ = lean_unbox_usize(v_depth_715_);
lean_dec(v_depth_715_);
v_res_722_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__12(v_00_u03b2_714_, v_depth_boxed_721_, v_keys_716_, v_vals_717_, v_heq_718_, v_i_719_, v_entries_720_);
lean_dec_ref(v_vals_717_);
lean_dec_ref(v_keys_716_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11_spec__12(lean_object* v_00_u03b2_723_, lean_object* v_x_724_, lean_object* v_x_725_, lean_object* v_x_726_, lean_object* v_x_727_){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Eqns_tryURefl_spec__2_spec__3_spec__6_spec__11_spec__12___redArg(v_x_724_, v_x_725_, v_x_726_, v_x_727_);
return v___x_728_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Eqns_deltaLHS___lam__0(uint8_t v___x_729_, lean_object* v_x_730_){
_start:
{
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__0___boxed(lean_object* v___x_731_, lean_object* v_x_732_){
_start:
{
uint8_t v___x_673__boxed_733_; uint8_t v_res_734_; lean_object* v_r_735_; 
v___x_673__boxed_733_ = lean_unbox(v___x_731_);
v_res_734_ = l_Lean_Elab_Eqns_deltaLHS___lam__0(v___x_673__boxed_733_, v_x_732_);
lean_dec(v_x_732_);
v_r_735_ = lean_box(v_res_734_);
return v_r_735_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_deltaLHS___lam__1(lean_object* v_mvarId_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
lean_object* v___y_759_; uint8_t v___y_760_; 
lean_inc(v_mvarId_753_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_761_ = ((lean_object*)(l_Lean_Elab_Eqns_tryURefl___lam__1___closed__1));
v___x_762_ = lean_unsigned_to_nat(3u);
v___x_763_ = l_Lean_Expr_isAppOfArity(v___y_759_, v___x_761_, v___x_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
lean_dec(v___y_759_);
v___x_764_ = ((lean_object*)(l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__1));
v___x_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_765_, 0, v_mvarId_753_);
v___x_766_ = ((lean_object*)(l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__5));
return l_Lean_Meta_throwTacticEx___redArg(v___x_764_, v___x_765_, v___x_766_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
}
else
{
lean_object* v___x_769_; lean_object* v___f_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; lean_object* v___y_775_; uint8_t v___y_776_; 
v___x_769_ = lean_box(v___x_763_);
v___f_770_ = lean_alloc_closure((void*)(l_Lean_Elab_Eqns_deltaLHS___lam__0___boxed), 2, 1);
lean_closure_set(v___f_770_, 0, v___x_769_);
v___x_771_ = l_Lean_Expr_appFn_x21(v___y_759_);
v___x_772_ = l_Lean_Expr_appArg_x21(v___x_771_);
lean_dec_ref(v___x_771_);
v___x_773_ = l_Lean_Expr_appArg_x21(v___y_759_);
lean_dec(v___y_759_);
v___x_774_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_delta_x3f(v___x_772_, v___f_770_, v___x_774_, v___y_756_, v___y_757_);
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
lean_dec_ref(v___x_772_);
if (v___y_776_ == 0)
{
if (lean_obj_tag(v___y_775_) == 1)
{
lean_object* v_val_777_; lean_object* v___y_778_; uint8_t v___y_779_; 
v_val_777_ = lean_ctor_get(v___y_775_, 0);
lean_inc(v_val_777_);
lean_dec_ref_known(v___y_775_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_val_777_, v___x_773_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
return l_Lean_MVarId_replaceTargetDefEq(v_mvarId_753_, v___y_778_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
}
else
{
uint8_t v_tag_782_; 
lean_dec(v_mvarId_753_);
v_tag_782_ = 1;
struct lean_results_1 _res = {v___y_778_, v_tag_782_};
return _res;
}
}
else
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
lean_dec(v___y_775_);
lean_dec_ref(v___x_773_);
v___x_783_ = ((lean_object*)(l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__1));
v___x_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_784_, 0, v_mvarId_753_);
v___x_785_ = ((lean_object*)(l_Lean_Elab_Eqns_deltaLHS___lam__1___closed__9));
return l_Lean_Meta_throwTacticEx___redArg(v___x_783_, v___x_784_, v___x_785_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
}
}
else
{
uint8_t v_tag_788_; 
lean_dec_ref(v___x_773_);
lean_dec(v_mvarId_753_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_775_, v_tag_788_};
return _res;
}
}
}
else
{
uint8_t v_tag_789_; 
lean_dec(v_mvarId_753_);
v_tag_789_ = 1;
struct lean_results_1 _res = {v___y_759_, v_tag_789_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_deltaLHS___lam__1___boxed(lean_object* v_mvarId_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_res_796_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_deltaLHS___lam__1(v_mvarId_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_);
v_res_796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_796_, 0, _res.v0);
}
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
return v_res_796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_deltaLHS(lean_object* v_mvarId_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_){
_start:
{
lean_object* v___f_803_; 
lean_inc(v_mvarId_797_);
v___f_803_ = lean_alloc_closure((void*)(l_Lean_Elab_Eqns_deltaLHS___lam__1___boxed), 6, 1);
lean_closure_set(v___f_803_, 0, v_mvarId_797_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(v_mvarId_797_, v___f_803_, v_a_798_, v_a_799_, v_a_800_, v_a_801_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_deltaLHS___boxed(lean_object* v_mvarId_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_){
_start:
{
lean_object* v_res_812_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_deltaLHS(v_mvarId_806_, v_a_807_, v_a_808_, v_a_809_, v_a_810_);
v_res_812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_812_, 0, _res.v0);
}
lean_dec(v_a_810_);
lean_dec_ref(v_a_809_);
lean_dec(v_a_808_);
lean_dec_ref(v_a_807_);
return v_res_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_tryContradiction(lean_object* v_mvarId_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = ((lean_object*)(l_Lean_Elab_Eqns_tryContradiction___closed__0));
return l_Lean_MVarId_contradictionCore(v_mvarId_817_, v___x_823_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_tryContradiction___boxed(lean_object* v_mvarId_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
lean_object* v_res_832_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_tryContradiction(v_mvarId_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v_a_830_);
lean_dec_ref(v_a_829_);
lean_dec(v_a_828_);
lean_dec_ref(v_a_827_);
return v_res_832_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux(lean_object* v_e_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v___y_841_; uint8_t v___y_842_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_e_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_841_ = _res.v0;
v___y_842_ = _res.v1;
}
if (v___y_842_ == 0)
{
lean_object* v___x_843_; 
v___x_843_ = l_Lean_Expr_getAppFn(v___y_841_);
if (lean_ptr_tag(v___x_843_) == 11)
{
lean_object* v_typeName_844_; lean_object* v_idx_845_; lean_object* v_struct_846_; lean_object* v___y_847_; uint8_t v___y_848_; 
v_typeName_844_ = lean_ctor_get(v___x_843_, 0);
v_idx_845_ = lean_ctor_get(v___x_843_, 1);
v_struct_846_ = lean_ctor_get(v___x_843_, 2);
lean_inc_ref(v_struct_846_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux(v_struct_846_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
if (v___y_848_ == 0)
{
lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_855_; size_t v___x_860_; size_t v___x_861_; uint8_t v___x_862_; 
v___x_860_ = lean_ptr_addr(v_struct_846_);
v___x_861_ = lean_ptr_addr(v___y_847_);
v___x_862_ = lean_usize_dec_eq(v___x_860_, v___x_861_);
if (v___x_862_ == 0)
{
lean_object* v___x_863_; 
lean_inc(v_idx_845_);
lean_inc(v_typeName_844_);
lean_dec_ref_known(v___x_843_, 3);
v___x_863_ = l_Lean_Expr_proj___override(v_typeName_844_, v_idx_845_, v___y_847_);
v___y_855_ = v___x_863_;
goto v___jp_854_;
}
else
{
lean_dec(v___y_847_);
v___y_855_ = v___x_843_;
goto v___jp_854_;
}
v___jp_849_:
{
lean_object* v___x_852_; uint8_t v_tag_853_; 
v___x_852_ = l_Lean_mkAppN(v___y_850_, v___y_851_);
lean_dec_ref(v___y_851_);
v_tag_853_ = 0;
struct lean_results_1 _res = {v___x_852_, v_tag_853_};
return _res;
}
v___jp_854_:
{
uint8_t v___x_856_; 
v___x_856_ = l_Lean_Expr_isApp(v___y_841_);
if (v___x_856_ == 0)
{
lean_object* v___x_857_; 
lean_dec(v___y_841_);
v___x_857_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux___closed__0));
v___y_850_ = v___y_855_;
v___y_851_ = v___x_857_;
goto v___jp_849_;
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_858_ = l_Lean_Expr_getAppNumArgs(v___y_841_);
v___x_859_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_858_, v___y_841_);
lean_dec(v___y_841_);
lean_dec(v___x_858_);
v___y_850_ = v___y_855_;
v___y_851_ = v___x_859_;
goto v___jp_849_;
}
}
}
else
{
lean_dec_ref_known(v___x_843_, 3);
lean_dec(v___y_841_);
struct lean_results_1 _res = {v___y_847_, v___y_848_};
return _res;
}
}
else
{
lean_dec_ref(v___x_843_);
struct lean_results_1 _res = {v___y_841_, v___y_842_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_841_, v___y_842_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux___boxed(lean_object* v_e_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux(v_e_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
lean_dec_ref(v_a_865_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___lam__0(lean_object* v_mvarId_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v___y_877_; uint8_t v___y_878_; 
lean_inc(v_mvarId_871_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
if (v___y_878_ == 0)
{
lean_object* v___x_879_; lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_879_ = ((lean_object*)(l_Lean_Elab_Eqns_tryURefl___lam__1___closed__1));
v___x_880_ = lean_unsigned_to_nat(3u);
v___x_881_ = l_Lean_Expr_isAppOfArity(v___y_877_, v___x_879_, v___x_880_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; uint8_t v_tag_883_; 
lean_dec(v___y_877_);
lean_dec(v_mvarId_871_);
v___x_882_ = lean_box(0);
v_tag_883_ = 0;
struct lean_results_1 _res = {v___x_882_, v_tag_883_};
return _res;
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___y_887_; uint8_t v___y_888_; 
v___x_884_ = l_Lean_Expr_appFn_x21(v___y_877_);
v___x_885_ = l_Lean_Expr_appArg_x21(v___x_884_);
lean_dec_ref(v___x_884_);
v___x_886_ = l_Lean_Expr_appArg_x21(v___y_877_);
lean_dec(v___y_877_);
lean_inc_ref(v___x_885_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_EqnsUtils_0__Lean_Elab_Eqns_whnfAux(v___x_885_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
v___y_887_ = _res.v0;
v___y_888_ = _res.v1;
}
if (v___y_888_ == 0)
{
uint8_t v___x_889_; 
v___x_889_ = lean_expr_eqv(v___y_887_, v___x_885_);
lean_dec_ref(v___x_885_);
if (v___x_889_ == 0)
{
lean_object* v___y_890_; uint8_t v___y_891_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_887_, v___x_886_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
lean_object* v___y_892_; uint8_t v___y_893_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_871_, v___y_890_, v___y_872_, v___y_873_, v___y_874_, v___y_875_);
v___y_892_ = _res.v0;
v___y_893_ = _res.v1;
}
if (v___y_893_ == 0)
{
lean_object* v___x_894_; uint8_t v_tag_895_; 
v___x_894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_894_, 0, v___y_892_);
v_tag_895_ = 0;
struct lean_results_1 _res = {v___x_894_, v_tag_895_};
return _res;
}
else
{
uint8_t v_tag_896_; 
v_tag_896_ = 1;
struct lean_results_1 _res = {v___y_892_, v_tag_896_};
return _res;
}
}
else
{
uint8_t v_tag_897_; 
lean_dec(v_mvarId_871_);
v_tag_897_ = 1;
struct lean_results_1 _res = {v___y_890_, v_tag_897_};
return _res;
}
}
else
{
lean_object* v___x_898_; uint8_t v_tag_899_; 
lean_dec(v___y_887_);
lean_dec_ref(v___x_886_);
lean_dec(v_mvarId_871_);
v___x_898_ = lean_box(0);
v_tag_899_ = 0;
struct lean_results_1 _res = {v___x_898_, v_tag_899_};
return _res;
}
}
else
{
uint8_t v_tag_900_; 
lean_dec_ref(v___x_886_);
lean_dec_ref(v___x_885_);
lean_dec(v_mvarId_871_);
v_tag_900_ = 1;
struct lean_results_1 _res = {v___y_887_, v_tag_900_};
return _res;
}
}
}
else
{
uint8_t v_tag_901_; 
lean_dec(v_mvarId_871_);
v_tag_901_ = 1;
struct lean_results_1 _res = {v___y_877_, v_tag_901_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___lam__0___boxed(lean_object* v_mvarId_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___lam__0(v_mvarId_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(lean_object* v_mvarId_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_){
_start:
{
lean_object* v___f_915_; 
lean_inc(v_mvarId_909_);
v___f_915_ = lean_alloc_closure((void*)(l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___lam__0___boxed), 6, 1);
lean_closure_set(v___f_915_, 0, v_mvarId_909_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Eqns_tryURefl_spec__5___redArg(v_mvarId_909_, v___f_915_, v_a_910_, v_a_911_, v_a_912_, v_a_913_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Eqns_whnfReducibleLHS_x3f___boxed(lean_object* v_mvarId_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
lean_object* v_res_924_; 
{
struct lean_results_1 _res = l_Lean_Elab_Eqns_whnfReducibleLHS_x3f(v_mvarId_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_);
v_res_924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_924_, 0, _res.v0);
}
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
lean_dec(v_a_920_);
lean_dec_ref(v_a_919_);
return v_res_924_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_SplitIf(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_SplitIf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_SplitIf(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_EqnsUtils(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_SplitIf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_EqnsUtils(builtin);
}
#ifdef __cplusplus
}
#endif
