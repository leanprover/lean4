// Lean compiler output
// Module: Lean.Meta.Tactic.Cases
// Imports: public import Lean.Meta.Tactic.Induction public import Lean.Meta.Tactic.Acyclic public import Lean.Meta.Tactic.UnifyEq import Lean.Meta.Constructions.SparseCasesOn import Lean.Meta.Constructions.CtorIdx import Init.Omega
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
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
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
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 l_Lean_MVarId_induction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_erase(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkCtorIdxName(lean_object*);
struct lean_results_1 l_Lean_Meta_mkSparseCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_get(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_acyclic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unifyEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwNestedTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_saturate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_exactlyOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
struct lean_results_1 l_Lean_Meta_ensureAtMostOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "Failed to compile pattern matching: Expected an inductive type, but found"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_getInductiveUniverseAndParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_getInductiveUniverseAndParams___closed__0 = (const lean_object*)&l_Lean_Meta_getInductiveUniverseAndParams___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInductiveUniverseAndParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getInductiveUniverseAndParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(180, 202, 227, 45, 204, 223, 127, 41)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewEqs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewEqs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_generalizeTargetsEq___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Invalid number of targets: "};
static const lean_object* l_Lean_Meta_generalizeTargetsEq___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_generalizeTargetsEq___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_generalizeTargetsEq___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_generalizeTargetsEq___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_generalizeTargetsEq___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = " targets provided, but motive only takes "};
static const lean_object* l_Lean_Meta_generalizeTargetsEq___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_generalizeTargetsEq___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_generalizeTargetsEq___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_generalizeTargetsEq___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_generalizeTargetsEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "generalizeTargets"};
static const lean_object* l_Lean_Meta_generalizeTargetsEq___closed__0 = (const lean_object*)&l_Lean_Meta_generalizeTargetsEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_generalizeTargetsEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_generalizeTargetsEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 33, 44, 197, 230, 161, 237, 93)}};
static const lean_object* l_Lean_Meta_generalizeTargetsEq___closed__1 = (const lean_object*)&l_Lean_Meta_generalizeTargetsEq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_generalizeIndices_x27___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "generalizeIndices"};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 199, 71, 14, 111, 8, 96, 84)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__1 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__1_value;
static const lean_string_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "ill-formed inductive datatype"};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__2 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__2_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__2_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__3 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__3_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__3_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__4 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__4_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__4_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__5 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__5_value;
static const lean_string_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "inductive type expected"};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__6 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__6_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__6_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__7 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__7_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__7_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__8 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__8_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__8_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__9 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__9_value;
static const lean_string_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "indexed inductive type expected"};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__10 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__10_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__10_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__11 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__11_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__11_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__12 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__12_value;
static const lean_ctor_object l_Lean_Meta_generalizeIndices_x27___lam__4___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__12_value)}};
static const lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___closed__13 = (const lean_object*)&l_Lean_Meta_generalizeIndices_x27___lam__4___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "casesOn"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__5(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Cases_unifyEqs_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_acyclic___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Cases_unifyEqs_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Cases_unifyEqs_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Cases_unifyEqs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Cases_unifyEqs_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "casesAuxOn"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(33, 160, 116, 144, 209, 153, 27, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "HasNotBit"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(67, 147, 189, 220, 65, 225, 129, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Cases_cases___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "not applicable to the given hypothesis"};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Cases_cases___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Cases_cases___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Cases_cases___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__3_value;
static const lean_string_object l_Lean_Meta_Cases_cases___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__4_value;
static const lean_string_object l_Lean_Meta_Cases_cases___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__5_value;
static const lean_string_object l_Lean_Meta_Cases_cases___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Cases_cases___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__7_value;
static const lean_string_object l_Lean_Meta_Cases_cases___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "after generalizeIndices\n"};
static const lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Cases_cases___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Cases_cases___lam__0___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Cases_cases___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Cases_cases___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Cases_cases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cases"};
static const lean_object* l_Lean_Meta_Cases_cases___closed__0 = (const lean_object*)&l_Lean_Meta_Cases_cases___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Cases_cases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Cases_cases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 93, 203, 178, 149, 199, 118, 190)}};
static const lean_object* l_Lean_Meta_Cases_cases___closed__1 = (const lean_object*)&l_Lean_Meta_Cases_cases___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Cases_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Cases_cases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_cases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_MVarId_casesRec_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__0_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MVarId_casesRec___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_MVarId_casesRec___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_casesRec___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_casesRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesRec___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_casesRec___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_casesRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_casesAnd___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_MVarId_casesAnd___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_casesAnd___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_casesAnd___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_casesAnd___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_MVarId_casesAnd___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_casesAnd___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesAnd___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_casesAnd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MVarId_casesAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_casesAnd___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_casesAnd___closed__0 = (const lean_object*)&l_Lean_MVarId_casesAnd___closed__0_value;
static const lean_string_object l_Lean_MVarId_casesAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "unexpected number of goals"};
static const lean_object* l_Lean_MVarId_casesAnd___closed__1 = (const lean_object*)&l_Lean_MVarId_casesAnd___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_casesAnd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_casesAnd___closed__1_value)}};
static const lean_object* l_Lean_MVarId_casesAnd___closed__2 = (const lean_object*)&l_Lean_MVarId_casesAnd___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_casesAnd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_casesAnd___closed__2_value)}};
static const lean_object* l_Lean_MVarId_casesAnd___closed__3 = (const lean_object*)&l_Lean_MVarId_casesAnd___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesAnd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_casesAnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_substEqs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_substEqs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MVarId_substEqs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_substEqs___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_substEqs___closed__0 = (const lean_object*)&l_Lean_MVarId_substEqs___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_substEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_substEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_byCases___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "isTrue"};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_byCases___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 82, 240, 34, 69, 121, 64, 234)}};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__1_value;
static const lean_string_object l_Lean_MVarId_byCases___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isFalse"};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_byCases___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(113, 70, 3, 12, 31, 103, 230, 247)}};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__3_value;
static const lean_string_object l_Lean_MVarId_byCases___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__4_value;
static const lean_string_object l_Lean_MVarId_byCases___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "byCases"};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__5 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_MVarId_byCases___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l_Lean_MVarId_byCases___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__6_value_aux_0),((lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(240, 75, 32, 165, 126, 243, 120, 233)}};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__6 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_MVarId_byCases___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_byCases___lam__0___closed__7;
static const lean_ctor_object l_Lean_MVarId_byCases___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 107, 197, 37, 106, 239, 120, 82)}};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__8 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__8_value;
static const lean_string_object l_Lean_MVarId_byCases___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Goal is not a proposition"};
static const lean_object* l_Lean_MVarId_byCases___lam__0___closed__9 = (const lean_object*)&l_Lean_MVarId_byCases___lam__0___closed__9_value;
static lean_once_cell_t l_Lean_MVarId_byCases___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_byCases___lam__0___closed__10;
static lean_once_cell_t l_Lean_MVarId_byCases___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_byCases___lam__0___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCases___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_byCases___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_byCases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_byCasesDec___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_MVarId_byCasesDec___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_byCasesDec___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_byCasesDec___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_byCasesDec___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_MVarId_byCasesDec___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_byCasesDec___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCasesDec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_byCasesDec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCasesDec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_byCasesDec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value_aux_1),((lean_object*)&l_Lean_Meta_Cases_cases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(57, 31, 136, 203, 40, 113, 66, 100)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Cases"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(116, 214, 45, 31, 61, 84, 55, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(245, 246, 165, 222, 15, 227, 90, 185)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(96, 16, 241, 169, 223, 219, 97, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(76, 206, 219, 186, 41, 249, 249, 75)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(57, 5, 31, 238, 60, 141, 136, 2)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(244, 20, 148, 166, 205, 51, 90, 243)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(245, 111, 199, 196, 219, 75, 33, 173)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(189, 169, 211, 84, 174, 39, 78, 59)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Cases_cases___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(228, 131, 106, 227, 136, 21, 5, 171)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 103, 47, 118, 16, 248, 186, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__0));
v___x_46_ = l_Lean_stringToMessageData(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(lean_object* v_type_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_53_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__1, &l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___closed__1);
v___x_54_ = l_Lean_indentExpr(v_type_47_);
v___x_55_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_53_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg(v___x_55_, v_a_48_, v_a_49_, v_a_50_, v_a_51_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg___boxed(lean_object* v_type_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(v_type_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected(lean_object* v_00_u03b1_65_, lean_object* v_type_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(v_type_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___boxed(lean_object* v_00_u03b1_74_, lean_object* v_type_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected(v_00_u03b1_74_, v_type_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0(lean_object* v_00_u03b1_82_, lean_object* v_msg_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg(v_msg_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___boxed(lean_object* v_00_u03b1_91_, lean_object* v_msg_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
lean_object* v_res_98_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0(v_00_u03b1_91_, v_msg_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v_res_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_98_, 0, _res.v0);
}
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
return v_res_98_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getInductiveUniverseAndParams(lean_object* v_type_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v___y_107_; uint8_t v___y_108_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
lean_object* v___x_109_; 
v___x_109_ = l_Lean_Expr_getAppFn(v___y_107_);
if (lean_ptr_tag(v___x_109_) == 4)
{
lean_object* v_declName_110_; lean_object* v_us_111_; lean_object* v___x_112_; lean_object* v_env_113_; uint8_t v___x_114_; lean_object* v___x_115_; 
v_declName_110_ = lean_ctor_get(v___x_109_, 0);
lean_inc(v_declName_110_);
v_us_111_ = lean_ctor_get(v___x_109_, 1);
lean_inc(v_us_111_);
lean_dec_ref_known(v___x_109_, 2);
v___x_112_ = lean_st_ref_get(v_a_105_);
v_env_113_ = lean_ctor_get(v___x_112_, 0);
lean_inc_ref(v_env_113_);
lean_dec(v___x_112_);
v___x_114_ = 0;
v___x_115_ = l_Lean_Environment_find_x3f(v_env_113_, v_declName_110_, v___x_114_);
lean_dec(v_declName_110_);
lean_dec_ref(v_env_113_);
if (!lean_is_scalar(v___x_115_))
{
lean_object* v_val_118_; 
v_val_118_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_val_118_);
lean_dec_ref_known(v___x_115_, 1);
if (lean_obj_tag(v_val_118_) == 5)
{
lean_object* v_val_119_; lean_object* v___y_121_; uint8_t v___x_127_; 
v_val_119_ = lean_ctor_get(v_val_118_, 0);
lean_inc_ref(v_val_119_);
lean_dec_ref_known(v_val_118_, 1);
v___x_127_ = l_Lean_Expr_isApp(v___y_107_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; 
lean_dec(v___y_107_);
v___x_128_ = ((lean_object*)(l_Lean_Meta_getInductiveUniverseAndParams___closed__0));
v___y_121_ = v___x_128_;
goto v___jp_120_;
}
else
{
lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_129_ = l_Lean_Expr_getAppNumArgs(v___y_107_);
v___x_130_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_129_, v___y_107_);
lean_dec(v___y_107_);
lean_dec(v___x_129_);
v___y_121_ = v___x_130_;
goto v___jp_120_;
}
v___jp_120_:
{
lean_object* v_numParams_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v_tag_126_; 
v_numParams_122_ = lean_ctor_get(v_val_119_, 1);
lean_inc(v_numParams_122_);
lean_dec_ref(v_val_119_);
v___x_123_ = lean_unsigned_to_nat(0u);
v___x_124_ = l_Array_extract___redArg(v___y_121_, v___x_123_, v_numParams_122_);
lean_dec_ref(v___y_121_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v_us_111_);
lean_ctor_set(v___x_125_, 1, v___x_124_);
v_tag_126_ = 0;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
}
else
{
lean_dec(v_val_118_);
lean_dec(v_us_111_);
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(v___y_107_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
}
}
else
{
lean_dec(v_us_111_);
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(v___y_107_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
}
}
else
{
lean_dec_ref(v___x_109_);
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected___redArg(v___y_107_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
}
}
else
{
uint8_t v_tag_135_; 
v_tag_135_ = 1;
struct lean_results_1 _res = {v___y_107_, v_tag_135_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getInductiveUniverseAndParams___boxed(lean_object* v_type_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l_Lean_Meta_getInductiveUniverseAndParams(v_type_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
return v_res_142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof(lean_object* v_lhs_156_, lean_object* v_rhs_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v___x_163_; 
lean_inc_ref(v_lhs_156_);
v___x_163_ = lean_infer_type(v_lhs_156_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
if (lean_ptr_tag(v___x_163_) == 0)
{
lean_object* v_a_164_; lean_object* v___x_165_; 
v_a_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_a_164_);
lean_dec_ref_known(v___x_163_, 1);
lean_inc_ref(v_rhs_157_);
v___x_165_ = lean_infer_type(v_rhs_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
if (lean_ptr_tag(v___x_165_) == 0)
{
lean_object* v_a_166_; lean_object* v___y_167_; uint8_t v___y_168_; 
v_a_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_a_166_);
lean_dec_ref_known(v___x_165_, 1);
lean_inc(v_a_164_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_164_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
lean_object* v___y_169_; uint8_t v___y_170_; 
lean_inc(v_a_166_);
lean_inc(v_a_164_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_164_, v_a_166_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
v___y_169_ = _res.v0;
v___y_170_ = _res.v1;
}
if (v___y_170_ == 0)
{
uint8_t v___x_171_; 
v___x_171_ = lean_unbox(v___y_169_);
lean_dec(v___y_169_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v_tag_181_; 
v___x_172_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__1));
v___x_173_ = lean_box(0);
v___x_174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_174_, 0, v___y_167_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
lean_inc_ref(v___x_174_);
v___x_175_ = l_Lean_mkConst(v___x_172_, v___x_174_);
lean_inc_ref(v_lhs_156_);
lean_inc(v_a_164_);
v___x_176_ = l_Lean_mkApp4(v___x_175_, v_a_164_, v_lhs_156_, v_a_166_, v_rhs_157_);
v___x_177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__3));
v___x_178_ = l_Lean_mkConst(v___x_177_, v___x_174_);
v___x_179_ = l_Lean_mkAppB(v___x_178_, v_a_164_, v_lhs_156_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_176_);
lean_ctor_set(v___x_180_, 1, v___x_179_);
v_tag_181_ = 0;
struct lean_results_1 _res = {v___x_180_, v_tag_181_};
return _res;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v_tag_191_; 
lean_dec(v_a_166_);
v___x_182_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__5));
v___x_183_ = lean_box(0);
v___x_184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_184_, 0, v___y_167_);
lean_ctor_set(v___x_184_, 1, v___x_183_);
lean_inc_ref(v___x_184_);
v___x_185_ = l_Lean_mkConst(v___x_182_, v___x_184_);
lean_inc_ref(v_lhs_156_);
lean_inc(v_a_164_);
v___x_186_ = l_Lean_mkApp3(v___x_185_, v_a_164_, v_lhs_156_, v_rhs_157_);
v___x_187_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__6));
v___x_188_ = l_Lean_mkConst(v___x_187_, v___x_184_);
v___x_189_ = l_Lean_mkAppB(v___x_188_, v_a_164_, v_lhs_156_);
v___x_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_190_, 0, v___x_186_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
}
else
{
uint8_t v_tag_192_; 
lean_dec(v___y_167_);
lean_dec(v_a_166_);
lean_dec(v_a_164_);
lean_dec_ref(v_rhs_157_);
lean_dec_ref(v_lhs_156_);
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_169_, v_tag_192_};
return _res;
}
}
else
{
uint8_t v_tag_193_; 
lean_dec(v_a_166_);
lean_dec(v_a_164_);
lean_dec_ref(v_rhs_157_);
lean_dec_ref(v_lhs_156_);
v_tag_193_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_193_};
return _res;
}
}
else
{
lean_object* v_a_194_; uint8_t v_tag_195_; 
lean_dec(v_a_164_);
lean_dec_ref(v_rhs_157_);
lean_dec_ref(v_lhs_156_);
v_a_194_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_a_194_);
lean_dec_ref_known(v___x_165_, 1);
v_tag_195_ = 1;
struct lean_results_1 _res = {v_a_194_, v_tag_195_};
return _res;
}
}
else
{
lean_object* v_a_196_; uint8_t v_tag_197_; 
lean_dec_ref(v_rhs_157_);
lean_dec_ref(v_lhs_156_);
v_a_196_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_a_196_);
lean_dec_ref_known(v___x_163_, 1);
v_tag_197_ = 1;
struct lean_results_1 _res = {v_a_196_, v_tag_197_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___boxed(lean_object* v_lhs_198_, lean_object* v_rhs_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
lean_object* v_res_205_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof(v_lhs_198_, v_rhs_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___lam__0(lean_object* v_k_206_, lean_object* v_b_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
lean_object* v___x_213_; 
lean_inc(v___y_211_);
lean_inc_ref(v___y_210_);
lean_inc(v___y_209_);
lean_inc_ref(v___y_208_);
v___x_213_ = lean_apply_6(v_k_206_, v_b_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_213_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_213_);
lean_dec_ref(v___x_213_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_214_, lean_object* v_b_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___lam__0(v_k_214_, v_b_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v___y_219_);
lean_dec_ref(v___y_218_);
lean_dec(v___y_217_);
lean_dec_ref(v___y_216_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg(lean_object* v_name_222_, uint8_t v_bi_223_, lean_object* v_type_224_, lean_object* v_k_225_, uint8_t v_kind_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
lean_object* v___f_232_; lean_object* v___y_233_; uint8_t v___y_234_; 
v___f_232_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_232_, 0, v_k_225_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_222_, v_bi_223_, v_type_224_, v___f_232_, v_kind_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
v___y_233_ = _res.v0;
v___y_234_ = _res.v1;
}
if (v___y_234_ == 0)
{
uint8_t v_tag_235_; 
v_tag_235_ = 0;
struct lean_results_1 _res = {v___y_233_, v_tag_235_};
return _res;
}
else
{
uint8_t v_tag_236_; 
v_tag_236_ = 1;
struct lean_results_1 _res = {v___y_233_, v_tag_236_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg___boxed(lean_object* v_name_237_, lean_object* v_bi_238_, lean_object* v_type_239_, lean_object* v_k_240_, lean_object* v_kind_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
uint8_t v_bi_boxed_247_; uint8_t v_kind_boxed_248_; lean_object* v_res_249_; 
v_bi_boxed_247_ = lean_unbox(v_bi_238_);
v_kind_boxed_248_ = lean_unbox(v_kind_241_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg(v_name_237_, v_bi_boxed_247_, v_type_239_, v_k_240_, v_kind_boxed_248_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v_res_249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_249_, 0, _res.v0);
}
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
return v_res_249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(lean_object* v_name_250_, lean_object* v_type_251_, lean_object* v_k_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
uint8_t v___x_258_; uint8_t v___x_259_; 
v___x_258_ = 0;
v___x_259_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg(v_name_250_, v___x_258_, v_type_251_, v_k_252_, v___x_259_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg___boxed(lean_object* v_name_262_, lean_object* v_type_263_, lean_object* v_k_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v_name_262_, v_type_263_, v_k_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___lam__0___boxed(lean_object* v_i_271_, lean_object* v_newEqs_272_, lean_object* v_newRefls_273_, lean_object* v_snd_274_, lean_object* v_targets_275_, lean_object* v_targetsNew_276_, lean_object* v_k_277_, lean_object* v_newEq_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___lam__0(v_i_271_, v_newEqs_272_, v_newRefls_273_, v_snd_274_, v_targets_275_, v_targetsNew_276_, v_k_277_, v_newEq_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v_i_271_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg(lean_object* v_targets_288_, lean_object* v_targetsNew_289_, lean_object* v_k_290_, lean_object* v_i_291_, lean_object* v_newEqs_292_, lean_object* v_newRefls_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_299_ = lean_array_get_size(v_targets_288_);
v___x_300_ = lean_nat_dec_lt(v_i_291_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; 
lean_dec(v_i_291_);
lean_dec_ref(v_targetsNew_289_);
lean_dec_ref(v_targets_288_);
lean_inc(v_a_297_);
lean_inc_ref(v_a_296_);
lean_inc(v_a_295_);
lean_inc_ref(v_a_294_);
v___x_301_ = lean_apply_7(v_k_290_, v_newEqs_292_, v_newRefls_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_301_);
lean_dec_ref(v___x_301_);
return _res;
}
else
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___y_305_; uint8_t v___y_306_; 
v___x_302_ = l_Lean_instInhabitedExpr;
v___x_303_ = lean_array_get_borrowed(v___x_302_, v_targets_288_, v_i_291_);
v___x_304_ = lean_array_get_borrowed(v___x_302_, v_targetsNew_289_, v_i_291_);
lean_inc(v___x_304_);
lean_inc(v___x_303_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof(v___x_303_, v___x_304_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
v___y_305_ = _res.v0;
v___y_306_ = _res.v1;
}
if (v___y_306_ == 0)
{
lean_object* v_fst_307_; lean_object* v_snd_308_; lean_object* v___f_309_; lean_object* v___x_310_; 
v_fst_307_ = lean_ctor_get(v___y_305_, 0);
lean_inc(v_fst_307_);
v_snd_308_ = lean_ctor_get(v___y_305_, 1);
lean_inc(v_snd_308_);
lean_dec(v___y_305_);
v___f_309_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_309_, 0, v_i_291_);
lean_closure_set(v___f_309_, 1, v_newEqs_292_);
lean_closure_set(v___f_309_, 2, v_newRefls_293_);
lean_closure_set(v___f_309_, 3, v_snd_308_);
lean_closure_set(v___f_309_, 4, v_targets_288_);
lean_closure_set(v___f_309_, 5, v_targetsNew_289_);
lean_closure_set(v___f_309_, 6, v_k_290_);
v___x_310_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v___x_310_, v_fst_307_, v___f_309_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
}
else
{
uint8_t v_tag_313_; 
lean_dec_ref(v_newRefls_293_);
lean_dec_ref(v_newEqs_292_);
lean_dec(v_i_291_);
lean_dec_ref(v_k_290_);
lean_dec_ref(v_targetsNew_289_);
lean_dec_ref(v_targets_288_);
v_tag_313_ = 1;
struct lean_results_1 _res = {v___y_305_, v_tag_313_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___lam__0(lean_object* v_i_314_, lean_object* v_newEqs_315_, lean_object* v_newRefls_316_, lean_object* v_snd_317_, lean_object* v_targets_318_, lean_object* v_targetsNew_319_, lean_object* v_k_320_, lean_object* v_newEq_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = lean_nat_add(v_i_314_, v___x_327_);
v___x_329_ = lean_array_push(v_newEqs_315_, v_newEq_321_);
v___x_330_ = lean_array_push(v_newRefls_316_, v_snd_317_);
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg(v_targets_318_, v_targetsNew_319_, v_k_320_, v___x_328_, v___x_329_, v___x_330_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___boxed(lean_object* v_targets_333_, lean_object* v_targetsNew_334_, lean_object* v_k_335_, lean_object* v_i_336_, lean_object* v_newEqs_337_, lean_object* v_newRefls_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg(v_targets_333_, v_targetsNew_334_, v_k_335_, v_i_336_, v_newEqs_337_, v_newRefls_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop(lean_object* v_00_u03b1_345_, lean_object* v_targets_346_, lean_object* v_targetsNew_347_, lean_object* v_k_348_, lean_object* v_i_349_, lean_object* v_newEqs_350_, lean_object* v_newRefls_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg(v_targets_346_, v_targetsNew_347_, v_k_348_, v_i_349_, v_newEqs_350_, v_newRefls_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___boxed(lean_object* v_00_u03b1_359_, lean_object* v_targets_360_, lean_object* v_targetsNew_361_, lean_object* v_k_362_, lean_object* v_i_363_, lean_object* v_newEqs_364_, lean_object* v_newRefls_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop(v_00_u03b1_359_, v_targets_360_, v_targetsNew_361_, v_k_362_, v_i_363_, v_newEqs_364_, v_newRefls_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0(lean_object* v_00_u03b1_372_, lean_object* v_name_373_, uint8_t v_bi_374_, lean_object* v_type_375_, lean_object* v_k_376_, uint8_t v_kind_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___redArg(v_name_373_, v_bi_374_, v_type_375_, v_k_376_, v_kind_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_385_, lean_object* v_name_386_, lean_object* v_bi_387_, lean_object* v_type_388_, lean_object* v_k_389_, lean_object* v_kind_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
uint8_t v_bi_boxed_396_; uint8_t v_kind_boxed_397_; lean_object* v_res_398_; 
v_bi_boxed_396_ = lean_unbox(v_bi_387_);
v_kind_boxed_397_ = lean_unbox(v_kind_390_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0_spec__0(v_00_u03b1_385_, v_name_386_, v_bi_boxed_396_, v_type_388_, v_k_389_, v_kind_boxed_397_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
return v_res_398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0(lean_object* v_00_u03b1_399_, lean_object* v_name_400_, lean_object* v_type_401_, lean_object* v_k_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v_name_400_, v_type_401_, v_k_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___boxed(lean_object* v_00_u03b1_410_, lean_object* v_name_411_, lean_object* v_type_412_, lean_object* v_k_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0(v_00_u03b1_410_, v_name_411_, v_type_412_, v_k_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v_res_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_419_, 0, _res.v0);
}
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
return v_res_419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewEqs___redArg(lean_object* v_targets_420_, lean_object* v_targetsNew_421_, lean_object* v_k_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = ((lean_object*)(l_Lean_Meta_getInductiveUniverseAndParams___closed__0));
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg(v_targets_420_, v_targetsNew_421_, v_k_422_, v___x_428_, v___x_429_, v___x_429_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewEqs___redArg___boxed(lean_object* v_targets_432_, lean_object* v_targetsNew_433_, lean_object* v_k_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewEqs___redArg(v_targets_432_, v_targetsNew_433_, v_k_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewEqs(lean_object* v_00_u03b1_441_, lean_object* v_targets_442_, lean_object* v_targetsNew_443_, lean_object* v_k_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
return l_Lean_Meta_withNewEqs___redArg(v_targets_442_, v_targetsNew_443_, v_k_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewEqs___boxed(lean_object* v_00_u03b1_452_, lean_object* v_targets_453_, lean_object* v_targetsNew_454_, lean_object* v_k_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewEqs(v_00_u03b1_452_, v_targets_453_, v_targetsNew_454_, v_k_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___lam__0(lean_object* v_k_462_, lean_object* v_b_463_, lean_object* v_c_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v___x_470_; 
lean_inc(v___y_468_);
lean_inc_ref(v___y_467_);
lean_inc(v___y_466_);
lean_inc_ref(v___y_465_);
v___x_470_ = lean_apply_7(v_k_462_, v_b_463_, v_c_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_470_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_470_);
lean_dec_ref(v___x_470_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___lam__0___boxed(lean_object* v_k_471_, lean_object* v_b_472_, lean_object* v_c_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
lean_object* v_res_479_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___lam__0(v_k_471_, v_b_472_, v_c_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_);
v_res_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_479_, 0, _res.v0);
}
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
return v_res_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg(lean_object* v_type_480_, lean_object* v_k_481_, uint8_t v_cleanupAnnotations_482_, uint8_t v_whnfType_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v___f_489_; lean_object* v___y_490_; uint8_t v___y_491_; 
v___f_489_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_489_, 0, v_k_481_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_480_, v___f_489_, v_cleanupAnnotations_482_, v_whnfType_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v___y_490_ = _res.v0;
v___y_491_ = _res.v1;
}
if (v___y_491_ == 0)
{
uint8_t v_tag_492_; 
v_tag_492_ = 0;
struct lean_results_1 _res = {v___y_490_, v_tag_492_};
return _res;
}
else
{
uint8_t v_tag_493_; 
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_490_, v_tag_493_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg___boxed(lean_object* v_type_494_, lean_object* v_k_495_, lean_object* v_cleanupAnnotations_496_, lean_object* v_whnfType_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_503_; uint8_t v_whnfType_boxed_504_; lean_object* v_res_505_; 
v_cleanupAnnotations_boxed_503_ = lean_unbox(v_cleanupAnnotations_496_);
v_whnfType_boxed_504_ = lean_unbox(v_whnfType_497_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg(v_type_494_, v_k_495_, v_cleanupAnnotations_boxed_503_, v_whnfType_boxed_504_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
v_res_505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_505_, 0, _res.v0);
}
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0(lean_object* v_00_u03b1_506_, lean_object* v_type_507_, lean_object* v_k_508_, uint8_t v_cleanupAnnotations_509_, uint8_t v_whnfType_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg(v_type_507_, v_k_508_, v_cleanupAnnotations_509_, v_whnfType_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___boxed(lean_object* v_00_u03b1_518_, lean_object* v_type_519_, lean_object* v_k_520_, lean_object* v_cleanupAnnotations_521_, lean_object* v_whnfType_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_528_; uint8_t v_whnfType_boxed_529_; lean_object* v_res_530_; 
v_cleanupAnnotations_boxed_528_ = lean_unbox(v_cleanupAnnotations_521_);
v_whnfType_boxed_529_ = lean_unbox(v_whnfType_522_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0(v_00_u03b1_518_, v_type_519_, v_k_520_, v_cleanupAnnotations_boxed_528_, v_whnfType_boxed_529_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(lean_object* v_mvarId_531_, lean_object* v_x_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
lean_object* v___y_538_; uint8_t v___y_539_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_531_, v_x_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_);
v___y_538_ = _res.v0;
v___y_539_ = _res.v1;
}
if (v___y_539_ == 0)
{
uint8_t v_tag_540_; 
v_tag_540_ = 0;
struct lean_results_1 _res = {v___y_538_, v_tag_540_};
return _res;
}
else
{
uint8_t v_tag_541_; 
v_tag_541_ = 1;
struct lean_results_1 _res = {v___y_538_, v_tag_541_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg___boxed(lean_object* v_mvarId_542_, lean_object* v_x_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_){
_start:
{
lean_object* v_res_549_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_542_, v_x_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
v_res_549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_549_, 0, _res.v0);
}
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
return v_res_549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2(lean_object* v_00_u03b1_550_, lean_object* v_mvarId_551_, lean_object* v_x_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_551_, v_x_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___boxed(lean_object* v_00_u03b1_560_, lean_object* v_mvarId_561_, lean_object* v_x_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_){
_start:
{
lean_object* v_res_568_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2(v_00_u03b1_560_, v_mvarId_561_, v_x_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_);
v_res_568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_568_, 0, _res.v0);
}
lean_dec(v___y_566_);
lean_dec_ref(v___y_565_);
lean_dec(v___y_564_);
lean_dec_ref(v___y_563_);
return v_res_568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq___lam__0(lean_object* v_mvarId_569_, lean_object* v___x_570_, lean_object* v_eqs_571_, lean_object* v_eqRefls_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v___y_578_; uint8_t v___y_579_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_569_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
uint8_t v___x_580_; uint8_t v___x_581_; uint8_t v___x_582_; lean_object* v___y_583_; uint8_t v___y_584_; 
v___x_580_ = 0;
v___x_581_ = 1;
v___x_582_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_eqs_571_, v___y_578_, v___x_580_, v___x_581_, v___x_581_, v___x_582_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_object* v___y_585_; uint8_t v___y_586_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_570_, v___y_583_, v___x_580_, v___x_581_, v___x_581_, v___x_582_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
if (v___y_586_ == 0)
{
lean_object* v___x_587_; uint8_t v_tag_588_; 
v___x_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_587_, 0, v___y_585_);
lean_ctor_set(v___x_587_, 1, v_eqRefls_572_);
v_tag_588_ = 0;
struct lean_results_1 _res = {v___x_587_, v_tag_588_};
return _res;
}
else
{
uint8_t v_tag_589_; 
lean_dec_ref(v_eqRefls_572_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_585_, v_tag_589_};
return _res;
}
}
else
{
uint8_t v_tag_590_; 
lean_dec_ref(v_eqRefls_572_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_590_};
return _res;
}
}
else
{
uint8_t v_tag_591_; 
lean_dec_ref(v_eqRefls_572_);
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_578_, v_tag_591_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___lam__0___boxed(lean_object* v_mvarId_592_, lean_object* v___x_593_, lean_object* v_eqs_594_, lean_object* v_eqRefls_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeTargetsEq___lam__0(v_mvarId_592_, v___x_593_, v_eqs_594_, v_eqRefls_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec_ref(v_eqs_594_);
lean_dec_ref(v___x_593_);
return v_res_601_;
}
}
static lean_object* _init_l_Lean_Meta_generalizeTargetsEq___lam__1___closed__1(void){
_start:
{
lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_603_ = ((lean_object*)(l_Lean_Meta_generalizeTargetsEq___lam__1___closed__0));
v___x_604_ = l_Lean_stringToMessageData(v___x_603_);
return v___x_604_;
}
}
static lean_object* _init_l_Lean_Meta_generalizeTargetsEq___lam__1___closed__3(void){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = ((lean_object*)(l_Lean_Meta_generalizeTargetsEq___lam__1___closed__2));
v___x_607_ = l_Lean_stringToMessageData(v___x_606_);
return v___x_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq___lam__1(lean_object* v_targets_608_, lean_object* v_mvarId_609_, lean_object* v_targetsNew_610_, lean_object* v_x_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_625_ = lean_array_get_size(v_targets_608_);
v___x_626_ = lean_array_get_size(v_targetsNew_610_);
v___x_627_ = lean_nat_dec_le(v___x_625_, v___x_626_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; uint8_t v_tag_641_; 
lean_dec_ref(v_targetsNew_610_);
lean_dec(v_mvarId_609_);
lean_dec_ref(v_targets_608_);
v___x_628_ = lean_obj_once(&l_Lean_Meta_generalizeTargetsEq___lam__1___closed__1, &l_Lean_Meta_generalizeTargetsEq___lam__1___closed__1_once, _init_l_Lean_Meta_generalizeTargetsEq___lam__1___closed__1);
v___x_629_ = l_Nat_reprFast(v___x_625_);
v___x_630_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
v___x_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
v___x_632_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_628_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
v___x_633_ = lean_obj_once(&l_Lean_Meta_generalizeTargetsEq___lam__1___closed__3, &l_Lean_Meta_generalizeTargetsEq___lam__1___closed__3_once, _init_l_Lean_Meta_generalizeTargetsEq___lam__1___closed__3);
v___x_634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_632_);
lean_ctor_set(v___x_634_, 1, v___x_633_);
v___x_635_ = l_Nat_reprFast(v___x_626_);
v___x_636_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
v___x_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_637_, 0, v___x_636_);
v___x_638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_634_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0___redArg(v___x_638_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
v_tag_641_ = 1;
struct lean_results_1 _res = {v___y_639_, v_tag_641_};
return _res;
}
else
{
goto v___jp_617_;
}
v___jp_617_:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___f_622_; 
v___x_618_ = lean_array_get_size(v_targets_608_);
v___x_619_ = lean_unsigned_to_nat(0u);
v___x_620_ = l_Array_toSubarray___redArg(v_targetsNew_610_, v___x_619_, v___x_618_);
v___x_621_ = l_Subarray_copy___redArg(v___x_620_);
lean_inc_ref(v___x_621_);
v___f_622_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeTargetsEq___lam__0___boxed), 9, 2);
lean_closure_set(v___f_622_, 0, v_mvarId_609_);
lean_closure_set(v___f_622_, 1, v___x_621_);
return l_Lean_Meta_withNewEqs___redArg(v_targets_608_, v___x_621_, v___f_622_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___lam__1___boxed(lean_object* v_targets_642_, lean_object* v_mvarId_643_, lean_object* v_targetsNew_644_, lean_object* v_x_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v_res_651_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeTargetsEq___lam__1(v_targets_642_, v_mvarId_643_, v_targetsNew_644_, v_x_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
lean_dec_ref(v_x_645_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_652_, lean_object* v_x_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v_ks_656_; lean_object* v_vs_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_681_; 
v_ks_656_ = lean_ctor_get(v_x_652_, 0);
v_vs_657_ = lean_ctor_get(v_x_652_, 1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_x_652_);
if (v_isSharedCheck_681_ == 0)
{
v___x_659_ = v_x_652_;
v_isShared_660_ = v_isSharedCheck_681_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_vs_657_);
lean_inc(v_ks_656_);
lean_dec(v_x_652_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_681_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; uint8_t v___x_662_; 
v___x_661_ = lean_array_get_size(v_ks_656_);
v___x_662_ = lean_nat_dec_lt(v_x_653_, v___x_661_);
if (v___x_662_ == 0)
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_666_; 
lean_dec(v_x_653_);
v___x_663_ = lean_array_push(v_ks_656_, v_x_654_);
v___x_664_ = lean_array_push(v_vs_657_, v_x_655_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v___x_664_);
lean_ctor_set(v___x_659_, 0, v___x_663_);
v___x_666_ = v___x_659_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v___x_664_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
else
{
lean_object* v_k_x27_668_; uint8_t v___x_669_; 
v_k_x27_668_ = lean_array_fget_borrowed(v_ks_656_, v_x_653_);
v___x_669_ = l_Lean_instBEqMVarId_beq(v_x_654_, v_k_x27_668_);
if (v___x_669_ == 0)
{
lean_object* v___x_671_; 
if (v_isShared_660_ == 0)
{
v___x_671_ = v___x_659_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_ks_656_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_vs_657_);
v___x_671_ = v_reuseFailAlloc_675_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_672_ = lean_unsigned_to_nat(1u);
v___x_673_ = lean_nat_add(v_x_653_, v___x_672_);
lean_dec(v_x_653_);
v_x_652_ = v___x_671_;
v_x_653_ = v___x_673_;
goto _start;
}
}
else
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_676_ = lean_array_fset(v_ks_656_, v_x_653_, v_x_654_);
v___x_677_ = lean_array_fset(v_vs_657_, v_x_653_, v_x_655_);
lean_dec(v_x_653_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v___x_677_);
lean_ctor_set(v___x_659_, 0, v___x_676_);
v___x_679_ = v___x_659_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_676_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_682_, lean_object* v_k_683_, lean_object* v_v_684_){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = lean_unsigned_to_nat(0u);
v___x_686_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_682_, v___x_685_, v_k_683_, v_v_684_);
return v___x_686_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_687_; 
v___x_687_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(lean_object* v_x_688_, size_t v_x_689_, size_t v_x_690_, lean_object* v_x_691_, lean_object* v_x_692_){
_start:
{
if (lean_ptr_tag(v_x_688_) == 0)
{
lean_object* v_es_693_; size_t v___x_694_; size_t v___x_695_; lean_object* v_j_696_; lean_object* v___x_697_; uint8_t v___x_698_; 
v_es_693_ = lean_ctor_get(v_x_688_, 0);
v___x_694_ = ((size_t)31ULL);
v___x_695_ = lean_usize_land(v_x_689_, v___x_694_);
v_j_696_ = lean_usize_to_nat(v___x_695_);
v___x_697_ = lean_array_get_size(v_es_693_);
v___x_698_ = lean_nat_dec_lt(v_j_696_, v___x_697_);
if (v___x_698_ == 0)
{
lean_dec(v_j_696_);
lean_dec(v_x_692_);
lean_dec(v_x_691_);
return v_x_688_;
}
else
{
lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_738_; 
lean_inc_ref(v_es_693_);
v_isSharedCheck_738_ = !lean_is_exclusive(v_x_688_);
if (v_isSharedCheck_738_ == 0)
{
lean_object* v_unused_739_; 
v_unused_739_ = lean_ctor_get(v_x_688_, 0);
lean_dec(v_unused_739_);
v___x_700_ = v_x_688_;
v_isShared_701_ = v_isSharedCheck_738_;
goto v_resetjp_699_;
}
else
{
lean_dec(v_x_688_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_738_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v_xs_702_; lean_object* v_v_703_; lean_object* v___x_704_; lean_object* v_xs_x27_705_; lean_object* v___y_707_; 
v_xs_702_ = lean_ensure_exclusive_array(v_es_693_);
v_v_703_ = lean_array_fget_borrowed(v_xs_702_, v_j_696_);
v___x_704_ = lean_box(0);
v_xs_x27_705_ = lean_array_fset_exclusive_no_dec(v_xs_702_, v_j_696_, v___x_704_);
switch(lean_obj_tag(v_v_703_))
{
case 0:
{
lean_object* v_key_712_; lean_object* v_val_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_723_; 
v_key_712_ = lean_ctor_get(v_v_703_, 0);
v_val_713_ = lean_ctor_get(v_v_703_, 1);
v_isSharedCheck_723_ = !lean_is_exclusive(v_v_703_);
if (v_isSharedCheck_723_ == 0)
{
v___x_715_ = v_v_703_;
v_isShared_716_ = v_isSharedCheck_723_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_val_713_);
lean_inc(v_key_712_);
lean_dec(v_v_703_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_723_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
uint8_t v___x_717_; 
v___x_717_ = l_Lean_instBEqMVarId_beq(v_x_691_, v_key_712_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; lean_object* v___x_719_; 
lean_del_object(v___x_715_);
v___x_718_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_712_, v_val_713_, v_x_691_, v_x_692_);
v___x_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_719_, 0, v___x_718_);
v___y_707_ = v___x_719_;
goto v___jp_706_;
}
else
{
lean_object* v___x_721_; 
lean_dec(v_val_713_);
lean_dec(v_key_712_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 1, v_x_692_);
lean_ctor_set(v___x_715_, 0, v_x_691_);
v___x_721_ = v___x_715_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_x_691_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v_x_692_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
v___y_707_ = v___x_721_;
goto v___jp_706_;
}
}
}
}
case 1:
{
lean_object* v_node_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_736_; 
v_node_724_ = lean_ctor_get(v_v_703_, 0);
v_isSharedCheck_736_ = !lean_is_exclusive(v_v_703_);
if (v_isSharedCheck_736_ == 0)
{
v___x_726_ = v_v_703_;
v_isShared_727_ = v_isSharedCheck_736_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_node_724_);
lean_dec(v_v_703_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_736_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
size_t v___x_728_; size_t v___x_729_; size_t v___x_730_; size_t v___x_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_728_ = ((size_t)5ULL);
v___x_729_ = lean_usize_shift_right(v_x_689_, v___x_728_);
v___x_730_ = ((size_t)1ULL);
v___x_731_ = lean_usize_add(v_x_690_, v___x_730_);
v___x_732_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(v_node_724_, v___x_729_, v___x_731_, v_x_691_, v_x_692_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_732_);
v___x_734_ = v___x_726_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_732_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
v___y_707_ = v___x_734_;
goto v___jp_706_;
}
}
}
case 2:
{
lean_object* v___x_737_; 
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v_x_691_);
lean_ctor_set(v___x_737_, 1, v_x_692_);
v___y_707_ = v___x_737_;
goto v___jp_706_;
}
default: LEAN_UNREACHABLE();
}
v___jp_706_:
{
lean_object* v___x_708_; lean_object* v___x_710_; 
v___x_708_ = lean_array_fset(v_xs_x27_705_, v_j_696_, v___y_707_);
lean_dec(v_j_696_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 0, v___x_708_);
v___x_710_ = v___x_700_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_708_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
}
else
{
lean_object* v_ks_740_; lean_object* v_vs_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_759_; 
v_ks_740_ = lean_ctor_get(v_x_688_, 0);
v_vs_741_ = lean_ctor_get(v_x_688_, 1);
v_isSharedCheck_759_ = !lean_is_exclusive(v_x_688_);
if (v_isSharedCheck_759_ == 0)
{
v___x_743_ = v_x_688_;
v_isShared_744_ = v_isSharedCheck_759_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_vs_741_);
lean_inc(v_ks_740_);
lean_dec(v_x_688_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_759_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
if (v_isShared_744_ == 0)
{
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_ks_740_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_vs_741_);
v___x_746_ = v_reuseFailAlloc_758_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v_newNode_747_; size_t v___x_748_; uint8_t v___x_749_; 
v_newNode_747_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4___redArg(v___x_746_, v_x_691_, v_x_692_);
v___x_748_ = ((size_t)7ULL);
v___x_749_ = lean_usize_dec_le(v___x_748_, v_x_690_);
if (v___x_749_ == 0)
{
lean_object* v___x_750_; lean_object* v___x_751_; uint8_t v___x_752_; 
v___x_750_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_747_);
v___x_751_ = lean_unsigned_to_nat(4u);
v___x_752_ = lean_nat_dec_lt(v___x_750_, v___x_751_);
lean_dec(v___x_750_);
if (v___x_752_ == 0)
{
lean_object* v_ks_753_; lean_object* v_vs_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v_ks_753_ = lean_ctor_get(v_newNode_747_, 0);
lean_inc_ref(v_ks_753_);
v_vs_754_ = lean_ctor_get(v_newNode_747_, 1);
lean_inc_ref(v_vs_754_);
lean_dec_ref(v_newNode_747_);
v___x_755_ = lean_unsigned_to_nat(0u);
v___x_756_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_757_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg(v_x_690_, v_ks_753_, v_vs_754_, v___x_755_, v___x_756_);
lean_dec_ref(v_vs_754_);
lean_dec_ref(v_ks_753_);
return v___x_757_;
}
else
{
return v_newNode_747_;
}
}
else
{
return v_newNode_747_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_760_, lean_object* v_keys_761_, lean_object* v_vals_762_, lean_object* v_i_763_, lean_object* v_entries_764_){
_start:
{
lean_object* v___x_765_; uint8_t v___x_766_; 
v___x_765_ = lean_array_get_size(v_keys_761_);
v___x_766_ = lean_nat_dec_lt(v_i_763_, v___x_765_);
if (v___x_766_ == 0)
{
lean_dec(v_i_763_);
return v_entries_764_;
}
else
{
lean_object* v_k_767_; lean_object* v_v_768_; uint64_t v___x_769_; size_t v_h_770_; size_t v___x_771_; lean_object* v___x_772_; size_t v___x_773_; size_t v___x_774_; size_t v___x_775_; size_t v_h_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v_k_767_ = lean_array_fget_borrowed(v_keys_761_, v_i_763_);
v_v_768_ = lean_array_fget_borrowed(v_vals_762_, v_i_763_);
v___x_769_ = l_Lean_instHashableMVarId_hash(v_k_767_);
v_h_770_ = lean_uint64_to_usize(v___x_769_);
v___x_771_ = ((size_t)5ULL);
v___x_772_ = lean_unsigned_to_nat(1u);
v___x_773_ = ((size_t)1ULL);
v___x_774_ = lean_usize_sub(v_depth_760_, v___x_773_);
v___x_775_ = lean_usize_mul(v___x_771_, v___x_774_);
v_h_776_ = lean_usize_shift_right(v_h_770_, v___x_775_);
v___x_777_ = lean_nat_add(v_i_763_, v___x_772_);
lean_dec(v_i_763_);
lean_inc(v_v_768_);
lean_inc(v_k_767_);
v___x_778_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(v_entries_764_, v_h_776_, v_depth_760_, v_k_767_, v_v_768_);
v_i_763_ = v___x_777_;
v_entries_764_ = v___x_778_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_780_, lean_object* v_keys_781_, lean_object* v_vals_782_, lean_object* v_i_783_, lean_object* v_entries_784_){
_start:
{
size_t v_depth_boxed_785_; lean_object* v_res_786_; 
v_depth_boxed_785_ = lean_unbox_usize(v_depth_780_);
lean_dec(v_depth_780_);
v_res_786_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_785_, v_keys_781_, v_vals_782_, v_i_783_, v_entries_784_);
lean_dec_ref(v_vals_782_);
lean_dec_ref(v_keys_781_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_, lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
size_t v_x_2101__boxed_792_; size_t v_x_2102__boxed_793_; lean_object* v_res_794_; 
v_x_2101__boxed_792_ = lean_unbox_usize(v_x_788_);
lean_dec(v_x_788_);
v_x_2102__boxed_793_ = lean_unbox_usize(v_x_789_);
lean_dec(v_x_789_);
v_res_794_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(v_x_787_, v_x_2101__boxed_792_, v_x_2102__boxed_793_, v_x_790_, v_x_791_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1___redArg(lean_object* v_x_795_, lean_object* v_x_796_, lean_object* v_x_797_){
_start:
{
uint64_t v___x_798_; size_t v___x_799_; size_t v___x_800_; lean_object* v___x_801_; 
v___x_798_ = l_Lean_instHashableMVarId_hash(v_x_796_);
v___x_799_ = lean_uint64_to_usize(v___x_798_);
v___x_800_ = ((size_t)1ULL);
v___x_801_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(v_x_795_, v___x_799_, v___x_800_, v_x_796_, v_x_797_);
return v___x_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(lean_object* v_mvarId_802_, lean_object* v_val_803_, lean_object* v___y_804_){
_start:
{
lean_object* v___x_806_; lean_object* v_mctx_807_; lean_object* v_cache_808_; lean_object* v_zetaDeltaFVarIds_809_; lean_object* v_postponed_810_; lean_object* v_diag_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_840_; 
v___x_806_ = lean_st_ref_take(v___y_804_);
v_mctx_807_ = lean_ctor_get(v___x_806_, 0);
v_cache_808_ = lean_ctor_get(v___x_806_, 1);
v_zetaDeltaFVarIds_809_ = lean_ctor_get(v___x_806_, 2);
v_postponed_810_ = lean_ctor_get(v___x_806_, 3);
v_diag_811_ = lean_ctor_get(v___x_806_, 4);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_840_ == 0)
{
v___x_813_ = v___x_806_;
v_isShared_814_ = v_isSharedCheck_840_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_diag_811_);
lean_inc(v_postponed_810_);
lean_inc(v_zetaDeltaFVarIds_809_);
lean_inc(v_cache_808_);
lean_inc(v_mctx_807_);
lean_dec(v___x_806_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_840_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v_depth_815_; lean_object* v_levelAssignDepth_816_; lean_object* v_lmvarCounter_817_; lean_object* v_mvarCounter_818_; lean_object* v_lDecls_819_; lean_object* v_decls_820_; lean_object* v_userNames_821_; lean_object* v_lAssignment_822_; lean_object* v_eAssignment_823_; lean_object* v_dAssignment_824_; lean_object* v_instanceTypedMVars_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_839_; 
v_depth_815_ = lean_ctor_get(v_mctx_807_, 0);
v_levelAssignDepth_816_ = lean_ctor_get(v_mctx_807_, 1);
v_lmvarCounter_817_ = lean_ctor_get(v_mctx_807_, 2);
v_mvarCounter_818_ = lean_ctor_get(v_mctx_807_, 3);
v_lDecls_819_ = lean_ctor_get(v_mctx_807_, 4);
v_decls_820_ = lean_ctor_get(v_mctx_807_, 5);
v_userNames_821_ = lean_ctor_get(v_mctx_807_, 6);
v_lAssignment_822_ = lean_ctor_get(v_mctx_807_, 7);
v_eAssignment_823_ = lean_ctor_get(v_mctx_807_, 8);
v_dAssignment_824_ = lean_ctor_get(v_mctx_807_, 9);
v_instanceTypedMVars_825_ = lean_ctor_get(v_mctx_807_, 10);
v_isSharedCheck_839_ = !lean_is_exclusive(v_mctx_807_);
if (v_isSharedCheck_839_ == 0)
{
v___x_827_ = v_mctx_807_;
v_isShared_828_ = v_isSharedCheck_839_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_instanceTypedMVars_825_);
lean_inc(v_dAssignment_824_);
lean_inc(v_eAssignment_823_);
lean_inc(v_lAssignment_822_);
lean_inc(v_userNames_821_);
lean_inc(v_decls_820_);
lean_inc(v_lDecls_819_);
lean_inc(v_mvarCounter_818_);
lean_inc(v_lmvarCounter_817_);
lean_inc(v_levelAssignDepth_816_);
lean_inc(v_depth_815_);
lean_dec(v_mctx_807_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_839_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_832_; 
v___x_829_ = lean_box(0);
v___x_830_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1___redArg(v_eAssignment_823_, v_mvarId_802_, v_val_803_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 8, v___x_830_);
v___x_832_ = v___x_827_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_depth_815_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_levelAssignDepth_816_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v_lmvarCounter_817_);
lean_ctor_set(v_reuseFailAlloc_838_, 3, v_mvarCounter_818_);
lean_ctor_set(v_reuseFailAlloc_838_, 4, v_lDecls_819_);
lean_ctor_set(v_reuseFailAlloc_838_, 5, v_decls_820_);
lean_ctor_set(v_reuseFailAlloc_838_, 6, v_userNames_821_);
lean_ctor_set(v_reuseFailAlloc_838_, 7, v_lAssignment_822_);
lean_ctor_set(v_reuseFailAlloc_838_, 8, v___x_830_);
lean_ctor_set(v_reuseFailAlloc_838_, 9, v_dAssignment_824_);
lean_ctor_set(v_reuseFailAlloc_838_, 10, v_instanceTypedMVars_825_);
v___x_832_ = v_reuseFailAlloc_838_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
lean_object* v___x_834_; 
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v___x_832_);
v___x_834_ = v___x_813_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_cache_808_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_zetaDeltaFVarIds_809_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_postponed_810_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_diag_811_);
v___x_834_ = v_reuseFailAlloc_837_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
lean_object* v___x_835_; uint8_t v_tag_836_; 
v___x_835_ = lean_st_ref_put(v___y_804_, v___x_834_);
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_829_, v_tag_836_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg___boxed(lean_object* v_mvarId_841_, lean_object* v_val_842_, lean_object* v___y_843_, lean_object* v___y_844_){
_start:
{
lean_object* v_res_845_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(v_mvarId_841_, v_val_842_, v___y_843_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec(v___y_843_);
return v_res_845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq___lam__2(lean_object* v_mvarId_846_, lean_object* v___x_847_, lean_object* v_motiveType_848_, lean_object* v___f_849_, lean_object* v_targets_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_){
_start:
{
lean_object* v___y_856_; uint8_t v___y_857_; 
lean_inc(v_mvarId_846_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_846_, v___x_847_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
v___y_856_ = _res.v0;
v___y_857_ = _res.v1;
}
if (v___y_857_ == 0)
{
uint8_t v___x_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
lean_dec(v___y_856_);
v___x_858_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg(v_motiveType_848_, v___f_849_, v___x_858_, v___x_858_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
lean_object* v_fst_861_; lean_object* v_snd_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v_fst_861_ = lean_ctor_get(v___y_859_, 0);
lean_inc(v_fst_861_);
v_snd_862_ = lean_ctor_get(v___y_859_, 1);
lean_inc(v_snd_862_);
lean_dec(v___y_859_);
lean_inc(v_mvarId_846_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_846_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v___y_865_; uint8_t v___y_866_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_fst_861_, v___y_863_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
if (v___y_866_ == 0)
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___y_869_; uint8_t v___y_870_; lean_object* v___x_871_; uint8_t v_tag_872_; 
lean_inc(v___y_865_);
v___x_867_ = l_Lean_mkAppN(v___y_865_, v_targets_850_);
v___x_868_ = l_Lean_mkAppN(v___x_867_, v_snd_862_);
lean_dec(v_snd_862_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(v_mvarId_846_, v___x_868_, v___y_852_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
lean_dec(v___y_869_);
v___x_871_ = l_Lean_Expr_mvarId_x21(v___y_865_);
lean_dec(v___y_865_);
v_tag_872_ = 0;
struct lean_results_1 _res = {v___x_871_, v_tag_872_};
return _res;
}
else
{
uint8_t v_tag_873_; 
lean_dec(v_snd_862_);
lean_dec(v_mvarId_846_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_865_, v_tag_873_};
return _res;
}
}
else
{
uint8_t v_tag_874_; 
lean_dec(v_snd_862_);
lean_dec(v_fst_861_);
lean_dec(v_mvarId_846_);
v_tag_874_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_874_};
return _res;
}
}
else
{
uint8_t v_tag_875_; 
lean_dec(v_mvarId_846_);
v_tag_875_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_875_};
return _res;
}
}
else
{
uint8_t v_tag_876_; 
lean_dec_ref(v___f_849_);
lean_dec_ref(v_motiveType_848_);
lean_dec(v_mvarId_846_);
v_tag_876_ = 1;
struct lean_results_1 _res = {v___y_856_, v_tag_876_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___lam__2___boxed(lean_object* v_mvarId_877_, lean_object* v___x_878_, lean_object* v_motiveType_879_, lean_object* v___f_880_, lean_object* v_targets_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeTargetsEq___lam__2(v_mvarId_877_, v___x_878_, v_motiveType_879_, v___f_880_, v_targets_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
lean_dec_ref(v_targets_881_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeTargetsEq(lean_object* v_mvarId_891_, lean_object* v_motiveType_892_, lean_object* v_targets_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_){
_start:
{
lean_object* v___f_899_; lean_object* v___x_900_; lean_object* v___f_901_; 
lean_inc_n(v_mvarId_891_, 2);
lean_inc_ref(v_targets_893_);
v___f_899_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeTargetsEq___lam__1___boxed), 9, 2);
lean_closure_set(v___f_899_, 0, v_targets_893_);
lean_closure_set(v___f_899_, 1, v_mvarId_891_);
v___x_900_ = ((lean_object*)(l_Lean_Meta_generalizeTargetsEq___closed__1));
v___f_901_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeTargetsEq___lam__2___boxed), 10, 5);
lean_closure_set(v___f_901_, 0, v_mvarId_891_);
lean_closure_set(v___f_901_, 1, v___x_900_);
lean_closure_set(v___f_901_, 2, v_motiveType_892_);
lean_closure_set(v___f_901_, 3, v___f_899_);
lean_closure_set(v___f_901_, 4, v_targets_893_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_891_, v___f_901_, v_a_894_, v_a_895_, v_a_896_, v_a_897_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeTargetsEq___boxed(lean_object* v_mvarId_904_, lean_object* v_motiveType_905_, lean_object* v_targets_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
lean_object* v_res_912_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeTargetsEq(v_mvarId_904_, v_motiveType_905_, v_targets_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
return v_res_912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1(lean_object* v_mvarId_913_, lean_object* v_val_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(v_mvarId_913_, v_val_914_, v___y_916_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___boxed(lean_object* v_mvarId_922_, lean_object* v_val_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1(v_mvarId_922_, v_val_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1(lean_object* v_00_u03b2_930_, lean_object* v_x_931_, lean_object* v_x_932_, lean_object* v_x_933_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1___redArg(v_x_931_, v_x_932_, v_x_933_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_935_, lean_object* v_x_936_, size_t v_x_937_, size_t v_x_938_, lean_object* v_x_939_, lean_object* v_x_940_){
_start:
{
lean_object* v___x_941_; 
v___x_941_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___redArg(v_x_936_, v_x_937_, v_x_938_, v_x_939_, v_x_940_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_942_, lean_object* v_x_943_, lean_object* v_x_944_, lean_object* v_x_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
size_t v_x_2445__boxed_948_; size_t v_x_2446__boxed_949_; lean_object* v_res_950_; 
v_x_2445__boxed_948_ = lean_unbox_usize(v_x_944_);
lean_dec(v_x_944_);
v_x_2446__boxed_949_ = lean_unbox_usize(v_x_945_);
lean_dec(v_x_945_);
v_res_950_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3(v_00_u03b2_942_, v_x_943_, v_x_2445__boxed_948_, v_x_2446__boxed_949_, v_x_946_, v_x_947_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_951_, lean_object* v_n_952_, lean_object* v_k_953_, lean_object* v_v_954_){
_start:
{
lean_object* v___x_955_; 
v___x_955_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4___redArg(v_n_952_, v_k_953_, v_v_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_956_, size_t v_depth_957_, lean_object* v_keys_958_, lean_object* v_vals_959_, lean_object* v_heq_960_, lean_object* v_i_961_, lean_object* v_entries_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_957_, v_keys_958_, v_vals_959_, v_i_961_, v_entries_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_964_, lean_object* v_depth_965_, lean_object* v_keys_966_, lean_object* v_vals_967_, lean_object* v_heq_968_, lean_object* v_i_969_, lean_object* v_entries_970_){
_start:
{
size_t v_depth_boxed_971_; lean_object* v_res_972_; 
v_depth_boxed_971_ = lean_unbox_usize(v_depth_965_);
lean_dec(v_depth_965_);
v_res_972_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_964_, v_depth_boxed_971_, v_keys_966_, v_vals_967_, v_heq_968_, v_i_969_, v_entries_970_);
lean_dec_ref(v_vals_967_);
lean_dec_ref(v_keys_966_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_973_, lean_object* v_x_974_, lean_object* v_x_975_, lean_object* v_x_976_, lean_object* v_x_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_974_, v_x_975_, v_x_976_, v_x_977_);
return v___x_978_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__0(lean_object* v_newEqs_979_, lean_object* v_mvarId_980_, uint8_t v___x_981_, lean_object* v_h_x27_982_, lean_object* v_newIndices_983_, lean_object* v_lctx_984_, lean_object* v_localInstances_985_, lean_object* v___x_986_, lean_object* v___x_987_, lean_object* v_e_988_, lean_object* v___x_989_, lean_object* v_newEq_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v___x_996_; lean_object* v___y_997_; uint8_t v___y_998_; 
v___x_996_ = lean_array_push(v_newEqs_979_, v_newEq_990_);
lean_inc(v_mvarId_980_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_980_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
lean_object* v___y_999_; uint8_t v___y_1000_; 
lean_inc(v_mvarId_980_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_980_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
uint8_t v___x_1001_; uint8_t v___x_1002_; lean_object* v___y_1003_; uint8_t v___y_1004_; 
v___x_1001_ = 1;
v___x_1002_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_996_, v___y_997_, v___x_981_, v___x_1001_, v___x_1001_, v___x_1002_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1003_ = _res.v0;
v___y_1004_ = _res.v1;
}
if (v___y_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___y_1008_; uint8_t v___y_1009_; 
v___x_1005_ = lean_unsigned_to_nat(1u);
v___x_1006_ = lean_mk_empty_array_with_capacity(v___x_1005_);
v___x_1007_ = lean_array_push(v___x_1006_, v_h_x27_982_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1007_, v___y_1003_, v___x_981_, v___x_1001_, v___x_1001_, v___x_1002_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1008_ = _res.v0;
v___y_1009_ = _res.v1;
}
lean_dec_ref(v___x_1007_);
if (v___y_1009_ == 0)
{
lean_object* v___y_1010_; uint8_t v___y_1011_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_newIndices_983_, v___y_1008_, v___x_981_, v___x_1001_, v___x_1001_, v___x_1002_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1010_ = _res.v0;
v___y_1011_ = _res.v1;
}
if (v___y_1011_ == 0)
{
uint8_t v___x_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v___x_1012_ = 2;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v_lctx_984_, v_localInstances_985_, v___y_1010_, v___x_1012_, v___y_999_, v___x_986_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___y_1018_; uint8_t v___y_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___y_1023_; uint8_t v___y_1024_; 
lean_inc(v___y_1013_);
v___x_1015_ = l_Lean_mkAppN(v___y_1013_, v___x_987_);
v___x_1016_ = l_Lean_Expr_app___override(v___x_1015_, v_e_988_);
v___x_1017_ = l_Lean_mkAppN(v___x_1016_, v___x_989_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(v_mvarId_980_, v___x_1017_, v___y_992_);
v___y_1018_ = _res.v0;
v___y_1019_ = _res.v1;
}
lean_dec(v___y_1018_);
v___x_1020_ = l_Lean_Expr_mvarId_x21(v___y_1013_);
lean_dec(v___y_1013_);
v___x_1021_ = lean_array_get_size(v_newIndices_983_);
v___x_1022_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___x_1020_, v___x_1021_, v___x_1022_, v___x_981_, v___x_1001_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
if (v___y_1024_ == 0)
{
lean_object* v_fst_1025_; lean_object* v_snd_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; 
v_fst_1025_ = lean_ctor_get(v___y_1023_, 0);
lean_inc(v_fst_1025_);
v_snd_1026_ = lean_ctor_get(v___y_1023_, 1);
lean_inc(v_snd_1026_);
lean_dec(v___y_1023_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_snd_1026_, v___x_1001_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
lean_object* v_fst_1029_; lean_object* v_snd_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v_tag_1033_; 
v_fst_1029_ = lean_ctor_get(v___y_1027_, 0);
lean_inc(v_fst_1029_);
v_snd_1030_ = lean_ctor_get(v___y_1027_, 1);
lean_inc(v_snd_1030_);
lean_dec(v___y_1027_);
v___x_1031_ = lean_array_get_size(v___x_996_);
lean_dec_ref(v___x_996_);
v___x_1032_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1032_, 0, v_snd_1030_);
lean_ctor_set(v___x_1032_, 1, v_fst_1025_);
lean_ctor_set(v___x_1032_, 2, v_fst_1029_);
lean_ctor_set(v___x_1032_, 3, v___x_1031_);
v_tag_1033_ = 0;
struct lean_results_1 _res = {v___x_1032_, v_tag_1033_};
return _res;
}
else
{
uint8_t v_tag_1034_; 
lean_dec(v_fst_1025_);
lean_dec_ref(v___x_996_);
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1034_};
return _res;
}
}
else
{
uint8_t v_tag_1035_; 
lean_dec_ref(v___x_996_);
v_tag_1035_ = 1;
struct lean_results_1 _res = {v___y_1023_, v_tag_1035_};
return _res;
}
}
else
{
uint8_t v_tag_1036_; 
lean_dec_ref(v___x_996_);
lean_dec_ref(v_e_988_);
lean_dec(v_mvarId_980_);
v_tag_1036_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1036_};
return _res;
}
}
else
{
uint8_t v_tag_1037_; 
lean_dec(v___y_999_);
lean_dec_ref(v___x_996_);
lean_dec_ref(v_e_988_);
lean_dec(v___x_986_);
lean_dec_ref(v_localInstances_985_);
lean_dec_ref(v_lctx_984_);
lean_dec(v_mvarId_980_);
v_tag_1037_ = 1;
struct lean_results_1 _res = {v___y_1010_, v_tag_1037_};
return _res;
}
}
else
{
uint8_t v_tag_1038_; 
lean_dec(v___y_999_);
lean_dec_ref(v___x_996_);
lean_dec_ref(v_e_988_);
lean_dec(v___x_986_);
lean_dec_ref(v_localInstances_985_);
lean_dec_ref(v_lctx_984_);
lean_dec(v_mvarId_980_);
v_tag_1038_ = 1;
struct lean_results_1 _res = {v___y_1008_, v_tag_1038_};
return _res;
}
}
else
{
uint8_t v_tag_1039_; 
lean_dec(v___y_999_);
lean_dec_ref(v___x_996_);
lean_dec_ref(v_e_988_);
lean_dec(v___x_986_);
lean_dec_ref(v_localInstances_985_);
lean_dec_ref(v_lctx_984_);
lean_dec_ref(v_h_x27_982_);
lean_dec(v_mvarId_980_);
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___y_1003_, v_tag_1039_};
return _res;
}
}
else
{
uint8_t v_tag_1040_; 
lean_dec(v___y_997_);
lean_dec_ref(v___x_996_);
lean_dec_ref(v_e_988_);
lean_dec(v___x_986_);
lean_dec_ref(v_localInstances_985_);
lean_dec_ref(v_lctx_984_);
lean_dec_ref(v_h_x27_982_);
lean_dec(v_mvarId_980_);
v_tag_1040_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1040_};
return _res;
}
}
else
{
uint8_t v_tag_1041_; 
lean_dec_ref(v___x_996_);
lean_dec_ref(v_e_988_);
lean_dec(v___x_986_);
lean_dec_ref(v_localInstances_985_);
lean_dec_ref(v_lctx_984_);
lean_dec_ref(v_h_x27_982_);
lean_dec(v_mvarId_980_);
v_tag_1041_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1041_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__0___boxed(lean_object** _args){
lean_object* v_newEqs_1042_ = _args[0];
lean_object* v_mvarId_1043_ = _args[1];
lean_object* v___x_1044_ = _args[2];
lean_object* v_h_x27_1045_ = _args[3];
lean_object* v_newIndices_1046_ = _args[4];
lean_object* v_lctx_1047_ = _args[5];
lean_object* v_localInstances_1048_ = _args[6];
lean_object* v___x_1049_ = _args[7];
lean_object* v___x_1050_ = _args[8];
lean_object* v_e_1051_ = _args[9];
lean_object* v___x_1052_ = _args[10];
lean_object* v_newEq_1053_ = _args[11];
lean_object* v___y_1054_ = _args[12];
lean_object* v___y_1055_ = _args[13];
lean_object* v___y_1056_ = _args[14];
lean_object* v___y_1057_ = _args[15];
lean_object* v___y_1058_ = _args[16];
_start:
{
uint8_t v___x_5840__boxed_1059_; lean_object* v_res_1060_; 
v___x_5840__boxed_1059_ = lean_unbox(v___x_1044_);
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices_x27___lam__0(v_newEqs_1042_, v_mvarId_1043_, v___x_5840__boxed_1059_, v_h_x27_1045_, v_newIndices_1046_, v_lctx_1047_, v_localInstances_1048_, v___x_1049_, v___x_1050_, v_e_1051_, v___x_1052_, v_newEq_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec_ref(v___x_1052_);
lean_dec_ref(v___x_1050_);
lean_dec_ref(v_newIndices_1046_);
return v_res_1060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__1(lean_object* v_e_1061_, lean_object* v_h_x27_1062_, lean_object* v_mvarId_1063_, uint8_t v___x_1064_, lean_object* v_newIndices_1065_, lean_object* v_lctx_1066_, lean_object* v_localInstances_1067_, lean_object* v___x_1068_, lean_object* v___x_1069_, lean_object* v_newEqs_1070_, lean_object* v_newRefls_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
lean_inc_ref(v_h_x27_1062_);
lean_inc_ref(v_e_1061_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof(v_e_1061_, v_h_x27_1062_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v_fst_1079_; lean_object* v_snd_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___f_1083_; lean_object* v___x_1084_; 
v_fst_1079_ = lean_ctor_get(v___y_1077_, 0);
lean_inc(v_fst_1079_);
v_snd_1080_ = lean_ctor_get(v___y_1077_, 1);
lean_inc(v_snd_1080_);
lean_dec(v___y_1077_);
v___x_1081_ = lean_array_push(v_newRefls_1071_, v_snd_1080_);
v___x_1082_ = lean_box(v___x_1064_);
v___f_1083_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeIndices_x27___lam__0___boxed), 17, 11);
lean_closure_set(v___f_1083_, 0, v_newEqs_1070_);
lean_closure_set(v___f_1083_, 1, v_mvarId_1063_);
lean_closure_set(v___f_1083_, 2, v___x_1082_);
lean_closure_set(v___f_1083_, 3, v_h_x27_1062_);
lean_closure_set(v___f_1083_, 4, v_newIndices_1065_);
lean_closure_set(v___f_1083_, 5, v_lctx_1066_);
lean_closure_set(v___f_1083_, 6, v_localInstances_1067_);
lean_closure_set(v___f_1083_, 7, v___x_1068_);
lean_closure_set(v___f_1083_, 8, v___x_1069_);
lean_closure_set(v___f_1083_, 9, v_e_1061_);
lean_closure_set(v___f_1083_, 10, v___x_1081_);
v___x_1084_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v___x_1084_, v_fst_1079_, v___f_1083_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
}
else
{
uint8_t v_tag_1087_; 
lean_dec_ref(v_newRefls_1071_);
lean_dec_ref(v_newEqs_1070_);
lean_dec_ref(v___x_1069_);
lean_dec(v___x_1068_);
lean_dec_ref(v_localInstances_1067_);
lean_dec_ref(v_lctx_1066_);
lean_dec_ref(v_newIndices_1065_);
lean_dec(v_mvarId_1063_);
lean_dec_ref(v_h_x27_1062_);
lean_dec_ref(v_e_1061_);
v_tag_1087_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1087_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__1___boxed(lean_object* v_e_1088_, lean_object* v_h_x27_1089_, lean_object* v_mvarId_1090_, lean_object* v___x_1091_, lean_object* v_newIndices_1092_, lean_object* v_lctx_1093_, lean_object* v_localInstances_1094_, lean_object* v___x_1095_, lean_object* v___x_1096_, lean_object* v_newEqs_1097_, lean_object* v_newRefls_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
uint8_t v___x_5967__boxed_1104_; lean_object* v_res_1105_; 
v___x_5967__boxed_1104_ = lean_unbox(v___x_1091_);
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices_x27___lam__1(v_e_1088_, v_h_x27_1089_, v_mvarId_1090_, v___x_5967__boxed_1104_, v_newIndices_1092_, v_lctx_1093_, v_localInstances_1094_, v___x_1095_, v___x_1096_, v_newEqs_1097_, v_newRefls_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
return v_res_1105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__2(lean_object* v_e_1106_, lean_object* v_mvarId_1107_, uint8_t v___x_1108_, lean_object* v_newIndices_1109_, lean_object* v_lctx_1110_, lean_object* v_localInstances_1111_, lean_object* v___x_1112_, lean_object* v___x_1113_, lean_object* v_h_x27_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___x_1120_; lean_object* v___f_1121_; 
v___x_1120_ = lean_box(v___x_1108_);
lean_inc_ref(v___x_1113_);
lean_inc_ref(v_newIndices_1109_);
v___f_1121_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeIndices_x27___lam__1___boxed), 16, 9);
lean_closure_set(v___f_1121_, 0, v_e_1106_);
lean_closure_set(v___f_1121_, 1, v_h_x27_1114_);
lean_closure_set(v___f_1121_, 2, v_mvarId_1107_);
lean_closure_set(v___f_1121_, 3, v___x_1120_);
lean_closure_set(v___f_1121_, 4, v_newIndices_1109_);
lean_closure_set(v___f_1121_, 5, v_lctx_1110_);
lean_closure_set(v___f_1121_, 6, v_localInstances_1111_);
lean_closure_set(v___f_1121_, 7, v___x_1112_);
lean_closure_set(v___f_1121_, 8, v___x_1113_);
return l_Lean_Meta_withNewEqs___redArg(v___x_1113_, v_newIndices_1109_, v___f_1121_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__2___boxed(lean_object* v_e_1124_, lean_object* v_mvarId_1125_, lean_object* v___x_1126_, lean_object* v_newIndices_1127_, lean_object* v_lctx_1128_, lean_object* v_localInstances_1129_, lean_object* v___x_1130_, lean_object* v___x_1131_, lean_object* v_h_x27_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
uint8_t v___x_6016__boxed_1138_; lean_object* v_res_1139_; 
v___x_6016__boxed_1138_ = lean_unbox(v___x_1126_);
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices_x27___lam__2(v_e_1124_, v_mvarId_1125_, v___x_6016__boxed_1138_, v_newIndices_1127_, v_lctx_1128_, v_localInstances_1129_, v___x_1130_, v___x_1131_, v_h_x27_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
return v_res_1139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__3(lean_object* v_e_1143_, lean_object* v_mvarId_1144_, uint8_t v___x_1145_, lean_object* v_lctx_1146_, lean_object* v_localInstances_1147_, lean_object* v___x_1148_, lean_object* v___x_1149_, lean_object* v___x_1150_, lean_object* v_varName_x3f_1151_, lean_object* v_newIndices_1152_, lean_object* v_x_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v___x_1159_; lean_object* v___f_1160_; lean_object* v___x_1161_; 
v___x_1159_ = lean_box(v___x_1145_);
lean_inc_ref(v_newIndices_1152_);
v___f_1160_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeIndices_x27___lam__2___boxed), 14, 8);
lean_closure_set(v___f_1160_, 0, v_e_1143_);
lean_closure_set(v___f_1160_, 1, v_mvarId_1144_);
lean_closure_set(v___f_1160_, 2, v___x_1159_);
lean_closure_set(v___f_1160_, 3, v_newIndices_1152_);
lean_closure_set(v___f_1160_, 4, v_lctx_1146_);
lean_closure_set(v___f_1160_, 5, v_localInstances_1147_);
lean_closure_set(v___f_1160_, 6, v___x_1148_);
lean_closure_set(v___f_1160_, 7, v___x_1149_);
v___x_1161_ = l_Lean_mkAppN(v___x_1150_, v_newIndices_1152_);
lean_dec_ref(v_newIndices_1152_);
if (lean_obj_tag(v_varName_x3f_1151_) == 1)
{
lean_object* v_val_1162_; 
v_val_1162_ = lean_ctor_get(v_varName_x3f_1151_, 0);
lean_inc(v_val_1162_);
lean_dec_ref_known(v_varName_x3f_1151_, 1);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v_val_1162_, v___x_1161_, v___f_1160_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_);
}
else
{
lean_object* v___x_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; 
lean_dec(v_varName_x3f_1151_);
v___x_1165_ = ((lean_object*)(l_Lean_Meta_generalizeIndices_x27___lam__3___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1165_, v___y_1156_, v___y_1157_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v___y_1166_, v___x_1161_, v___f_1160_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_);
}
else
{
uint8_t v_tag_1170_; 
lean_dec_ref(v___x_1161_);
lean_dec_ref(v___f_1160_);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___y_1166_, v_tag_1170_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__3___boxed(lean_object* v_e_1171_, lean_object* v_mvarId_1172_, lean_object* v___x_1173_, lean_object* v_lctx_1174_, lean_object* v_localInstances_1175_, lean_object* v___x_1176_, lean_object* v___x_1177_, lean_object* v___x_1178_, lean_object* v_varName_x3f_1179_, lean_object* v_newIndices_1180_, lean_object* v_x_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
uint8_t v___x_6061__boxed_1187_; lean_object* v_res_1188_; 
v___x_6061__boxed_1187_ = lean_unbox(v___x_1173_);
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices_x27___lam__3(v_e_1171_, v_mvarId_1172_, v___x_6061__boxed_1187_, v_lctx_1174_, v_localInstances_1175_, v___x_1176_, v___x_1177_, v___x_1178_, v_varName_x3f_1179_, v_newIndices_1180_, v_x_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_);
v_res_1188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1188_, 0, _res.v0);
}
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec_ref(v_x_1181_);
return v_res_1188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27___lam__4(lean_object* v_mvarId_1213_, lean_object* v_e_1214_, lean_object* v_varName_x3f_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_){
_start:
{
lean_object* v_lctx_1221_; lean_object* v_localInstances_1222_; uint8_t v___y_1224_; uint8_t v___y_1225_; lean_object* v_numParams_1226_; lean_object* v_numIndices_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v___y_1230_; lean_object* v___y_1231_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v___x_1248_; uint8_t v___y_1250_; uint8_t v___y_1251_; lean_object* v_numParams_1252_; lean_object* v_numIndices_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v_f_1278_; lean_object* v_args_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1306_; uint8_t v___y_1307_; 
v_lctx_1221_ = lean_ctor_get(v___y_1216_, 2);
lean_inc_ref(v_lctx_1221_);
v_localInstances_1222_ = lean_ctor_get(v___y_1216_, 3);
lean_inc_ref(v_localInstances_1222_);
v___x_1248_ = ((lean_object*)(l_Lean_Meta_generalizeIndices_x27___lam__4___closed__1));
lean_inc(v_mvarId_1213_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1213_, v___x_1248_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
v___y_1306_ = _res.v0;
v___y_1307_ = _res.v1;
}
if (v___y_1307_ == 0)
{
lean_object* v___x_1308_; 
lean_dec(v___y_1306_);
lean_inc_ref(v_e_1214_);
v___x_1308_ = lean_infer_type(v_e_1214_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
if (lean_ptr_tag(v___x_1308_) == 0)
{
lean_object* v_a_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v_a_1309_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_a_1309_);
lean_dec_ref_known(v___x_1308_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_1309_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v___x_1312_; uint8_t v___x_1313_; 
v___x_1312_ = l_Lean_Expr_getAppFn(v___y_1310_);
v___x_1313_ = l_Lean_Expr_isApp(v___y_1310_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1314_; 
lean_dec(v___y_1310_);
v___x_1314_ = ((lean_object*)(l_Lean_Meta_getInductiveUniverseAndParams___closed__0));
v_f_1278_ = v___x_1312_;
v_args_1279_ = v___x_1314_;
v___y_1280_ = v___y_1216_;
v___y_1281_ = v___y_1217_;
v___y_1282_ = v___y_1218_;
v___y_1283_ = v___y_1219_;
goto v___jp_1277_;
}
else
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = l_Lean_Expr_getAppNumArgs(v___y_1310_);
v___x_1316_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1315_, v___y_1310_);
lean_dec(v___y_1310_);
lean_dec(v___x_1315_);
v_f_1278_ = v___x_1312_;
v_args_1279_ = v___x_1316_;
v___y_1280_ = v___y_1216_;
v___y_1281_ = v___y_1217_;
v___y_1282_ = v___y_1218_;
v___y_1283_ = v___y_1219_;
goto v___jp_1277_;
}
}
else
{
uint8_t v_tag_1317_; 
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec_ref(v___y_1216_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
lean_dec(v_mvarId_1213_);
v_tag_1317_ = 1;
struct lean_results_1 _res = {v___y_1310_, v_tag_1317_};
return _res;
}
}
else
{
lean_object* v_a_1318_; uint8_t v_tag_1319_; 
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec_ref(v___y_1216_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
lean_dec(v_mvarId_1213_);
v_a_1318_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_a_1318_);
lean_dec_ref_known(v___x_1308_, 1);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v_a_1318_, v_tag_1319_};
return _res;
}
}
else
{
uint8_t v_tag_1320_; 
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec_ref(v___y_1216_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
lean_dec(v_mvarId_1213_);
v_tag_1320_ = 1;
struct lean_results_1 _res = {v___y_1306_, v_tag_1320_};
return _res;
}
v___jp_1223_:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___f_1241_; lean_object* v___x_1242_; 
v___x_1234_ = lean_array_get_size(v___y_1229_);
v___x_1235_ = lean_nat_sub(v___x_1234_, v_numIndices_1227_);
lean_dec(v_numIndices_1227_);
v___x_1236_ = l_Array_extract___redArg(v___y_1229_, v___x_1235_, v___x_1234_);
v___x_1237_ = lean_unsigned_to_nat(0u);
v___x_1238_ = l_Array_extract___redArg(v___y_1229_, v___x_1237_, v_numParams_1226_);
lean_dec_ref(v___y_1229_);
v___x_1239_ = l_Lean_mkAppN(v___y_1228_, v___x_1238_);
lean_dec_ref(v___x_1238_);
v___x_1240_ = lean_box(v___y_1224_);
lean_inc_ref(v___x_1239_);
v___f_1241_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeIndices_x27___lam__3___boxed), 16, 9);
lean_closure_set(v___f_1241_, 0, v_e_1214_);
lean_closure_set(v___f_1241_, 1, v_mvarId_1213_);
lean_closure_set(v___f_1241_, 2, v___x_1240_);
lean_closure_set(v___f_1241_, 3, v_lctx_1221_);
lean_closure_set(v___f_1241_, 4, v_localInstances_1222_);
lean_closure_set(v___f_1241_, 5, v___x_1237_);
lean_closure_set(v___f_1241_, 6, v___x_1236_);
lean_closure_set(v___f_1241_, 7, v___x_1239_);
lean_closure_set(v___f_1241_, 8, v_varName_x3f_1215_);
v___x_1242_ = lean_infer_type(v___x_1239_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_);
if (lean_ptr_tag(v___x_1242_) == 0)
{
lean_object* v_a_1243_; lean_object* v___y_1244_; uint8_t v___y_1245_; 
v_a_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1242_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_generalizeTargetsEq_spec__0___redArg(v_a_1243_, v___f_1241_, v___y_1225_, v___y_1225_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
lean_dec_ref(v___y_1230_);
struct lean_results_1 _res = {v___y_1244_, v___y_1245_};
return _res;
}
else
{
lean_object* v_a_1246_; uint8_t v_tag_1247_; 
lean_dec_ref(v___f_1241_);
lean_dec_ref(v___y_1230_);
v_a_1246_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1242_, 1);
v_tag_1247_ = 1;
struct lean_results_1 _res = {v_a_1246_, v_tag_1247_};
return _res;
}
}
v___jp_1249_:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1260_ = lean_array_get_size(v___y_1255_);
v___x_1261_ = lean_nat_add(v_numIndices_1253_, v_numParams_1252_);
v___x_1262_ = lean_nat_dec_eq(v___x_1260_, v___x_1261_);
lean_dec(v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; 
lean_inc(v_mvarId_1213_);
v___x_1263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1263_, 0, v_mvarId_1213_);
v___x_1264_ = ((lean_object*)(l_Lean_Meta_generalizeIndices_x27___lam__4___closed__5));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1248_, v___x_1263_, v___x_1264_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
lean_dec(v___y_1265_);
v___y_1224_ = v___y_1250_;
v___y_1225_ = v___y_1251_;
v_numParams_1226_ = v_numParams_1252_;
v_numIndices_1227_ = v_numIndices_1253_;
v___y_1228_ = v___y_1254_;
v___y_1229_ = v___y_1255_;
v___y_1230_ = v___y_1256_;
v___y_1231_ = v___y_1257_;
v___y_1232_ = v___y_1258_;
v___y_1233_ = v___y_1259_;
goto v___jp_1223_;
}
else
{
uint8_t v_tag_1267_; 
lean_dec_ref(v___y_1256_);
lean_dec_ref(v___y_1255_);
lean_dec_ref(v___y_1254_);
lean_dec(v_numIndices_1253_);
lean_dec(v_numParams_1252_);
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
lean_dec(v_mvarId_1213_);
v_tag_1267_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1267_};
return _res;
}
}
else
{
v___y_1224_ = v___y_1250_;
v___y_1225_ = v___y_1251_;
v_numParams_1226_ = v_numParams_1252_;
v_numIndices_1227_ = v_numIndices_1253_;
v___y_1228_ = v___y_1254_;
v___y_1229_ = v___y_1255_;
v___y_1230_ = v___y_1256_;
v___y_1231_ = v___y_1257_;
v___y_1232_ = v___y_1258_;
v___y_1233_ = v___y_1259_;
goto v___jp_1223_;
}
}
v___jp_1268_:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; 
v___x_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1273_, 0, v_mvarId_1213_);
v___x_1274_ = ((lean_object*)(l_Lean_Meta_generalizeIndices_x27___lam__4___closed__9));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1248_, v___x_1273_, v___x_1274_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
lean_dec_ref(v___y_1269_);
struct lean_results_1 _res = {v___y_1275_, v___y_1276_};
return _res;
}
v___jp_1277_:
{
if (lean_ptr_tag(v_f_1278_) == 4)
{
lean_object* v_declName_1284_; lean_object* v___x_1285_; lean_object* v_env_1286_; uint8_t v___x_1287_; lean_object* v___x_1288_; 
v_declName_1284_ = lean_ctor_get(v_f_1278_, 0);
v___x_1285_ = lean_st_ref_get(v___y_1283_);
v_env_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc_ref(v_env_1286_);
lean_dec(v___x_1285_);
v___x_1287_ = 0;
v___x_1288_ = l_Lean_Environment_find_x3f(v_env_1286_, v_declName_1284_, v___x_1287_);
lean_dec_ref(v_env_1286_);
if (!lean_is_scalar(v___x_1288_))
{
lean_object* v_val_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1305_; 
v_val_1289_ = lean_ctor_get(v___x_1288_, 0);
v_isSharedCheck_1305_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1305_ == 0)
{
v___x_1291_ = v___x_1288_;
v_isShared_1292_ = v_isSharedCheck_1305_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_val_1289_);
lean_dec(v___x_1288_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1305_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
if (lean_obj_tag(v_val_1289_) == 5)
{
lean_object* v_val_1293_; lean_object* v_numParams_1294_; lean_object* v_numIndices_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v_val_1293_ = lean_ctor_get(v_val_1289_, 0);
lean_inc_ref(v_val_1293_);
lean_dec_ref_known(v_val_1289_, 1);
v_numParams_1294_ = lean_ctor_get(v_val_1293_, 1);
lean_inc(v_numParams_1294_);
v_numIndices_1295_ = lean_ctor_get(v_val_1293_, 2);
lean_inc(v_numIndices_1295_);
lean_dec_ref(v_val_1293_);
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = lean_nat_dec_lt(v___x_1296_, v_numIndices_1295_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1299_; 
lean_inc(v_mvarId_1213_);
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v_mvarId_1213_);
v___x_1299_ = v___x_1291_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_mvarId_1213_);
v___x_1299_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
lean_object* v___x_1300_; lean_object* v___y_1301_; uint8_t v___y_1302_; 
v___x_1300_ = ((lean_object*)(l_Lean_Meta_generalizeIndices_x27___lam__4___closed__13));
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_1248_, v___x_1299_, v___x_1300_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
if (v___y_1302_ == 0)
{
lean_dec(v___y_1301_);
v___y_1250_ = v___x_1287_;
v___y_1251_ = v___x_1287_;
v_numParams_1252_ = v_numParams_1294_;
v_numIndices_1253_ = v_numIndices_1295_;
v___y_1254_ = v_f_1278_;
v___y_1255_ = v_args_1279_;
v___y_1256_ = v___y_1280_;
v___y_1257_ = v___y_1281_;
v___y_1258_ = v___y_1282_;
v___y_1259_ = v___y_1283_;
goto v___jp_1249_;
}
else
{
uint8_t v_tag_1303_; 
lean_dec(v_numIndices_1295_);
lean_dec(v_numParams_1294_);
lean_dec_ref_known(v_f_1278_, 2);
lean_dec_ref(v___y_1280_);
lean_dec_ref(v_args_1279_);
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
lean_dec(v_mvarId_1213_);
v_tag_1303_ = 1;
struct lean_results_1 _res = {v___y_1301_, v_tag_1303_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1291_);
v___y_1250_ = v___x_1287_;
v___y_1251_ = v___x_1287_;
v_numParams_1252_ = v_numParams_1294_;
v_numIndices_1253_ = v_numIndices_1295_;
v___y_1254_ = v_f_1278_;
v___y_1255_ = v_args_1279_;
v___y_1256_ = v___y_1280_;
v___y_1257_ = v___y_1281_;
v___y_1258_ = v___y_1282_;
v___y_1259_ = v___y_1283_;
goto v___jp_1249_;
}
}
else
{
lean_del_object(v___x_1291_);
lean_dec(v_val_1289_);
lean_dec_ref_known(v_f_1278_, 2);
lean_dec_ref(v_args_1279_);
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
v___y_1269_ = v___y_1280_;
v___y_1270_ = v___y_1281_;
v___y_1271_ = v___y_1282_;
v___y_1272_ = v___y_1283_;
goto v___jp_1268_;
}
}
}
else
{
lean_dec_ref_known(v_f_1278_, 2);
lean_dec_ref(v_args_1279_);
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
v___y_1269_ = v___y_1280_;
v___y_1270_ = v___y_1281_;
v___y_1271_ = v___y_1282_;
v___y_1272_ = v___y_1283_;
goto v___jp_1268_;
}
}
else
{
lean_dec_ref(v_args_1279_);
lean_dec_ref(v_f_1278_);
lean_dec_ref(v_localInstances_1222_);
lean_dec_ref(v_lctx_1221_);
lean_dec(v_varName_x3f_1215_);
lean_dec_ref(v_e_1214_);
v___y_1269_ = v___y_1280_;
v___y_1270_ = v___y_1281_;
v___y_1271_ = v___y_1282_;
v___y_1272_ = v___y_1283_;
goto v___jp_1268_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___lam__4___boxed(lean_object* v_mvarId_1321_, lean_object* v_e_1322_, lean_object* v_varName_x3f_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v_res_1329_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices_x27___lam__4(v_mvarId_1321_, v_e_1322_, v_varName_x3f_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
v_res_1329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1329_, 0, _res.v0);
}
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
return v_res_1329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices_x27(lean_object* v_mvarId_1330_, lean_object* v_e_1331_, lean_object* v_varName_x3f_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v___f_1338_; 
lean_inc(v_mvarId_1330_);
v___f_1338_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeIndices_x27___lam__4___boxed), 8, 3);
lean_closure_set(v___f_1338_, 0, v_mvarId_1330_);
lean_closure_set(v___f_1338_, 1, v_e_1331_);
lean_closure_set(v___f_1338_, 2, v_varName_x3f_1332_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_1330_, v___f_1338_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices_x27___boxed(lean_object* v_mvarId_1341_, lean_object* v_e_1342_, lean_object* v_varName_x3f_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v_res_1349_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices_x27(v_mvarId_1341_, v_e_1342_, v_varName_x3f_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v_res_1349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1349_, 0, _res.v0);
}
lean_dec(v_a_1347_);
lean_dec_ref(v_a_1346_);
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
return v_res_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices___lam__0(lean_object* v_fvarId_1350_, lean_object* v_mvarId_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
lean_object* v___y_1357_; uint8_t v___y_1358_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_1350_, v___y_1352_, v___y_1354_, v___y_1355_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
lean_inc(v___y_1357_);
v___x_1359_ = l_Lean_LocalDecl_toExpr(v___y_1357_);
v___x_1360_ = l_Lean_LocalDecl_userName(v___y_1357_);
lean_dec(v___y_1357_);
v___x_1361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
return l_Lean_Meta_generalizeIndices_x27(v_mvarId_1351_, v___x_1359_, v___x_1361_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
}
else
{
uint8_t v_tag_1364_; 
lean_dec(v_mvarId_1351_);
v_tag_1364_ = 1;
struct lean_results_1 _res = {v___y_1357_, v_tag_1364_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices___lam__0___boxed(lean_object* v_fvarId_1365_, lean_object* v_mvarId_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v_res_1372_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices___lam__0(v_fvarId_1365_, v_mvarId_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_);
v_res_1372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1372_, 0, _res.v0);
}
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1367_);
return v_res_1372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_generalizeIndices(lean_object* v_mvarId_1373_, lean_object* v_fvarId_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_){
_start:
{
lean_object* v___f_1380_; 
lean_inc(v_mvarId_1373_);
v___f_1380_ = lean_alloc_closure((void*)(l_Lean_Meta_generalizeIndices___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1380_, 0, v_fvarId_1374_);
lean_closure_set(v___f_1380_, 1, v_mvarId_1373_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_1373_, v___f_1380_, v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_generalizeIndices___boxed(lean_object* v_mvarId_1383_, lean_object* v_fvarId_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_){
_start:
{
lean_object* v_res_1390_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices(v_mvarId_1383_, v_fvarId_1384_, v_a_1385_, v_a_1386_, v_a_1387_, v_a_1388_);
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
lean_dec(v_a_1388_);
lean_dec_ref(v_a_1387_);
lean_dec(v_a_1386_);
lean_dec_ref(v_a_1385_);
return v_res_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f(lean_object* v_majorFVarId_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v___x_1401_; lean_object* v_env_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1401_ = lean_st_ref_get(v_a_1396_);
v_env_1405_ = lean_ctor_get(v___x_1401_, 0);
lean_inc_ref(v_env_1405_);
lean_dec(v___x_1401_);
v___x_1406_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__5));
v___x_1407_ = 1;
v___x_1408_ = l_Lean_Environment_contains(v_env_1405_, v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
lean_dec_ref(v_env_1405_);
lean_dec(v_majorFVarId_1392_);
goto v___jp_1402_;
}
else
{
lean_object* v___x_1409_; uint8_t v___x_1410_; 
v___x_1409_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkEqAndProof___closed__1));
v___x_1410_ = l_Lean_Environment_contains(v_env_1405_, v___x_1409_, v___x_1408_);
if (v___x_1410_ == 0)
{
lean_dec_ref(v_env_1405_);
lean_dec(v_majorFVarId_1392_);
goto v___jp_1402_;
}
else
{
uint8_t v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; 
v___x_1411_ = 0;
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_majorFVarId_1392_, v_a_1393_, v_a_1395_, v_a_1396_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
if (v___y_1413_ == 0)
{
lean_object* v_f_1415_; lean_object* v_args_1416_; lean_object* v___y_1417_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = l_Lean_LocalDecl_type(v___y_1412_);
v___x_1452_ = lean_whnf(v___x_1451_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_ptr_tag(v___x_1452_) == 0)
{
lean_object* v_a_1453_; lean_object* v___x_1454_; uint8_t v___x_1455_; 
v_a_1453_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_a_1453_);
lean_dec_ref_known(v___x_1452_, 1);
v___x_1454_ = l_Lean_Expr_getAppFn(v_a_1453_);
v___x_1455_ = l_Lean_Expr_isApp(v_a_1453_);
if (v___x_1455_ == 0)
{
lean_object* v___x_1456_; 
lean_dec(v_a_1453_);
v___x_1456_ = ((lean_object*)(l_Lean_Meta_getInductiveUniverseAndParams___closed__0));
v_f_1415_ = v___x_1454_;
v_args_1416_ = v___x_1456_;
v___y_1417_ = v_a_1396_;
goto v___jp_1414_;
}
else
{
lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = l_Lean_Expr_getAppNumArgs(v_a_1453_);
v___x_1458_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1457_, v_a_1453_);
lean_dec(v_a_1453_);
lean_dec(v___x_1457_);
v_f_1415_ = v___x_1454_;
v_args_1416_ = v___x_1458_;
v___y_1417_ = v_a_1396_;
goto v___jp_1414_;
}
}
else
{
lean_object* v_a_1459_; uint8_t v_tag_1460_; 
lean_dec(v___y_1412_);
lean_dec_ref(v_env_1405_);
v_a_1459_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_a_1459_);
lean_dec_ref_known(v___x_1452_, 1);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v_a_1459_, v_tag_1460_};
return _res;
}
v___jp_1414_:
{
if (lean_ptr_tag(v_f_1415_) == 4)
{
lean_object* v_declName_1418_; lean_object* v___x_1419_; lean_object* v_env_1420_; lean_object* v___x_1421_; 
v_declName_1418_ = lean_ctor_get(v_f_1415_, 0);
v___x_1419_ = lean_st_ref_get(v___y_1417_);
v_env_1420_ = lean_ctor_get(v___x_1419_, 0);
lean_inc_ref(v_env_1420_);
lean_dec(v___x_1419_);
v___x_1421_ = l_Lean_Environment_find_x3f(v_env_1420_, v_declName_1418_, v___x_1411_);
lean_dec_ref(v_env_1420_);
if (!lean_is_scalar(v___x_1421_))
{
lean_object* v_val_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1450_; 
v_val_1422_ = lean_ctor_get(v___x_1421_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1424_ = v___x_1421_;
v_isShared_1425_ = v_isSharedCheck_1450_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_val_1422_);
lean_dec(v___x_1421_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1450_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
if (lean_obj_tag(v_val_1422_) == 5)
{
lean_object* v_val_1426_; lean_object* v_toConstantVal_1427_; lean_object* v_numParams_1428_; lean_object* v_numIndices_1429_; lean_object* v_ctors_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v_val_1426_ = lean_ctor_get(v_val_1422_, 0);
lean_inc_ref(v_val_1426_);
lean_dec_ref_known(v_val_1422_, 1);
v_toConstantVal_1427_ = lean_ctor_get(v_val_1426_, 0);
v_numParams_1428_ = lean_ctor_get(v_val_1426_, 1);
v_numIndices_1429_ = lean_ctor_get(v_val_1426_, 2);
v_ctors_1430_ = lean_ctor_get(v_val_1426_, 4);
v___x_1431_ = lean_array_get_size(v_args_1416_);
v___x_1432_ = lean_nat_add(v_numIndices_1429_, v_numParams_1428_);
v___x_1433_ = lean_nat_dec_eq(v___x_1431_, v___x_1432_);
lean_dec(v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; uint8_t v_tag_1435_; 
lean_dec_ref(v_val_1426_);
lean_del_object(v___x_1424_);
lean_dec_ref_known(v_f_1415_, 2);
lean_dec_ref(v_args_1416_);
lean_dec(v___y_1412_);
lean_dec_ref(v_env_1405_);
v___x_1434_ = lean_box(0);
v_tag_1435_ = 0;
struct lean_results_1 _res = {v___x_1434_, v_tag_1435_};
return _res;
}
else
{
lean_object* v_name_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___x_1439_; 
v_name_1436_ = lean_ctor_get(v_toConstantVal_1427_, 0);
v___x_1437_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f___closed__0));
lean_inc(v_name_1436_);
v___x_1438_ = l_Lean_Name_str___override(v_name_1436_, v___x_1437_);
v___x_1439_ = l_Lean_Environment_contains(v_env_1405_, v___x_1438_, v___x_1407_);
lean_dec(v___x_1438_);
lean_dec_ref(v_env_1405_);
if (v___x_1439_ == 0)
{
lean_object* v___x_1440_; uint8_t v_tag_1441_; 
lean_dec_ref(v_val_1426_);
lean_del_object(v___x_1424_);
lean_dec_ref_known(v_f_1415_, 2);
lean_dec_ref(v_args_1416_);
lean_dec(v___y_1412_);
v___x_1440_ = lean_box(0);
v_tag_1441_ = 0;
struct lean_results_1 _res = {v___x_1440_, v_tag_1441_};
return _res;
}
else
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1447_; 
v___x_1442_ = l_List_lengthTR___redArg(v_ctors_1430_);
v___x_1443_ = lean_nat_sub(v___x_1431_, v_numIndices_1429_);
v___x_1444_ = l_Array_extract___redArg(v_args_1416_, v___x_1443_, v___x_1431_);
v___x_1445_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1445_, 0, v_val_1426_);
lean_ctor_set(v___x_1445_, 1, v___x_1442_);
lean_ctor_set(v___x_1445_, 2, v___y_1412_);
lean_ctor_set(v___x_1445_, 3, v_f_1415_);
lean_ctor_set(v___x_1445_, 4, v_args_1416_);
lean_ctor_set(v___x_1445_, 5, v___x_1444_);
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 0, v___x_1445_);
v___x_1447_ = v___x_1424_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1445_);
v___x_1447_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
uint8_t v_tag_1448_; 
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___x_1447_, v_tag_1448_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1424_);
lean_dec(v_val_1422_);
lean_dec_ref_known(v_f_1415_, 2);
lean_dec_ref(v_args_1416_);
lean_dec(v___y_1412_);
lean_dec_ref(v_env_1405_);
goto v___jp_1398_;
}
}
}
else
{
lean_dec_ref_known(v_f_1415_, 2);
lean_dec_ref(v_args_1416_);
lean_dec(v___y_1412_);
lean_dec_ref(v_env_1405_);
goto v___jp_1398_;
}
}
else
{
lean_dec_ref(v_args_1416_);
lean_dec_ref(v_f_1415_);
lean_dec(v___y_1412_);
lean_dec_ref(v_env_1405_);
goto v___jp_1398_;
}
}
}
else
{
uint8_t v_tag_1461_; 
lean_dec_ref(v_env_1405_);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1412_, v_tag_1461_};
return _res;
}
}
}
v___jp_1398_:
{
lean_object* v___x_1399_; uint8_t v_tag_1400_; 
v___x_1399_ = lean_box(0);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v___x_1399_, v_tag_1400_};
return _res;
}
v___jp_1402_:
{
lean_object* v___x_1403_; uint8_t v_tag_1404_; 
v___x_1403_ = lean_box(0);
v_tag_1404_ = 0;
struct lean_results_1 _res = {v___x_1403_, v_tag_1404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f___boxed(lean_object* v_majorFVarId_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v_res_1468_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f(v_majorFVarId_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_);
v_res_1468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1468_, 0, _res.v0);
}
lean_dec(v_a_1466_);
lean_dec_ref(v_a_1465_);
lean_dec(v_a_1464_);
lean_dec_ref(v_a_1463_);
return v_res_1468_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg(lean_object* v___x_1469_, lean_object* v_i_1470_, lean_object* v_n_1471_, lean_object* v_i_1472_){
_start:
{
lean_object* v_zero_1473_; uint8_t v_isZero_1474_; 
v_zero_1473_ = lean_unsigned_to_nat(0u);
v_isZero_1474_ = lean_nat_dec_eq(v_i_1472_, v_zero_1473_);
if (v_isZero_1474_ == 1)
{
uint8_t v___x_1475_; 
lean_dec(v_i_1472_);
v___x_1475_ = 0;
return v___x_1475_;
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___x_1476_ = lean_nat_sub(v_n_1471_, v_i_1472_);
v___x_1477_ = lean_array_fget_borrowed(v___x_1469_, v_i_1470_);
v___x_1478_ = lean_array_fget_borrowed(v___x_1469_, v___x_1476_);
lean_dec(v___x_1476_);
v___x_1479_ = lean_expr_eqv(v___x_1477_, v___x_1478_);
if (v___x_1479_ == 0)
{
lean_object* v_one_1480_; lean_object* v_n_1481_; 
v_one_1480_ = lean_unsigned_to_nat(1u);
v_n_1481_ = lean_nat_sub(v_i_1472_, v_one_1480_);
lean_dec(v_i_1472_);
v_i_1472_ = v_n_1481_;
goto _start;
}
else
{
lean_dec(v_i_1472_);
return v___x_1479_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg___boxed(lean_object* v___x_1483_, lean_object* v_i_1484_, lean_object* v_n_1485_, lean_object* v_i_1486_){
_start:
{
uint8_t v_res_1487_; lean_object* v_r_1488_; 
v_res_1487_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg(v___x_1483_, v_i_1484_, v_n_1485_, v_i_1486_);
lean_dec(v_n_1485_);
lean_dec(v_i_1484_);
lean_dec_ref(v___x_1483_);
v_r_1488_ = lean_box(v_res_1487_);
return v_r_1488_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg(lean_object* v___x_1489_, lean_object* v_n_1490_, lean_object* v_i_1491_){
_start:
{
lean_object* v_zero_1492_; uint8_t v_isZero_1493_; 
v_zero_1492_ = lean_unsigned_to_nat(0u);
v_isZero_1493_ = lean_nat_dec_eq(v_i_1491_, v_zero_1492_);
if (v_isZero_1493_ == 1)
{
uint8_t v___x_1494_; 
lean_dec(v_i_1491_);
v___x_1494_ = 0;
return v___x_1494_;
}
else
{
lean_object* v___x_1495_; uint8_t v___x_1496_; 
v___x_1495_ = lean_nat_sub(v_n_1490_, v_i_1491_);
lean_inc(v___x_1495_);
v___x_1496_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg(v___x_1489_, v___x_1495_, v___x_1495_, v___x_1495_);
lean_dec(v___x_1495_);
if (v___x_1496_ == 0)
{
lean_object* v_one_1497_; lean_object* v_n_1498_; 
v_one_1497_ = lean_unsigned_to_nat(1u);
v_n_1498_ = lean_nat_sub(v_i_1491_, v_one_1497_);
lean_dec(v_i_1491_);
v_i_1491_ = v_n_1498_;
goto _start;
}
else
{
lean_dec(v_i_1491_);
return v___x_1496_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg___boxed(lean_object* v___x_1500_, lean_object* v_n_1501_, lean_object* v_i_1502_){
_start:
{
uint8_t v_res_1503_; lean_object* v_r_1504_; 
v_res_1503_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg(v___x_1500_, v_n_1501_, v_i_1502_);
lean_dec(v_n_1501_);
lean_dec_ref(v___x_1500_);
v_r_1504_ = lean_box(v_res_1503_);
return v_r_1504_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__5(lean_object* v___x_1505_, lean_object* v_as_1506_, size_t v_i_1507_, size_t v_stop_1508_){
_start:
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_usize_dec_eq(v_i_1507_, v_stop_1508_);
if (v___x_1509_ == 0)
{
uint8_t v___x_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1510_ = 1;
v___x_1511_ = lean_array_uget_borrowed(v_as_1506_, v_i_1507_);
v___x_1512_ = l_Lean_Expr_isFVar(v___x_1511_);
if (v___x_1512_ == 0)
{
return v___x_1510_;
}
else
{
lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1513_ = lean_unsigned_to_nat(0u);
v___x_1514_ = lean_nat_dec_eq(v___x_1505_, v___x_1513_);
if (v___x_1514_ == 0)
{
size_t v___x_1515_; size_t v___x_1516_; 
v___x_1515_ = ((size_t)1ULL);
v___x_1516_ = lean_usize_add(v_i_1507_, v___x_1515_);
v_i_1507_ = v___x_1516_;
goto _start;
}
else
{
return v___x_1510_;
}
}
}
else
{
uint8_t v___x_1518_; 
v___x_1518_ = 0;
return v___x_1518_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__5___boxed(lean_object* v___x_1519_, lean_object* v_as_1520_, lean_object* v_i_1521_, lean_object* v_stop_1522_){
_start:
{
size_t v_i_boxed_1523_; size_t v_stop_boxed_1524_; uint8_t v_res_1525_; lean_object* v_r_1526_; 
v_i_boxed_1523_ = lean_unbox_usize(v_i_1521_);
lean_dec(v_i_1521_);
v_stop_boxed_1524_ = lean_unbox_usize(v_stop_1522_);
lean_dec(v_stop_1522_);
v_res_1525_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__5(v___x_1519_, v_as_1520_, v_i_boxed_1523_, v_stop_boxed_1524_);
lean_dec_ref(v_as_1520_);
lean_dec(v___x_1519_);
v_r_1526_ = lean_box(v_res_1525_);
return v_r_1526_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__2(lean_object* v_fvarId_1527_, uint8_t v___x_1528_, lean_object* v_as_1529_, size_t v_i_1530_, size_t v_stop_1531_){
_start:
{
uint8_t v___x_1532_; 
v___x_1532_ = lean_usize_dec_eq(v_i_1530_, v_stop_1531_);
if (v___x_1532_ == 0)
{
uint8_t v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1533_ = 1;
v___x_1534_ = lean_array_uget_borrowed(v_as_1529_, v_i_1530_);
v___x_1535_ = l_Lean_Expr_fvarId_x21(v___x_1534_);
v___x_1536_ = l_Lean_instBEqFVarId_beq(v___x_1535_, v_fvarId_1527_);
lean_dec(v___x_1535_);
if (v___x_1536_ == 0)
{
if (v___x_1528_ == 0)
{
size_t v___x_1537_; size_t v___x_1538_; 
v___x_1537_ = ((size_t)1ULL);
v___x_1538_ = lean_usize_add(v_i_1530_, v___x_1537_);
v_i_1530_ = v___x_1538_;
goto _start;
}
else
{
return v___x_1533_;
}
}
else
{
return v___x_1533_;
}
}
else
{
uint8_t v___x_1540_; 
v___x_1540_ = 0;
return v___x_1540_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__2___boxed(lean_object* v_fvarId_1541_, lean_object* v___x_1542_, lean_object* v_as_1543_, lean_object* v_i_1544_, lean_object* v_stop_1545_){
_start:
{
uint8_t v___x_6259__boxed_1546_; size_t v_i_boxed_1547_; size_t v_stop_boxed_1548_; uint8_t v_res_1549_; lean_object* v_r_1550_; 
v___x_6259__boxed_1546_ = lean_unbox(v___x_1542_);
v_i_boxed_1547_ = lean_unbox_usize(v_i_1544_);
lean_dec(v_i_1544_);
v_stop_boxed_1548_ = lean_unbox_usize(v_stop_1545_);
lean_dec(v_stop_1545_);
v_res_1549_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__2(v_fvarId_1541_, v___x_6259__boxed_1546_, v_as_1543_, v_i_boxed_1547_, v_stop_boxed_1548_);
lean_dec_ref(v_as_1543_);
lean_dec(v_fvarId_1541_);
v_r_1550_ = lean_box(v_res_1549_);
return v_r_1550_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__1(lean_object* v___x_1551_, lean_object* v___x_1552_, uint8_t v___x_1553_, lean_object* v___x_1554_, lean_object* v_fvarId_1555_){
_start:
{
uint8_t v___x_1556_; lean_object* v___y_1558_; 
v___x_1556_ = lean_nat_dec_lt(v___x_1551_, v___x_1552_);
if (v___x_1556_ == 0)
{
uint8_t v___x_1563_; 
lean_dec(v___x_1552_);
v___x_1563_ = 1;
return v___x_1563_;
}
else
{
lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1564_ = lean_array_get_size(v___x_1554_);
v___x_1565_ = lean_nat_dec_le(v___x_1552_, v___x_1564_);
if (v___x_1565_ == 0)
{
lean_dec(v___x_1552_);
v___y_1558_ = v___x_1564_;
goto v___jp_1557_;
}
else
{
v___y_1558_ = v___x_1552_;
goto v___jp_1557_;
}
}
v___jp_1557_:
{
uint8_t v___x_1559_; 
v___x_1559_ = lean_nat_dec_lt(v___x_1551_, v___y_1558_);
if (v___x_1559_ == 0)
{
lean_dec(v___y_1558_);
return v___x_1556_;
}
else
{
size_t v___x_1560_; size_t v___x_1561_; uint8_t v___x_1562_; 
v___x_1560_ = ((size_t)0ULL);
v___x_1561_ = lean_usize_of_nat(v___y_1558_);
lean_dec(v___y_1558_);
v___x_1562_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__2(v_fvarId_1555_, v___x_1553_, v___x_1554_, v___x_1560_, v___x_1561_);
if (v___x_1562_ == 0)
{
return v___x_1559_;
}
else
{
return v___x_1553_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__1___boxed(lean_object* v___x_1566_, lean_object* v___x_1567_, lean_object* v___x_1568_, lean_object* v___x_1569_, lean_object* v_fvarId_1570_){
_start:
{
uint8_t v___x_6282__boxed_1571_; uint8_t v_res_1572_; lean_object* v_r_1573_; 
v___x_6282__boxed_1571_ = lean_unbox(v___x_1568_);
v_res_1572_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__1(v___x_1566_, v___x_1567_, v___x_6282__boxed_1571_, v___x_1569_, v_fvarId_1570_);
lean_dec(v_fvarId_1570_);
lean_dec_ref(v___x_1569_);
lean_dec(v___x_1566_);
v_r_1573_ = lean_box(v_res_1572_);
return v_r_1573_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__3(lean_object* v___x_1574_, lean_object* v_as_1575_, size_t v_i_1576_, size_t v_stop_1577_){
_start:
{
uint8_t v___x_1578_; 
v___x_1578_ = lean_usize_dec_eq(v_i_1576_, v_stop_1577_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1579_ = lean_array_uget_borrowed(v_as_1575_, v_i_1576_);
v___x_1580_ = l_Lean_Expr_fvarId_x21(v___x_1579_);
v___x_1581_ = l_Lean_instBEqFVarId_beq(v___x_1574_, v___x_1580_);
lean_dec(v___x_1580_);
if (v___x_1581_ == 0)
{
size_t v___x_1582_; size_t v___x_1583_; 
v___x_1582_ = ((size_t)1ULL);
v___x_1583_ = lean_usize_add(v_i_1576_, v___x_1582_);
v_i_1576_ = v___x_1583_;
goto _start;
}
else
{
return v___x_1581_;
}
}
else
{
uint8_t v___x_1585_; 
v___x_1585_ = 0;
return v___x_1585_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__3___boxed(lean_object* v___x_1586_, lean_object* v_as_1587_, lean_object* v_i_1588_, lean_object* v_stop_1589_){
_start:
{
size_t v_i_boxed_1590_; size_t v_stop_boxed_1591_; uint8_t v_res_1592_; lean_object* v_r_1593_; 
v_i_boxed_1590_ = lean_unbox_usize(v_i_1588_);
lean_dec(v_i_1588_);
v_stop_boxed_1591_ = lean_unbox_usize(v_stop_1589_);
lean_dec(v_stop_1589_);
v_res_1592_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__3(v___x_1586_, v_as_1587_, v_i_boxed_1590_, v_stop_boxed_1591_);
lean_dec_ref(v_as_1587_);
lean_dec(v___x_1586_);
v_r_1593_ = lean_box(v_res_1592_);
return v_r_1593_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__0(uint8_t v___x_1594_, lean_object* v_x_1595_){
_start:
{
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__0___boxed(lean_object* v___x_1596_, lean_object* v_x_1597_){
_start:
{
uint8_t v___x_6331__boxed_1598_; uint8_t v_res_1599_; lean_object* v_r_1600_; 
v___x_6331__boxed_1598_ = lean_unbox(v___x_1596_);
v_res_1599_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__0(v___x_6331__boxed_1598_, v_x_1597_);
lean_dec(v_x_1597_);
v_r_1600_ = lean_box(v_res_1599_);
return v_r_1600_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; 
v___x_1601_ = lean_box(0);
v___x_1602_ = lean_unsigned_to_nat(16u);
v___x_1603_ = lean_mk_array(v___x_1602_, v___x_1601_);
return v___x_1603_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1604_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__0);
v___x_1605_ = lean_unsigned_to_nat(0u);
v___x_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
lean_ctor_set(v___x_1606_, 1, v___x_1604_);
return v___x_1606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg(uint8_t v___x_1607_, lean_object* v___x_1608_, lean_object* v___x_1609_, lean_object* v_ctx_1610_, lean_object* v_as_1611_, size_t v_i_1612_, size_t v_stop_1613_, lean_object* v___y_1614_){
_start:
{
uint8_t v___x_1616_; 
v___x_1616_ = lean_usize_dec_eq(v_i_1612_, v_stop_1613_);
if (v___x_1616_ == 0)
{
uint8_t v___x_1617_; uint8_t v_a_1619_; uint8_t v_a_1627_; uint8_t v_fst_1631_; lean_object* v_mctx_1632_; lean_object* v___y_1648_; uint8_t v_fst_1654_; lean_object* v_snd_1655_; lean_object* v___y_1672_; uint8_t v_fst_1677_; lean_object* v_mctx_1678_; lean_object* v___y_1694_; lean_object* v___x_1699_; 
v___x_1617_ = 1;
v___x_1699_ = lean_array_uget_borrowed(v_as_1611_, v_i_1612_);
if (!lean_is_scalar(v___x_1699_))
{
lean_object* v_val_1700_; lean_object* v_majorDecl_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v_val_1700_ = lean_ctor_get(v___x_1699_, 0);
v_majorDecl_1701_ = lean_ctor_get(v_ctx_1610_, 2);
v___x_1702_ = l_Lean_LocalDecl_fvarId(v_val_1700_);
v___x_1703_ = l_Lean_LocalDecl_fvarId(v_majorDecl_1701_);
v___x_1704_ = l_Lean_instBEqFVarId_beq(v___x_1702_, v___x_1703_);
lean_dec(v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___f_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___f_1709_; lean_object* v___y_1711_; lean_object* v_snd_1712_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___y_1756_; uint8_t v___x_1761_; 
v___x_1705_ = lean_box(v___x_1607_);
v___f_1706_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1706_, 0, v___x_1705_);
v___x_1707_ = lean_unsigned_to_nat(0u);
v___x_1708_ = lean_box(v___x_1607_);
lean_inc_ref(v___x_1608_);
lean_inc(v___x_1609_);
v___f_1709_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_1709_, 0, v___x_1707_);
lean_closure_set(v___f_1709_, 1, v___x_1609_);
lean_closure_set(v___f_1709_, 2, v___x_1708_);
lean_closure_set(v___f_1709_, 3, v___x_1608_);
v___x_1761_ = lean_nat_dec_lt(v___x_1707_, v___x_1609_);
if (v___x_1761_ == 0)
{
lean_dec(v___x_1702_);
goto v___jp_1725_;
}
else
{
lean_object* v___x_1762_; uint8_t v___x_1763_; 
v___x_1762_ = lean_array_get_size(v___x_1608_);
v___x_1763_ = lean_nat_dec_le(v___x_1609_, v___x_1762_);
if (v___x_1763_ == 0)
{
v___y_1756_ = v___x_1762_;
goto v___jp_1755_;
}
else
{
lean_inc(v___x_1609_);
v___y_1756_ = v___x_1609_;
goto v___jp_1755_;
}
}
v___jp_1710_:
{
uint8_t v___x_1713_; 
v___x_1713_ = l_Lean_Expr_hasFVar(v___y_1711_);
if (v___x_1713_ == 0)
{
uint8_t v___x_1714_; 
v___x_1714_ = l_Lean_Expr_hasMVar(v___y_1711_);
if (v___x_1714_ == 0)
{
lean_dec_ref(v___y_1711_);
lean_dec_ref(v___f_1709_);
lean_dec_ref(v___f_1706_);
v_fst_1654_ = v___x_1714_;
v_snd_1655_ = v_snd_1712_;
goto v___jp_1653_;
}
else
{
lean_object* v___x_1715_; 
v___x_1715_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v___y_1711_, v_snd_1712_);
v___y_1672_ = v___x_1715_;
goto v___jp_1671_;
}
}
else
{
lean_object* v___x_1716_; 
v___x_1716_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v___y_1711_, v_snd_1712_);
v___y_1672_ = v___x_1716_;
goto v___jp_1671_;
}
}
v___jp_1717_:
{
lean_object* v_fst_1720_; uint8_t v___x_1721_; 
v_fst_1720_ = lean_ctor_get(v___y_1719_, 0);
v___x_1721_ = lean_unbox(v_fst_1720_);
if (v___x_1721_ == 0)
{
lean_object* v_snd_1722_; 
v_snd_1722_ = lean_ctor_get(v___y_1719_, 1);
lean_inc(v_snd_1722_);
lean_dec_ref(v___y_1719_);
v___y_1711_ = v___y_1718_;
v_snd_1712_ = v_snd_1722_;
goto v___jp_1710_;
}
else
{
lean_object* v_snd_1723_; uint8_t v___x_1724_; 
lean_inc(v_fst_1720_);
lean_dec_ref(v___y_1718_);
lean_dec_ref(v___f_1709_);
lean_dec_ref(v___f_1706_);
v_snd_1723_ = lean_ctor_get(v___y_1719_, 1);
lean_inc(v_snd_1723_);
lean_dec_ref(v___y_1719_);
v___x_1724_ = lean_unbox(v_fst_1720_);
lean_dec(v_fst_1720_);
v_fst_1654_ = v___x_1724_;
v_snd_1655_ = v_snd_1723_;
goto v___jp_1653_;
}
}
v___jp_1725_:
{
if (lean_obj_tag(v_val_1700_) == 0)
{
lean_object* v_type_1726_; lean_object* v___x_1727_; lean_object* v_mctx_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v___x_1731_; 
v_type_1726_ = lean_ctor_get(v_val_1700_, 3);
v___x_1727_ = lean_st_ref_get(v___y_1614_);
v_mctx_1728_ = lean_ctor_get(v___x_1727_, 0);
lean_inc_ref_n(v_mctx_1728_, 2);
lean_dec(v___x_1727_);
v___x_1729_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
lean_ctor_set(v___x_1730_, 1, v_mctx_1728_);
v___x_1731_ = l_Lean_Expr_hasFVar(v_type_1726_);
if (v___x_1731_ == 0)
{
uint8_t v___x_1732_; 
v___x_1732_ = l_Lean_Expr_hasMVar(v_type_1726_);
if (v___x_1732_ == 0)
{
lean_dec_ref_known(v___x_1730_, 2);
lean_dec_ref(v___f_1709_);
lean_dec_ref(v___f_1706_);
v_fst_1677_ = v___x_1732_;
v_mctx_1678_ = v_mctx_1728_;
goto v___jp_1676_;
}
else
{
lean_object* v___x_1733_; 
lean_dec_ref(v_mctx_1728_);
lean_inc_ref(v_type_1726_);
v___x_1733_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v_type_1726_, v___x_1730_);
v___y_1694_ = v___x_1733_;
goto v___jp_1693_;
}
}
else
{
lean_object* v___x_1734_; 
lean_dec_ref(v_mctx_1728_);
lean_inc_ref(v_type_1726_);
v___x_1734_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v_type_1726_, v___x_1730_);
v___y_1694_ = v___x_1734_;
goto v___jp_1693_;
}
}
else
{
uint8_t v_nondep_1735_; 
v_nondep_1735_ = lean_ctor_get_uint8(v_val_1700_, sizeof(void*)*5);
if (v_nondep_1735_ == 0)
{
lean_object* v_type_1736_; lean_object* v_value_1737_; lean_object* v___x_1738_; lean_object* v_mctx_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v_type_1736_ = lean_ctor_get(v_val_1700_, 3);
v_value_1737_ = lean_ctor_get(v_val_1700_, 4);
v___x_1738_ = lean_st_ref_get(v___y_1614_);
v_mctx_1739_ = lean_ctor_get(v___x_1738_, 0);
lean_inc_ref(v_mctx_1739_);
lean_dec(v___x_1738_);
v___x_1740_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1);
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
lean_ctor_set(v___x_1741_, 1, v_mctx_1739_);
v___x_1742_ = l_Lean_Expr_hasFVar(v_type_1736_);
if (v___x_1742_ == 0)
{
uint8_t v___x_1743_; 
v___x_1743_ = l_Lean_Expr_hasMVar(v_type_1736_);
if (v___x_1743_ == 0)
{
lean_inc_ref(v_value_1737_);
v___y_1711_ = v_value_1737_;
v_snd_1712_ = v___x_1741_;
goto v___jp_1710_;
}
else
{
lean_object* v___x_1744_; 
lean_inc_ref(v_type_1736_);
lean_inc_ref(v___f_1706_);
lean_inc_ref(v___f_1709_);
v___x_1744_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v_type_1736_, v___x_1741_);
lean_inc_ref(v_value_1737_);
v___y_1718_ = v_value_1737_;
v___y_1719_ = v___x_1744_;
goto v___jp_1717_;
}
}
else
{
lean_object* v___x_1745_; 
lean_inc_ref(v_type_1736_);
lean_inc_ref(v___f_1706_);
lean_inc_ref(v___f_1709_);
v___x_1745_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v_type_1736_, v___x_1741_);
lean_inc_ref(v_value_1737_);
v___y_1718_ = v_value_1737_;
v___y_1719_ = v___x_1745_;
goto v___jp_1717_;
}
}
else
{
lean_object* v_type_1746_; lean_object* v___x_1747_; lean_object* v_mctx_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; 
v_type_1746_ = lean_ctor_get(v_val_1700_, 3);
v___x_1747_ = lean_st_ref_get(v___y_1614_);
v_mctx_1748_ = lean_ctor_get(v___x_1747_, 0);
lean_inc_ref_n(v_mctx_1748_, 2);
lean_dec(v___x_1747_);
v___x_1749_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___closed__1);
v___x_1750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1749_);
lean_ctor_set(v___x_1750_, 1, v_mctx_1748_);
v___x_1751_ = l_Lean_Expr_hasFVar(v_type_1746_);
if (v___x_1751_ == 0)
{
uint8_t v___x_1752_; 
v___x_1752_ = l_Lean_Expr_hasMVar(v_type_1746_);
if (v___x_1752_ == 0)
{
lean_dec_ref_known(v___x_1750_, 2);
lean_dec_ref(v___f_1709_);
lean_dec_ref(v___f_1706_);
v_fst_1631_ = v___x_1752_;
v_mctx_1632_ = v_mctx_1748_;
goto v___jp_1630_;
}
else
{
lean_object* v___x_1753_; 
lean_dec_ref(v_mctx_1748_);
lean_inc_ref(v_type_1746_);
v___x_1753_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v_type_1746_, v___x_1750_);
v___y_1648_ = v___x_1753_;
goto v___jp_1647_;
}
}
else
{
lean_object* v___x_1754_; 
lean_dec_ref(v_mctx_1748_);
lean_inc_ref(v_type_1746_);
v___x_1754_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1709_, v___f_1706_, v_type_1746_, v___x_1750_);
v___y_1648_ = v___x_1754_;
goto v___jp_1647_;
}
}
}
}
v___jp_1755_:
{
uint8_t v___x_1757_; 
v___x_1757_ = lean_nat_dec_lt(v___x_1707_, v___y_1756_);
if (v___x_1757_ == 0)
{
lean_dec(v___y_1756_);
lean_dec(v___x_1702_);
goto v___jp_1725_;
}
else
{
size_t v___x_1758_; size_t v___x_1759_; uint8_t v___x_1760_; 
v___x_1758_ = ((size_t)0ULL);
v___x_1759_ = lean_usize_of_nat(v___y_1756_);
lean_dec(v___y_1756_);
v___x_1760_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__3(v___x_1702_, v___x_1608_, v___x_1758_, v___x_1759_);
lean_dec(v___x_1702_);
if (v___x_1760_ == 0)
{
goto v___jp_1725_;
}
else
{
lean_dec_ref(v___f_1709_);
lean_dec_ref(v___f_1706_);
v_a_1619_ = v___x_1607_;
goto v___jp_1618_;
}
}
}
}
else
{
lean_dec(v___x_1702_);
v_a_1619_ = v___x_1607_;
goto v___jp_1618_;
}
}
else
{
v_a_1619_ = v___x_1607_;
goto v___jp_1618_;
}
v___jp_1618_:
{
if (v_a_1619_ == 0)
{
size_t v___x_1620_; size_t v___x_1621_; 
v___x_1620_ = ((size_t)1ULL);
v___x_1621_ = lean_usize_add(v_i_1612_, v___x_1620_);
v_i_1612_ = v___x_1621_;
goto _start;
}
else
{
uint8_t v_tag_1624_; lean_object* v___x_1625_; 
lean_dec(v___x_1609_);
lean_dec_ref(v___x_1608_);
v_tag_1624_ = 0;
v___x_1625_ = lean_box(v___x_1617_);
struct lean_results_1 _res = {v___x_1625_, v_tag_1624_};
return _res;
}
}
v___jp_1626_:
{
if (v_a_1627_ == 0)
{
uint8_t v_tag_1628_; lean_object* v___x_1629_; 
lean_dec(v___x_1609_);
lean_dec_ref(v___x_1608_);
v_tag_1628_ = 0;
v___x_1629_ = lean_box(v___x_1617_);
struct lean_results_1 _res = {v___x_1629_, v_tag_1628_};
return _res;
}
else
{
v_a_1619_ = v___x_1607_;
goto v___jp_1618_;
}
}
v___jp_1630_:
{
lean_object* v___x_1633_; lean_object* v_cache_1634_; lean_object* v_zetaDeltaFVarIds_1635_; lean_object* v_postponed_1636_; lean_object* v_diag_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1645_; 
v___x_1633_ = lean_st_ref_take(v___y_1614_);
v_cache_1634_ = lean_ctor_get(v___x_1633_, 1);
v_zetaDeltaFVarIds_1635_ = lean_ctor_get(v___x_1633_, 2);
v_postponed_1636_ = lean_ctor_get(v___x_1633_, 3);
v_diag_1637_ = lean_ctor_get(v___x_1633_, 4);
v_isSharedCheck_1645_ = !lean_is_exclusive(v___x_1633_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v___x_1633_, 0);
lean_dec(v_unused_1646_);
v___x_1639_ = v___x_1633_;
v_isShared_1640_ = v_isSharedCheck_1645_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_diag_1637_);
lean_inc(v_postponed_1636_);
lean_inc(v_zetaDeltaFVarIds_1635_);
lean_inc(v_cache_1634_);
lean_dec(v___x_1633_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1645_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v___x_1642_; 
if (v_isShared_1640_ == 0)
{
lean_ctor_set(v___x_1639_, 0, v_mctx_1632_);
v___x_1642_ = v___x_1639_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v_mctx_1632_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_cache_1634_);
lean_ctor_set(v_reuseFailAlloc_1644_, 2, v_zetaDeltaFVarIds_1635_);
lean_ctor_set(v_reuseFailAlloc_1644_, 3, v_postponed_1636_);
lean_ctor_set(v_reuseFailAlloc_1644_, 4, v_diag_1637_);
v___x_1642_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1643_; 
v___x_1643_ = lean_st_ref_put(v___y_1614_, v___x_1642_);
v_a_1627_ = v_fst_1631_;
goto v___jp_1626_;
}
}
}
v___jp_1647_:
{
lean_object* v_snd_1649_; lean_object* v_fst_1650_; lean_object* v_mctx_1651_; uint8_t v___x_1652_; 
v_snd_1649_ = lean_ctor_get(v___y_1648_, 1);
lean_inc(v_snd_1649_);
v_fst_1650_ = lean_ctor_get(v___y_1648_, 0);
lean_inc(v_fst_1650_);
lean_dec_ref(v___y_1648_);
v_mctx_1651_ = lean_ctor_get(v_snd_1649_, 1);
lean_inc_ref(v_mctx_1651_);
lean_dec(v_snd_1649_);
v___x_1652_ = lean_unbox(v_fst_1650_);
lean_dec(v_fst_1650_);
v_fst_1631_ = v___x_1652_;
v_mctx_1632_ = v_mctx_1651_;
goto v___jp_1630_;
}
v___jp_1653_:
{
lean_object* v_mctx_1656_; lean_object* v___x_1657_; lean_object* v_cache_1658_; lean_object* v_zetaDeltaFVarIds_1659_; lean_object* v_postponed_1660_; lean_object* v_diag_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1669_; 
v_mctx_1656_ = lean_ctor_get(v_snd_1655_, 1);
lean_inc_ref(v_mctx_1656_);
lean_dec_ref(v_snd_1655_);
v___x_1657_ = lean_st_ref_take(v___y_1614_);
v_cache_1658_ = lean_ctor_get(v___x_1657_, 1);
v_zetaDeltaFVarIds_1659_ = lean_ctor_get(v___x_1657_, 2);
v_postponed_1660_ = lean_ctor_get(v___x_1657_, 3);
v_diag_1661_ = lean_ctor_get(v___x_1657_, 4);
v_isSharedCheck_1669_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1669_ == 0)
{
lean_object* v_unused_1670_; 
v_unused_1670_ = lean_ctor_get(v___x_1657_, 0);
lean_dec(v_unused_1670_);
v___x_1663_ = v___x_1657_;
v_isShared_1664_ = v_isSharedCheck_1669_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_diag_1661_);
lean_inc(v_postponed_1660_);
lean_inc(v_zetaDeltaFVarIds_1659_);
lean_inc(v_cache_1658_);
lean_dec(v___x_1657_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1669_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1666_; 
if (v_isShared_1664_ == 0)
{
lean_ctor_set(v___x_1663_, 0, v_mctx_1656_);
v___x_1666_ = v___x_1663_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v_mctx_1656_);
lean_ctor_set(v_reuseFailAlloc_1668_, 1, v_cache_1658_);
lean_ctor_set(v_reuseFailAlloc_1668_, 2, v_zetaDeltaFVarIds_1659_);
lean_ctor_set(v_reuseFailAlloc_1668_, 3, v_postponed_1660_);
lean_ctor_set(v_reuseFailAlloc_1668_, 4, v_diag_1661_);
v___x_1666_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_st_ref_put(v___y_1614_, v___x_1666_);
v_a_1627_ = v_fst_1654_;
goto v___jp_1626_;
}
}
}
v___jp_1671_:
{
lean_object* v_fst_1673_; lean_object* v_snd_1674_; uint8_t v___x_1675_; 
v_fst_1673_ = lean_ctor_get(v___y_1672_, 0);
lean_inc(v_fst_1673_);
v_snd_1674_ = lean_ctor_get(v___y_1672_, 1);
lean_inc(v_snd_1674_);
lean_dec_ref(v___y_1672_);
v___x_1675_ = lean_unbox(v_fst_1673_);
lean_dec(v_fst_1673_);
v_fst_1654_ = v___x_1675_;
v_snd_1655_ = v_snd_1674_;
goto v___jp_1653_;
}
v___jp_1676_:
{
lean_object* v___x_1679_; lean_object* v_cache_1680_; lean_object* v_zetaDeltaFVarIds_1681_; lean_object* v_postponed_1682_; lean_object* v_diag_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1691_; 
v___x_1679_ = lean_st_ref_take(v___y_1614_);
v_cache_1680_ = lean_ctor_get(v___x_1679_, 1);
v_zetaDeltaFVarIds_1681_ = lean_ctor_get(v___x_1679_, 2);
v_postponed_1682_ = lean_ctor_get(v___x_1679_, 3);
v_diag_1683_ = lean_ctor_get(v___x_1679_, 4);
v_isSharedCheck_1691_ = !lean_is_exclusive(v___x_1679_);
if (v_isSharedCheck_1691_ == 0)
{
lean_object* v_unused_1692_; 
v_unused_1692_ = lean_ctor_get(v___x_1679_, 0);
lean_dec(v_unused_1692_);
v___x_1685_ = v___x_1679_;
v_isShared_1686_ = v_isSharedCheck_1691_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_diag_1683_);
lean_inc(v_postponed_1682_);
lean_inc(v_zetaDeltaFVarIds_1681_);
lean_inc(v_cache_1680_);
lean_dec(v___x_1679_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1691_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 0, v_mctx_1678_);
v___x_1688_ = v___x_1685_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v_mctx_1678_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v_cache_1680_);
lean_ctor_set(v_reuseFailAlloc_1690_, 2, v_zetaDeltaFVarIds_1681_);
lean_ctor_set(v_reuseFailAlloc_1690_, 3, v_postponed_1682_);
lean_ctor_set(v_reuseFailAlloc_1690_, 4, v_diag_1683_);
v___x_1688_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1689_; 
v___x_1689_ = lean_st_ref_put(v___y_1614_, v___x_1688_);
v_a_1627_ = v_fst_1677_;
goto v___jp_1626_;
}
}
}
v___jp_1693_:
{
lean_object* v_snd_1695_; lean_object* v_fst_1696_; lean_object* v_mctx_1697_; uint8_t v___x_1698_; 
v_snd_1695_ = lean_ctor_get(v___y_1694_, 1);
lean_inc(v_snd_1695_);
v_fst_1696_ = lean_ctor_get(v___y_1694_, 0);
lean_inc(v_fst_1696_);
lean_dec_ref(v___y_1694_);
v_mctx_1697_ = lean_ctor_get(v_snd_1695_, 1);
lean_inc_ref(v_mctx_1697_);
lean_dec(v_snd_1695_);
v___x_1698_ = lean_unbox(v_fst_1696_);
lean_dec(v_fst_1696_);
v_fst_1677_ = v___x_1698_;
v_mctx_1678_ = v_mctx_1697_;
goto v___jp_1676_;
}
}
else
{
uint8_t v___x_1764_; uint8_t v_tag_1765_; lean_object* v___x_1766_; 
lean_dec(v___x_1609_);
lean_dec_ref(v___x_1608_);
v___x_1764_ = 0;
v_tag_1765_ = 0;
v___x_1766_ = lean_box(v___x_1764_);
struct lean_results_1 _res = {v___x_1766_, v_tag_1765_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg___boxed(lean_object* v___x_1767_, lean_object* v___x_1768_, lean_object* v___x_1769_, lean_object* v_ctx_1770_, lean_object* v_as_1771_, lean_object* v_i_1772_, lean_object* v_stop_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_){
_start:
{
uint8_t v___x_6366__boxed_1776_; size_t v_i_boxed_1777_; size_t v_stop_boxed_1778_; lean_object* v_res_1779_; 
v___x_6366__boxed_1776_ = lean_unbox(v___x_1767_);
v_i_boxed_1777_ = lean_unbox_usize(v_i_1772_);
lean_dec(v_i_1772_);
v_stop_boxed_1778_ = lean_unbox_usize(v_stop_1773_);
lean_dec(v_stop_1773_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg(v___x_6366__boxed_1776_, v___x_1768_, v___x_1769_, v_ctx_1770_, v_as_1771_, v_i_boxed_1777_, v_stop_boxed_1778_, v___y_1774_);
v_res_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1779_, 0, _res.v0);
}
lean_dec(v___y_1774_);
lean_dec_ref(v_as_1771_);
lean_dec_ref(v_ctx_1770_);
return v_res_1779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4(uint8_t v___x_1780_, lean_object* v___x_1781_, lean_object* v___x_1782_, lean_object* v_ctx_1783_, lean_object* v_x_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
if (lean_ptr_tag(v_x_1784_) == 0)
{
lean_object* v_cs_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v_cs_1790_ = lean_ctor_get(v_x_1784_, 0);
v___x_1791_ = lean_unsigned_to_nat(0u);
v___x_1792_ = lean_array_get_size(v_cs_1790_);
v___x_1793_ = lean_nat_dec_lt(v___x_1791_, v___x_1792_);
if (v___x_1793_ == 0)
{
uint8_t v_tag_1794_; lean_object* v___x_1795_; 
lean_dec(v___x_1782_);
lean_dec_ref(v___x_1781_);
v_tag_1794_ = 0;
v___x_1795_ = lean_box(v___x_1793_);
struct lean_results_1 _res = {v___x_1795_, v_tag_1794_};
return _res;
}
else
{
size_t v___x_1796_; size_t v___x_1797_; 
v___x_1796_ = ((size_t)0ULL);
v___x_1797_ = lean_usize_of_nat(v___x_1792_);
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4_spec__5(v___x_1780_, v___x_1781_, v___x_1782_, v_ctx_1783_, v_cs_1790_, v___x_1796_, v___x_1797_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
}
}
else
{
lean_object* v_vs_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v___x_1803_; 
v_vs_1800_ = lean_ctor_get(v_x_1784_, 0);
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = lean_array_get_size(v_vs_1800_);
v___x_1803_ = lean_nat_dec_lt(v___x_1801_, v___x_1802_);
if (v___x_1803_ == 0)
{
uint8_t v_tag_1804_; lean_object* v___x_1805_; 
lean_dec(v___x_1782_);
lean_dec_ref(v___x_1781_);
v_tag_1804_ = 0;
v___x_1805_ = lean_box(v___x_1803_);
struct lean_results_1 _res = {v___x_1805_, v_tag_1804_};
return _res;
}
else
{
size_t v___x_1806_; size_t v___x_1807_; 
v___x_1806_ = ((size_t)0ULL);
v___x_1807_ = lean_usize_of_nat(v___x_1802_);
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg(v___x_1780_, v___x_1781_, v___x_1782_, v_ctx_1783_, v_vs_1800_, v___x_1806_, v___x_1807_, v___y_1786_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4_spec__5(uint8_t v___x_1810_, lean_object* v___x_1811_, lean_object* v___x_1812_, lean_object* v_ctx_1813_, lean_object* v_as_1814_, size_t v_i_1815_, size_t v_stop_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
uint8_t v___x_1822_; 
v___x_1822_ = lean_usize_dec_eq(v_i_1815_, v_stop_1816_);
if (v___x_1822_ == 0)
{
uint8_t v___x_1823_; lean_object* v___x_1824_; lean_object* v___y_1825_; uint8_t v___y_1826_; 
v___x_1823_ = 1;
v___x_1824_ = lean_array_uget_borrowed(v_as_1814_, v_i_1815_);
lean_inc(v___x_1812_);
lean_inc_ref(v___x_1811_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4(v___x_1810_, v___x_1811_, v___x_1812_, v_ctx_1813_, v___x_1824_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
v___y_1825_ = _res.v0;
v___y_1826_ = _res.v1;
}
if (v___y_1826_ == 0)
{
uint8_t v___x_1827_; 
v___x_1827_ = lean_unbox(v___y_1825_);
lean_dec(v___y_1825_);
if (v___x_1827_ == 0)
{
size_t v___x_1828_; size_t v___x_1829_; 
v___x_1828_ = ((size_t)1ULL);
v___x_1829_ = lean_usize_add(v_i_1815_, v___x_1828_);
v_i_1815_ = v___x_1829_;
goto _start;
}
else
{
uint8_t v_tag_1832_; lean_object* v___x_1833_; 
lean_dec(v___x_1812_);
lean_dec_ref(v___x_1811_);
v_tag_1832_ = 0;
v___x_1833_ = lean_box(v___x_1823_);
struct lean_results_1 _res = {v___x_1833_, v_tag_1832_};
return _res;
}
}
else
{
lean_dec(v___x_1812_);
lean_dec_ref(v___x_1811_);
struct lean_results_1 _res = {v___y_1825_, v___y_1826_};
return _res;
}
}
else
{
uint8_t v___x_1834_; uint8_t v_tag_1835_; lean_object* v___x_1836_; 
lean_dec(v___x_1812_);
lean_dec_ref(v___x_1811_);
v___x_1834_ = 0;
v_tag_1835_ = 0;
v___x_1836_ = lean_box(v___x_1834_);
struct lean_results_1 _res = {v___x_1836_, v_tag_1835_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4_spec__5___boxed(lean_object* v___x_1837_, lean_object* v___x_1838_, lean_object* v___x_1839_, lean_object* v_ctx_1840_, lean_object* v_as_1841_, lean_object* v_i_1842_, lean_object* v_stop_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
uint8_t v___x_6677__boxed_1849_; size_t v_i_boxed_1850_; size_t v_stop_boxed_1851_; lean_object* v_res_1852_; 
v___x_6677__boxed_1849_ = lean_unbox(v___x_1837_);
v_i_boxed_1850_ = lean_unbox_usize(v_i_1842_);
lean_dec(v_i_1842_);
v_stop_boxed_1851_ = lean_unbox_usize(v_stop_1843_);
lean_dec(v_stop_1843_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4_spec__5(v___x_6677__boxed_1849_, v___x_1838_, v___x_1839_, v_ctx_1840_, v_as_1841_, v_i_boxed_1850_, v_stop_boxed_1851_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v_res_1852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1852_, 0, _res.v0);
}
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
lean_dec_ref(v_as_1841_);
lean_dec_ref(v_ctx_1840_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4___boxed(lean_object* v___x_1853_, lean_object* v___x_1854_, lean_object* v___x_1855_, lean_object* v_ctx_1856_, lean_object* v_x_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_){
_start:
{
uint8_t v___x_6697__boxed_1863_; lean_object* v_res_1864_; 
v___x_6697__boxed_1863_ = lean_unbox(v___x_1853_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4(v___x_6697__boxed_1863_, v___x_1854_, v___x_1855_, v_ctx_1856_, v_x_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_);
v_res_1864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1864_, 0, _res.v0);
}
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1859_);
lean_dec_ref(v___y_1858_);
lean_dec_ref(v_x_1857_);
lean_dec_ref(v_ctx_1856_);
return v_res_1864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4(uint8_t v___x_1865_, lean_object* v___x_1866_, lean_object* v___x_1867_, lean_object* v_ctx_1868_, lean_object* v_t_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_root_1875_; lean_object* v_tail_1876_; lean_object* v___y_1877_; uint8_t v___y_1878_; 
v_root_1875_ = lean_ctor_get(v_t_1869_, 0);
v_tail_1876_ = lean_ctor_get(v_t_1869_, 1);
lean_inc(v___x_1867_);
lean_inc_ref(v___x_1866_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__4(v___x_1865_, v___x_1866_, v___x_1867_, v_ctx_1868_, v_root_1875_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
v___y_1877_ = _res.v0;
v___y_1878_ = _res.v1;
}
if (v___y_1878_ == 0)
{
uint8_t v___x_1879_; 
v___x_1879_ = lean_unbox(v___y_1877_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; lean_object* v___x_1881_; uint8_t v___x_1882_; 
lean_dec(v___y_1877_);
v___x_1880_ = lean_unsigned_to_nat(0u);
v___x_1881_ = lean_array_get_size(v_tail_1876_);
v___x_1882_ = lean_nat_dec_lt(v___x_1880_, v___x_1881_);
if (v___x_1882_ == 0)
{
uint8_t v_tag_1883_; lean_object* v___x_1884_; 
lean_dec(v___x_1867_);
lean_dec_ref(v___x_1866_);
v_tag_1883_ = 0;
v___x_1884_ = lean_box(v___x_1882_);
struct lean_results_1 _res = {v___x_1884_, v_tag_1883_};
return _res;
}
else
{
size_t v___x_1885_; size_t v___x_1886_; 
v___x_1885_ = ((size_t)0ULL);
v___x_1886_ = lean_usize_of_nat(v___x_1881_);
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg(v___x_1865_, v___x_1866_, v___x_1867_, v_ctx_1868_, v_tail_1876_, v___x_1885_, v___x_1886_, v___y_1871_);
}
}
else
{
lean_dec(v___x_1867_);
lean_dec_ref(v___x_1866_);
struct lean_results_1 _res = {v___y_1877_, v___y_1878_};
return _res;
}
}
else
{
lean_dec(v___x_1867_);
lean_dec_ref(v___x_1866_);
struct lean_results_1 _res = {v___y_1877_, v___y_1878_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4___boxed(lean_object* v___x_1889_, lean_object* v___x_1890_, lean_object* v___x_1891_, lean_object* v_ctx_1892_, lean_object* v_t_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_){
_start:
{
uint8_t v___x_6803__boxed_1899_; lean_object* v_res_1900_; 
v___x_6803__boxed_1899_ = lean_unbox(v___x_1889_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4(v___x_6803__boxed_1899_, v___x_1890_, v___x_1891_, v_ctx_1892_, v_t_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_);
v_res_1900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1900_, 0, _res.v0);
}
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec_ref(v_t_1893_);
lean_dec_ref(v_ctx_1892_);
return v_res_1900_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices(lean_object* v_ctx_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_){
_start:
{
lean_object* v_majorTypeIndices_1907_; lean_object* v___x_1908_; uint8_t v___y_1910_; lean_object* v___x_1924_; uint8_t v___x_1925_; 
v_majorTypeIndices_1907_ = lean_ctor_get(v_ctx_1901_, 5);
lean_inc_ref(v_majorTypeIndices_1907_);
v___x_1908_ = lean_array_get_size(v_majorTypeIndices_1907_);
v___x_1924_ = lean_unsigned_to_nat(0u);
v___x_1925_ = lean_nat_dec_eq(v___x_1908_, v___x_1924_);
if (v___x_1925_ == 0)
{
uint8_t v___x_1926_; 
v___x_1926_ = lean_nat_dec_lt(v___x_1924_, v___x_1908_);
if (v___x_1926_ == 0)
{
v___y_1910_ = v___x_1926_;
goto v___jp_1909_;
}
else
{
if (v___x_1926_ == 0)
{
v___y_1910_ = v___x_1926_;
goto v___jp_1909_;
}
else
{
size_t v___x_1927_; size_t v___x_1928_; uint8_t v___x_1929_; 
v___x_1927_ = ((size_t)0ULL);
v___x_1928_ = lean_usize_of_nat(v___x_1908_);
v___x_1929_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__5(v___x_1908_, v_majorTypeIndices_1907_, v___x_1927_, v___x_1928_);
if (v___x_1929_ == 0)
{
v___y_1910_ = v___x_1929_;
goto v___jp_1909_;
}
else
{
uint8_t v_tag_1930_; lean_object* v___x_1931_; 
lean_dec_ref(v_majorTypeIndices_1907_);
lean_dec_ref(v_ctx_1901_);
v_tag_1930_ = 0;
v___x_1931_ = lean_box(v___x_1925_);
struct lean_results_1 _res = {v___x_1931_, v_tag_1930_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1932_; lean_object* v___x_1933_; 
lean_dec_ref(v_majorTypeIndices_1907_);
lean_dec_ref(v_ctx_1901_);
v_tag_1932_ = 0;
v___x_1933_ = lean_box(v___x_1925_);
struct lean_results_1 _res = {v___x_1933_, v_tag_1932_};
return _res;
}
v___jp_1909_:
{
uint8_t v___x_1911_; 
v___x_1911_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg(v_majorTypeIndices_1907_, v___x_1908_, v___x_1908_);
if (v___x_1911_ == 0)
{
lean_object* v_lctx_1912_; lean_object* v_decls_1913_; lean_object* v___y_1914_; uint8_t v___y_1915_; 
v_lctx_1912_ = lean_ctor_get(v_a_1902_, 2);
v_decls_1913_ = lean_ctor_get(v_lctx_1912_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4(v___x_1911_, v_majorTypeIndices_1907_, v___x_1908_, v_ctx_1901_, v_decls_1913_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_);
v___y_1914_ = _res.v0;
v___y_1915_ = _res.v1;
}
lean_dec_ref(v_ctx_1901_);
if (v___y_1915_ == 0)
{
uint8_t v___x_1916_; 
v___x_1916_ = lean_unbox(v___y_1914_);
lean_dec(v___y_1914_);
if (v___x_1916_ == 0)
{
uint8_t v___x_1917_; uint8_t v_tag_1918_; lean_object* v___x_1919_; 
v___x_1917_ = 1;
v_tag_1918_ = 0;
v___x_1919_ = lean_box(v___x_1917_);
struct lean_results_1 _res = {v___x_1919_, v_tag_1918_};
return _res;
}
else
{
uint8_t v_tag_1920_; lean_object* v___x_1921_; 
v_tag_1920_ = 0;
v___x_1921_ = lean_box(v___x_1911_);
struct lean_results_1 _res = {v___x_1921_, v_tag_1920_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1914_, v___y_1915_};
return _res;
}
}
else
{
uint8_t v_tag_1922_; lean_object* v___x_1923_; 
lean_dec_ref(v_majorTypeIndices_1907_);
lean_dec_ref(v_ctx_1901_);
v_tag_1922_ = 0;
v___x_1923_ = lean_box(v___y_1910_);
struct lean_results_1 _res = {v___x_1923_, v_tag_1922_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices___boxed(lean_object* v_ctx_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_){
_start:
{
lean_object* v_res_1940_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices(v_ctx_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
v_res_1940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1940_, 0, _res.v0);
}
lean_dec(v_a_1938_);
lean_dec_ref(v_a_1937_);
lean_dec(v_a_1936_);
lean_dec_ref(v_a_1935_);
return v_res_1940_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0(lean_object* v___x_1941_, lean_object* v_i_1942_, lean_object* v_n_1943_, lean_object* v_i_1944_, lean_object* v_a_1945_){
_start:
{
uint8_t v___x_1946_; 
v___x_1946_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___redArg(v___x_1941_, v_i_1942_, v_n_1943_, v_i_1944_);
return v___x_1946_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0___boxed(lean_object* v___x_1947_, lean_object* v_i_1948_, lean_object* v_n_1949_, lean_object* v_i_1950_, lean_object* v_a_1951_){
_start:
{
uint8_t v_res_1952_; lean_object* v_r_1953_; 
v_res_1952_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__0(v___x_1947_, v_i_1948_, v_n_1949_, v_i_1950_, v_a_1951_);
lean_dec(v_n_1949_);
lean_dec(v_i_1948_);
lean_dec_ref(v___x_1947_);
v_r_1953_ = lean_box(v_res_1952_);
return v_r_1953_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1(lean_object* v___x_1954_, lean_object* v_n_1955_, lean_object* v_i_1956_, lean_object* v_a_1957_){
_start:
{
uint8_t v___x_1958_; 
v___x_1958_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___redArg(v___x_1954_, v_n_1955_, v_i_1956_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1___boxed(lean_object* v___x_1959_, lean_object* v_n_1960_, lean_object* v_i_1961_, lean_object* v_a_1962_){
_start:
{
uint8_t v_res_1963_; lean_object* v_r_1964_; 
v_res_1963_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__1(v___x_1959_, v_n_1960_, v_i_1961_, v_a_1962_);
lean_dec(v_n_1960_);
lean_dec_ref(v___x_1959_);
v_r_1964_ = lean_box(v_res_1963_);
return v_r_1964_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5(uint8_t v___x_1965_, lean_object* v___x_1966_, lean_object* v___x_1967_, lean_object* v_ctx_1968_, lean_object* v_as_1969_, size_t v_i_1970_, size_t v_stop_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___redArg(v___x_1965_, v___x_1966_, v___x_1967_, v_ctx_1968_, v_as_1969_, v_i_1970_, v_stop_1971_, v___y_1973_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5___boxed(lean_object* v___x_1979_, lean_object* v___x_1980_, lean_object* v___x_1981_, lean_object* v_ctx_1982_, lean_object* v_as_1983_, lean_object* v_i_1984_, lean_object* v_stop_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
uint8_t v___x_6927__boxed_1991_; size_t v_i_boxed_1992_; size_t v_stop_boxed_1993_; lean_object* v_res_1994_; 
v___x_6927__boxed_1991_ = lean_unbox(v___x_1979_);
v_i_boxed_1992_ = lean_unbox_usize(v_i_1984_);
lean_dec(v_i_1984_);
v_stop_boxed_1993_ = lean_unbox_usize(v_stop_1985_);
lean_dec(v_stop_1985_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices_spec__4_spec__5(v___x_6927__boxed_1991_, v___x_1980_, v___x_1981_, v_ctx_1982_, v_as_1983_, v_i_boxed_1992_, v_stop_boxed_1993_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
v_res_1994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1994_, 0, _res.v0);
}
lean_dec(v___y_1989_);
lean_dec_ref(v___y_1988_);
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec_ref(v_as_1983_);
lean_dec_ref(v_ctx_1982_);
return v_res_1994_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__0(lean_object* v_as_1995_, size_t v_i_1996_, size_t v_stop_1997_, lean_object* v_b_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
lean_object* v_a_2005_; uint8_t v___x_2010_; 
v___x_2010_ = lean_usize_dec_eq(v_i_1996_, v_stop_1997_);
if (v___x_2010_ == 0)
{
lean_object* v_toInductionSubgoal_2011_; lean_object* v_ctorName_2012_; lean_object* v_mvarId_2013_; lean_object* v_fields_2014_; lean_object* v_subst_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2046_; 
v_toInductionSubgoal_2011_ = lean_ctor_get(v_b_1998_, 0);
lean_inc_ref(v_toInductionSubgoal_2011_);
v_ctorName_2012_ = lean_ctor_get(v_b_1998_, 1);
v_mvarId_2013_ = lean_ctor_get(v_toInductionSubgoal_2011_, 0);
v_fields_2014_ = lean_ctor_get(v_toInductionSubgoal_2011_, 1);
v_subst_2015_ = lean_ctor_get(v_toInductionSubgoal_2011_, 2);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_toInductionSubgoal_2011_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2017_ = v_toInductionSubgoal_2011_;
v_isShared_2018_ = v_isSharedCheck_2046_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_subst_2015_);
lean_inc(v_fields_2014_);
lean_inc(v_mvarId_2013_);
lean_dec(v_toInductionSubgoal_2011_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2046_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2019_ = lean_array_uget_borrowed(v_as_1995_, v_i_1996_);
lean_inc(v___x_2019_);
v___x_2020_ = l_Lean_Meta_FVarSubst_get(v_subst_2015_, v___x_2019_);
if (lean_ptr_tag(v___x_2020_) == 1)
{
lean_object* v_fvarId_2021_; lean_object* v___y_2022_; uint8_t v___y_2023_; 
v_fvarId_2021_ = lean_ctor_get(v___x_2020_, 0);
lean_inc(v_fvarId_2021_);
lean_dec_ref_known(v___x_2020_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2000_, v___y_2002_);
v___y_2022_ = _res.v0;
v___y_2023_ = _res.v1;
}
if (v___y_2023_ == 0)
{
lean_object* v___y_2024_; uint8_t v___y_2025_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_mvarId_2013_, v_fvarId_2021_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_);
v___y_2024_ = _res.v0;
v___y_2025_ = _res.v1;
}
if (v___y_2025_ == 0)
{
lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2036_; 
lean_inc(v_ctorName_2012_);
lean_dec(v___y_2022_);
v_isSharedCheck_2036_ = !lean_is_exclusive(v_b_1998_);
if (v_isSharedCheck_2036_ == 0)
{
lean_object* v_unused_2037_; lean_object* v_unused_2038_; 
v_unused_2037_ = lean_ctor_get(v_b_1998_, 1);
lean_dec(v_unused_2037_);
v_unused_2038_ = lean_ctor_get(v_b_1998_, 0);
lean_dec(v_unused_2038_);
v___x_2027_ = v_b_1998_;
v_isShared_2028_ = v_isSharedCheck_2036_;
goto v_resetjp_2026_;
}
else
{
lean_dec(v_b_1998_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2036_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___x_2029_; lean_object* v___x_2031_; 
v___x_2029_ = l_Lean_Meta_FVarSubst_erase(v_subst_2015_, v___x_2019_);
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 2, v___x_2029_);
lean_ctor_set(v___x_2017_, 0, v___y_2024_);
v___x_2031_ = v___x_2017_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v___y_2024_);
lean_ctor_set(v_reuseFailAlloc_2035_, 1, v_fields_2014_);
lean_ctor_set(v_reuseFailAlloc_2035_, 2, v___x_2029_);
v___x_2031_ = v_reuseFailAlloc_2035_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
lean_object* v___x_2033_; 
if (v_isShared_2028_ == 0)
{
lean_ctor_set(v___x_2027_, 0, v___x_2031_);
v___x_2033_ = v___x_2027_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v___x_2031_);
lean_ctor_set(v_reuseFailAlloc_2034_, 1, v_ctorName_2012_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
v_a_2005_ = v___x_2033_;
goto v___jp_2004_;
}
}
}
}
else
{
lean_object* v___x_2039_; uint8_t v___x_2040_; 
lean_del_object(v___x_2017_);
lean_dec(v_subst_2015_);
lean_dec_ref(v_fields_2014_);
lean_inc(v___y_2024_);
v___x_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2039_, 0, v___y_2024_);
v___x_2040_ = l_Lean_Exception_isInterrupt(v___y_2024_);
if (v___x_2040_ == 0)
{
uint8_t v___x_2041_; 
v___x_2041_ = l_Lean_Exception_isRuntime(v___y_2024_);
if (v___x_2041_ == 0)
{
lean_object* v___y_2042_; uint8_t v___y_2043_; 
lean_dec_ref_known(v___x_2039_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2022_, v___y_2000_, v___y_2002_);
v___y_2042_ = _res.v0;
v___y_2043_ = _res.v1;
}
if (v___y_2043_ == 0)
{
lean_dec(v___y_2042_);
v_a_2005_ = v_b_1998_;
goto v___jp_2004_;
}
else
{
uint8_t v_tag_2044_; 
lean_dec_ref(v_b_1998_);
v_tag_2044_ = 1;
struct lean_results_1 _res = {v___y_2042_, v_tag_2044_};
return _res;
}
}
else
{
lean_dec(v___y_2022_);
lean_dec_ref(v_b_1998_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2039_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2039_);
lean_dec_ref(v___x_2039_);
return _res;
}
}
else
{
lean_dec(v___y_2024_);
lean_dec(v___y_2022_);
lean_dec_ref(v_b_1998_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2039_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2039_);
lean_dec_ref(v___x_2039_);
return _res;
}
}
}
else
{
uint8_t v_tag_2045_; 
lean_dec(v_fvarId_2021_);
lean_del_object(v___x_2017_);
lean_dec(v_subst_2015_);
lean_dec_ref(v_fields_2014_);
lean_dec(v_mvarId_2013_);
lean_dec_ref(v_b_1998_);
v_tag_2045_ = 1;
struct lean_results_1 _res = {v___y_2022_, v_tag_2045_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2020_);
lean_del_object(v___x_2017_);
lean_dec(v_subst_2015_);
lean_dec_ref(v_fields_2014_);
lean_dec(v_mvarId_2013_);
v_a_2005_ = v_b_1998_;
goto v___jp_2004_;
}
}
}
else
{
uint8_t v_tag_2047_; 
v_tag_2047_ = 0;
struct lean_results_1 _res = {v_b_1998_, v_tag_2047_};
return _res;
}
v___jp_2004_:
{
size_t v___x_2006_; size_t v___x_2007_; 
v___x_2006_ = ((size_t)1ULL);
v___x_2007_ = lean_usize_add(v_i_1996_, v___x_2006_);
v_i_1996_ = v___x_2007_;
v_b_1998_ = v_a_2005_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__0___boxed(lean_object* v_as_2048_, lean_object* v_i_2049_, lean_object* v_stop_2050_, lean_object* v_b_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
size_t v_i_boxed_2057_; size_t v_stop_boxed_2058_; lean_object* v_res_2059_; 
v_i_boxed_2057_ = lean_unbox_usize(v_i_2049_);
lean_dec(v_i_2049_);
v_stop_boxed_2058_ = lean_unbox_usize(v_stop_2050_);
lean_dec(v_stop_2050_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__0(v_as_2048_, v_i_boxed_2057_, v_stop_boxed_2058_, v_b_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec_ref(v_as_2048_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__1(lean_object* v_indicesFVarIds_2060_, size_t v_sz_2061_, size_t v_i_2062_, lean_object* v_bs_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_){
_start:
{
uint8_t v___x_2069_; 
v___x_2069_ = lean_usize_dec_lt(v_i_2062_, v_sz_2061_);
if (v___x_2069_ == 0)
{
uint8_t v_tag_2070_; 
v_tag_2070_ = 0;
struct lean_results_1 _res = {v_bs_2063_, v_tag_2070_};
return _res;
}
else
{
lean_object* v_v_2071_; lean_object* v___x_2072_; lean_object* v_bs_x27_2073_; lean_object* v_a_2075_; lean_object* v___x_2081_; uint8_t v___x_2082_; 
v_v_2071_ = lean_array_uget(v_bs_2063_, v_i_2062_);
v___x_2072_ = lean_unsigned_to_nat(0u);
v_bs_x27_2073_ = lean_array_uset(v_bs_2063_, v_i_2062_, v___x_2072_);
v___x_2081_ = lean_array_get_size(v_indicesFVarIds_2060_);
v___x_2082_ = lean_nat_dec_lt(v___x_2072_, v___x_2081_);
if (v___x_2082_ == 0)
{
v_a_2075_ = v_v_2071_;
goto v___jp_2074_;
}
else
{
size_t v___x_2083_; size_t v___x_2084_; lean_object* v___y_2085_; uint8_t v___y_2086_; 
v___x_2083_ = ((size_t)0ULL);
v___x_2084_ = lean_usize_of_nat(v___x_2081_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__0(v_indicesFVarIds_2060_, v___x_2083_, v___x_2084_, v_v_2071_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_);
v___y_2085_ = _res.v0;
v___y_2086_ = _res.v1;
}
if (v___y_2086_ == 0)
{
v_a_2075_ = v___y_2085_;
goto v___jp_2074_;
}
else
{
uint8_t v_tag_2087_; 
lean_dec_ref(v_bs_x27_2073_);
v_tag_2087_ = 1;
struct lean_results_1 _res = {v___y_2085_, v_tag_2087_};
return _res;
}
}
v___jp_2074_:
{
size_t v___x_2076_; size_t v___x_2077_; lean_object* v___x_2078_; 
v___x_2076_ = ((size_t)1ULL);
v___x_2077_ = lean_usize_add(v_i_2062_, v___x_2076_);
v___x_2078_ = lean_array_uset(v_bs_x27_2073_, v_i_2062_, v_a_2075_);
v_i_2062_ = v___x_2077_;
v_bs_2063_ = v___x_2078_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__1___boxed(lean_object* v_indicesFVarIds_2088_, lean_object* v_sz_2089_, lean_object* v_i_2090_, lean_object* v_bs_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_){
_start:
{
size_t v_sz_boxed_2097_; size_t v_i_boxed_2098_; lean_object* v_res_2099_; 
v_sz_boxed_2097_ = lean_unbox_usize(v_sz_2089_);
lean_dec(v_sz_2089_);
v_i_boxed_2098_ = lean_unbox_usize(v_i_2090_);
lean_dec(v_i_2090_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__1(v_indicesFVarIds_2088_, v_sz_boxed_2097_, v_i_boxed_2098_, v_bs_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_);
v_res_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2099_, 0, _res.v0);
}
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec(v___y_2093_);
lean_dec_ref(v___y_2092_);
lean_dec_ref(v_indicesFVarIds_2088_);
return v_res_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices(lean_object* v_s_u2081_2100_, lean_object* v_s_u2082_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_){
_start:
{
lean_object* v_indicesFVarIds_2107_; size_t v_sz_2108_; size_t v___x_2109_; 
v_indicesFVarIds_2107_ = lean_ctor_get(v_s_u2081_2100_, 1);
v_sz_2108_ = lean_array_size(v_s_u2082_2101_);
v___x_2109_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices_spec__1(v_indicesFVarIds_2107_, v_sz_2108_, v___x_2109_, v_s_u2082_2101_, v_a_2102_, v_a_2103_, v_a_2104_, v_a_2105_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices___boxed(lean_object* v_s_u2081_2112_, lean_object* v_s_u2082_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_){
_start:
{
lean_object* v_res_2119_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices(v_s_u2081_2112_, v_s_u2082_2113_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_);
v_res_2119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2119_, 0, _res.v0);
}
lean_dec(v_a_2117_);
lean_dec_ref(v_a_2116_);
lean_dec(v_a_2115_);
lean_dec_ref(v_a_2114_);
lean_dec_ref(v_s_u2081_2112_);
return v_res_2119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg(lean_object* v_ctorNames_2120_, lean_object* v_us_2121_, lean_object* v_params_2122_, lean_object* v_majorFVarId_2123_, size_t v_sz_2124_, size_t v_i_2125_, lean_object* v_bs_2126_){
_start:
{
uint8_t v___x_2127_; 
v___x_2127_ = lean_usize_dec_lt(v_i_2125_, v_sz_2124_);
if (v___x_2127_ == 0)
{
lean_dec(v_majorFVarId_2123_);
lean_dec(v_us_2121_);
return v_bs_2126_;
}
else
{
lean_object* v_v_2128_; lean_object* v___x_2129_; lean_object* v_bs_x27_2130_; lean_object* v___y_2132_; lean_object* v___x_2137_; lean_object* v___x_2138_; uint8_t v___x_2139_; 
v_v_2128_ = lean_array_uget(v_bs_2126_, v_i_2125_);
v___x_2129_ = lean_unsigned_to_nat(0u);
v_bs_x27_2130_ = lean_array_uset(v_bs_2126_, v_i_2125_, v___x_2129_);
v___x_2137_ = lean_usize_to_nat(v_i_2125_);
v___x_2138_ = lean_array_get_size(v_ctorNames_2120_);
v___x_2139_ = lean_nat_dec_lt(v___x_2137_, v___x_2138_);
if (v___x_2139_ == 0)
{
lean_object* v___x_2140_; lean_object* v___x_2141_; 
lean_dec(v___x_2137_);
v___x_2140_ = lean_box(0);
v___x_2141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2141_, 0, v_v_2128_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v___y_2132_ = v___x_2141_;
goto v___jp_2131_;
}
else
{
lean_object* v_mvarId_2142_; lean_object* v_fields_2143_; lean_object* v_subst_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2159_; 
v_mvarId_2142_ = lean_ctor_get(v_v_2128_, 0);
v_fields_2143_ = lean_ctor_get(v_v_2128_, 1);
v_subst_2144_ = lean_ctor_get(v_v_2128_, 2);
v_isSharedCheck_2159_ = !lean_is_exclusive(v_v_2128_);
if (v_isSharedCheck_2159_ == 0)
{
v___x_2146_ = v_v_2128_;
v_isShared_2147_ = v_isSharedCheck_2159_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_subst_2144_);
lean_inc(v_fields_2143_);
lean_inc(v_mvarId_2142_);
lean_dec(v_v_2128_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2159_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v_ctorName_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v_ctorApp_2151_; lean_object* v___x_2152_; lean_object* v_subst_2153_; lean_object* v___x_2155_; 
v_ctorName_2148_ = lean_array_fget_borrowed(v_ctorNames_2120_, v___x_2137_);
lean_dec(v___x_2137_);
lean_inc(v_us_2121_);
lean_inc(v_ctorName_2148_);
v___x_2149_ = l_Lean_mkConst(v_ctorName_2148_, v_us_2121_);
v___x_2150_ = l_Lean_mkAppN(v___x_2149_, v_params_2122_);
v_ctorApp_2151_ = l_Lean_mkAppN(v___x_2150_, v_fields_2143_);
v___x_2152_ = l_Lean_Meta_FVarSubst_erase(v_subst_2144_, v_majorFVarId_2123_);
lean_inc(v_majorFVarId_2123_);
v_subst_2153_ = l_Lean_Meta_FVarSubst_insert(v___x_2152_, v_majorFVarId_2123_, v_ctorApp_2151_);
if (v_isShared_2147_ == 0)
{
lean_ctor_set(v___x_2146_, 2, v_subst_2153_);
v___x_2155_ = v___x_2146_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_mvarId_2142_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_fields_2143_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v_subst_2153_);
v___x_2155_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
lean_inc(v_ctorName_2148_);
v___x_2156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2156_, 0, v_ctorName_2148_);
v___x_2157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2155_);
lean_ctor_set(v___x_2157_, 1, v___x_2156_);
v___y_2132_ = v___x_2157_;
goto v___jp_2131_;
}
}
}
v___jp_2131_:
{
size_t v___x_2133_; size_t v___x_2134_; lean_object* v___x_2135_; 
v___x_2133_ = ((size_t)1ULL);
v___x_2134_ = lean_usize_add(v_i_2125_, v___x_2133_);
v___x_2135_ = lean_array_uset(v_bs_x27_2130_, v_i_2125_, v___y_2132_);
v_i_2125_ = v___x_2134_;
v_bs_2126_ = v___x_2135_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg___boxed(lean_object* v_ctorNames_2160_, lean_object* v_us_2161_, lean_object* v_params_2162_, lean_object* v_majorFVarId_2163_, lean_object* v_sz_2164_, lean_object* v_i_2165_, lean_object* v_bs_2166_){
_start:
{
size_t v_sz_boxed_2167_; size_t v_i_boxed_2168_; lean_object* v_res_2169_; 
v_sz_boxed_2167_ = lean_unbox_usize(v_sz_2164_);
lean_dec(v_sz_2164_);
v_i_boxed_2168_ = lean_unbox_usize(v_i_2165_);
lean_dec(v_i_2165_);
v_res_2169_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg(v_ctorNames_2160_, v_us_2161_, v_params_2162_, v_majorFVarId_2163_, v_sz_boxed_2167_, v_i_boxed_2168_, v_bs_2166_);
lean_dec_ref(v_params_2162_);
lean_dec_ref(v_ctorNames_2160_);
return v_res_2169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals(lean_object* v_s_2170_, lean_object* v_ctorNames_2171_, lean_object* v_majorFVarId_2172_, lean_object* v_us_2173_, lean_object* v_params_2174_){
_start:
{
size_t v_sz_2175_; size_t v___x_2176_; lean_object* v___x_2177_; 
v_sz_2175_ = lean_array_size(v_s_2170_);
v___x_2176_ = ((size_t)0ULL);
v___x_2177_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg(v_ctorNames_2171_, v_us_2173_, v_params_2174_, v_majorFVarId_2172_, v_sz_2175_, v___x_2176_, v_s_2170_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals___boxed(lean_object* v_s_2178_, lean_object* v_ctorNames_2179_, lean_object* v_majorFVarId_2180_, lean_object* v_us_2181_, lean_object* v_params_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals(v_s_2178_, v_ctorNames_2179_, v_majorFVarId_2180_, v_us_2181_, v_params_2182_);
lean_dec_ref(v_params_2182_);
lean_dec_ref(v_ctorNames_2179_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0(lean_object* v_ctorNames_2184_, lean_object* v_us_2185_, lean_object* v_params_2186_, lean_object* v_majorFVarId_2187_, lean_object* v_as_2188_, size_t v_sz_2189_, size_t v_i_2190_, lean_object* v_bs_2191_){
_start:
{
lean_object* v___x_2192_; 
v___x_2192_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___redArg(v_ctorNames_2184_, v_us_2185_, v_params_2186_, v_majorFVarId_2187_, v_sz_2189_, v_i_2190_, v_bs_2191_);
return v___x_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0___boxed(lean_object* v_ctorNames_2193_, lean_object* v_us_2194_, lean_object* v_params_2195_, lean_object* v_majorFVarId_2196_, lean_object* v_as_2197_, lean_object* v_sz_2198_, lean_object* v_i_2199_, lean_object* v_bs_2200_){
_start:
{
size_t v_sz_boxed_2201_; size_t v_i_boxed_2202_; lean_object* v_res_2203_; 
v_sz_boxed_2201_ = lean_unbox_usize(v_sz_2198_);
lean_dec(v_sz_2198_);
v_i_boxed_2202_ = lean_unbox_usize(v_i_2199_);
lean_dec(v_i_2199_);
v_res_2203_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals_spec__0(v_ctorNames_2193_, v_us_2194_, v_params_2195_, v_majorFVarId_2196_, v_as_2197_, v_sz_boxed_2201_, v_i_boxed_2202_, v_bs_2200_);
lean_dec_ref(v_as_2197_);
lean_dec_ref(v_params_2195_);
lean_dec_ref(v_ctorNames_2193_);
return v_res_2203_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2209_ = l_Lean_maxRecDepthErrorMessage;
v___x_2210_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2209_);
return v___x_2210_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2211_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__3);
v___x_2212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2211_);
return v___x_2212_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2213_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__4);
v___x_2214_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__2));
v___x_2215_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
lean_ctor_set(v___x_2215_, 1, v___x_2213_);
return v___x_2215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg(lean_object* v_ref_2216_){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v_tag_2220_; 
v___x_2218_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___closed__5);
v___x_2219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2219_, 0, v_ref_2216_);
lean_ctor_set(v___x_2219_, 1, v___x_2218_);
v_tag_2220_ = 1;
struct lean_results_1 _res = {v___x_2219_, v_tag_2220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg___boxed(lean_object* v_ref_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_res_2223_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg(v_ref_2221_);
v_res_2223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2223_, 0, _res.v0);
}
return v_res_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0(lean_object* v_00_u03b1_2224_, lean_object* v_ref_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg(v_ref_2225_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___boxed(lean_object* v_00_u03b1_2233_, lean_object* v_ref_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_){
_start:
{
lean_object* v_res_2240_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0(v_00_u03b1_2233_, v_ref_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_);
v_res_2240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2240_, 0, _res.v0);
}
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec(v___y_2236_);
lean_dec_ref(v___y_2235_);
return v_res_2240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Cases_unifyEqs_x3f(lean_object* v_numEqs_2242_, lean_object* v_mvarId_2243_, lean_object* v_subst_2244_, lean_object* v_caseName_x3f_2245_, uint8_t v_invertBijections_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_){
_start:
{
lean_object* v_toCold_2252_; lean_object* v_currRecDepth_2253_; lean_object* v_ref_2254_; uint16_t v_optionFlags_2255_; uint8_t v_suppressElabErrors_2256_; uint8_t v_checkDeprecated_2257_; uint8_t v_isRecordingDeps_2258_; lean_object* v_maxRecDepth_2259_; lean_object* v___x_2260_; uint8_t v___x_2261_; uint8_t v___x_2288_; 
v_toCold_2252_ = lean_ctor_get(v_a_2249_, 0);
lean_inc_ref(v_toCold_2252_);
v_currRecDepth_2253_ = lean_ctor_get(v_a_2249_, 1);
lean_inc(v_currRecDepth_2253_);
v_ref_2254_ = lean_ctor_get(v_a_2249_, 2);
lean_inc(v_ref_2254_);
v_optionFlags_2255_ = lean_ctor_get_uint16(v_a_2249_, sizeof(void*)*3);
v_suppressElabErrors_2256_ = lean_ctor_get_uint8(v_a_2249_, sizeof(void*)*3 + 2);
v_checkDeprecated_2257_ = lean_ctor_get_uint8(v_a_2249_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2258_ = lean_ctor_get_uint8(v_a_2249_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_2249_);
v_maxRecDepth_2259_ = lean_ctor_get(v_toCold_2252_, 3);
v___x_2260_ = lean_unsigned_to_nat(0u);
v___x_2261_ = lean_nat_dec_eq(v_numEqs_2242_, v___x_2260_);
v___x_2288_ = lean_nat_dec_eq(v_maxRecDepth_2259_, v___x_2260_);
if (v___x_2288_ == 0)
{
uint8_t v___x_2289_; 
v___x_2289_ = lean_nat_dec_eq(v_currRecDepth_2253_, v_maxRecDepth_2259_);
if (v___x_2289_ == 0)
{
goto v___jp_2262_;
}
else
{
lean_dec(v_currRecDepth_2253_);
lean_dec_ref(v_toCold_2252_);
lean_dec(v_caseName_x3f_2245_);
lean_dec(v_subst_2244_);
lean_dec(v_mvarId_2243_);
lean_dec(v_numEqs_2242_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Cases_unifyEqs_x3f_spec__0___redArg(v_ref_2254_);
}
}
else
{
goto v___jp_2262_;
}
v___jp_2262_:
{
if (v___x_2261_ == 0)
{
lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___y_2266_; uint8_t v___y_2267_; 
v___x_2263_ = lean_unsigned_to_nat(1u);
v___x_2264_ = lean_nat_add(v_currRecDepth_2253_, v___x_2263_);
lean_dec(v_currRecDepth_2253_);
v___x_2265_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2265_, 0, v_toCold_2252_);
lean_ctor_set(v___x_2265_, 1, v___x_2264_);
lean_ctor_set(v___x_2265_, 2, v_ref_2254_);
lean_ctor_set_uint16(v___x_2265_, sizeof(void*)*3, v_optionFlags_2255_);
lean_ctor_set_uint8(v___x_2265_, sizeof(void*)*3 + 2, v_suppressElabErrors_2256_);
lean_ctor_set_uint8(v___x_2265_, sizeof(void*)*3 + 3, v_checkDeprecated_2257_);
lean_ctor_set_uint8(v___x_2265_, sizeof(void*)*3 + 4, v_isRecordingDeps_2258_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_mvarId_2243_, v___x_2261_, v_a_2247_, v_a_2248_, v___x_2265_, v_a_2250_);
v___y_2266_ = _res.v0;
v___y_2267_ = _res.v1;
}
if (v___y_2267_ == 0)
{
lean_object* v_fst_2268_; lean_object* v_snd_2269_; lean_object* v___x_2270_; lean_object* v___y_2271_; uint8_t v___y_2272_; 
v_fst_2268_ = lean_ctor_get(v___y_2266_, 0);
lean_inc(v_fst_2268_);
v_snd_2269_ = lean_ctor_get(v___y_2266_, 1);
lean_inc(v_snd_2269_);
lean_dec(v___y_2266_);
v___x_2270_ = ((lean_object*)(l_Lean_Meta_Cases_unifyEqs_x3f___closed__0));
lean_inc(v_caseName_x3f_2245_);
{
struct lean_results_1 _res = l_Lean_Meta_unifyEq_x3f(v_snd_2269_, v_fst_2268_, v_subst_2244_, v___x_2270_, v_caseName_x3f_2245_, v_invertBijections_2246_, v_a_2247_, v_a_2248_, v___x_2265_, v_a_2250_);
v___y_2271_ = _res.v0;
v___y_2272_ = _res.v1;
}
if (v___y_2272_ == 0)
{
if (lean_obj_tag(v___y_2271_) == 1)
{
lean_object* v_val_2273_; lean_object* v_mvarId_2274_; lean_object* v_subst_2275_; lean_object* v_numNewEqs_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v_val_2273_ = lean_ctor_get(v___y_2271_, 0);
lean_inc(v_val_2273_);
lean_dec_ref_known(v___y_2271_, 1);
v_mvarId_2274_ = lean_ctor_get(v_val_2273_, 0);
lean_inc(v_mvarId_2274_);
v_subst_2275_ = lean_ctor_get(v_val_2273_, 1);
lean_inc(v_subst_2275_);
v_numNewEqs_2276_ = lean_ctor_get(v_val_2273_, 2);
lean_inc(v_numNewEqs_2276_);
lean_dec(v_val_2273_);
v___x_2277_ = lean_nat_sub(v_numEqs_2242_, v___x_2263_);
lean_dec(v_numEqs_2242_);
v___x_2278_ = lean_nat_add(v___x_2277_, v_numNewEqs_2276_);
lean_dec(v_numNewEqs_2276_);
lean_dec(v___x_2277_);
v_numEqs_2242_ = v___x_2278_;
v_mvarId_2243_ = v_mvarId_2274_;
v_subst_2244_ = v_subst_2275_;
v_a_2249_ = v___x_2265_;
goto _start;
}
else
{
lean_object* v___x_2281_; uint8_t v_tag_2282_; 
lean_dec(v___y_2271_);
lean_dec_ref_known(v___x_2265_, 3);
lean_dec(v_caseName_x3f_2245_);
lean_dec(v_numEqs_2242_);
v___x_2281_ = lean_box(0);
v_tag_2282_ = 0;
struct lean_results_1 _res = {v___x_2281_, v_tag_2282_};
return _res;
}
}
else
{
uint8_t v_tag_2283_; 
lean_dec_ref_known(v___x_2265_, 3);
lean_dec(v_caseName_x3f_2245_);
lean_dec(v_numEqs_2242_);
v_tag_2283_ = 1;
struct lean_results_1 _res = {v___y_2271_, v_tag_2283_};
return _res;
}
}
else
{
uint8_t v_tag_2284_; 
lean_dec_ref_known(v___x_2265_, 3);
lean_dec(v_caseName_x3f_2245_);
lean_dec(v_subst_2244_);
lean_dec(v_numEqs_2242_);
v_tag_2284_ = 1;
struct lean_results_1 _res = {v___y_2266_, v_tag_2284_};
return _res;
}
}
else
{
lean_object* v___x_2285_; lean_object* v___x_2286_; uint8_t v_tag_2287_; 
lean_dec(v_ref_2254_);
lean_dec(v_currRecDepth_2253_);
lean_dec_ref(v_toCold_2252_);
lean_dec(v_caseName_x3f_2245_);
lean_dec(v_numEqs_2242_);
v___x_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2285_, 0, v_mvarId_2243_);
lean_ctor_set(v___x_2285_, 1, v_subst_2244_);
v___x_2286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2286_, 0, v___x_2285_);
v_tag_2287_ = 0;
struct lean_results_1 _res = {v___x_2286_, v_tag_2287_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Cases_unifyEqs_x3f___boxed(lean_object* v_numEqs_2292_, lean_object* v_mvarId_2293_, lean_object* v_subst_2294_, lean_object* v_caseName_x3f_2295_, lean_object* v_invertBijections_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_){
_start:
{
uint8_t v_invertBijections_boxed_2302_; lean_object* v_res_2303_; 
v_invertBijections_boxed_2302_ = lean_unbox(v_invertBijections_2296_);
{
struct lean_results_1 _res = l_Lean_Meta_Cases_unifyEqs_x3f(v_numEqs_2292_, v_mvarId_2293_, v_subst_2294_, v_caseName_x3f_2295_, v_invertBijections_boxed_2302_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_);
v_res_2303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2303_, 0, _res.v0);
}
lean_dec(v_a_2300_);
lean_dec(v_a_2298_);
lean_dec_ref(v_a_2297_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__0(lean_object* v_snd_2304_, size_t v_sz_2305_, size_t v_i_2306_, lean_object* v_bs_2307_){
_start:
{
uint8_t v___x_2308_; 
v___x_2308_ = lean_usize_dec_lt(v_i_2306_, v_sz_2305_);
if (v___x_2308_ == 0)
{
lean_dec(v_snd_2304_);
return v_bs_2307_;
}
else
{
lean_object* v_v_2309_; lean_object* v___x_2310_; lean_object* v_bs_x27_2311_; lean_object* v___x_2312_; size_t v___x_2313_; size_t v___x_2314_; lean_object* v___x_2315_; 
v_v_2309_ = lean_array_uget(v_bs_2307_, v_i_2306_);
v___x_2310_ = lean_unsigned_to_nat(0u);
v_bs_x27_2311_ = lean_array_uset(v_bs_2307_, v_i_2306_, v___x_2310_);
lean_inc(v_snd_2304_);
v___x_2312_ = l_Lean_Meta_FVarSubst_apply(v_snd_2304_, v_v_2309_);
lean_dec(v_v_2309_);
v___x_2313_ = ((size_t)1ULL);
v___x_2314_ = lean_usize_add(v_i_2306_, v___x_2313_);
v___x_2315_ = lean_array_uset(v_bs_x27_2311_, v_i_2306_, v___x_2312_);
v_i_2306_ = v___x_2314_;
v_bs_2307_ = v___x_2315_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__0___boxed(lean_object* v_snd_2317_, lean_object* v_sz_2318_, lean_object* v_i_2319_, lean_object* v_bs_2320_){
_start:
{
size_t v_sz_boxed_2321_; size_t v_i_boxed_2322_; lean_object* v_res_2323_; 
v_sz_boxed_2321_ = lean_unbox_usize(v_sz_2318_);
lean_dec(v_sz_2318_);
v_i_boxed_2322_ = lean_unbox_usize(v_i_2319_);
lean_dec(v_i_2319_);
v_res_2323_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__0(v_snd_2317_, v_sz_boxed_2321_, v_i_boxed_2322_, v_bs_2320_);
return v_res_2323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1(lean_object* v_numEqs_2324_, uint8_t v_invertBijections_2325_, lean_object* v_as_2326_, size_t v_i_2327_, size_t v_stop_2328_, lean_object* v_b_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_){
_start:
{
lean_object* v_a_2336_; uint8_t v___x_2341_; 
v___x_2341_ = lean_usize_dec_eq(v_i_2327_, v_stop_2328_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v_toInductionSubgoal_2343_; lean_object* v_ctorName_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2371_; 
v___x_2342_ = lean_array_uget(v_as_2326_, v_i_2327_);
v_toInductionSubgoal_2343_ = lean_ctor_get(v___x_2342_, 0);
v_ctorName_2344_ = lean_ctor_get(v___x_2342_, 1);
v_isSharedCheck_2371_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2371_ == 0)
{
v___x_2346_ = v___x_2342_;
v_isShared_2347_ = v_isSharedCheck_2371_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_ctorName_2344_);
lean_inc(v_toInductionSubgoal_2343_);
lean_dec(v___x_2342_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2371_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v_mvarId_2348_; lean_object* v_fields_2349_; lean_object* v_subst_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2370_; 
v_mvarId_2348_ = lean_ctor_get(v_toInductionSubgoal_2343_, 0);
v_fields_2349_ = lean_ctor_get(v_toInductionSubgoal_2343_, 1);
v_subst_2350_ = lean_ctor_get(v_toInductionSubgoal_2343_, 2);
v_isSharedCheck_2370_ = !lean_is_exclusive(v_toInductionSubgoal_2343_);
if (v_isSharedCheck_2370_ == 0)
{
v___x_2352_ = v_toInductionSubgoal_2343_;
v_isShared_2353_ = v_isSharedCheck_2370_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_subst_2350_);
lean_inc(v_fields_2349_);
lean_inc(v_mvarId_2348_);
lean_dec(v_toInductionSubgoal_2343_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2370_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v___y_2354_; uint8_t v___y_2355_; 
lean_inc_ref(v___y_2332_);
lean_inc(v_ctorName_2344_);
lean_inc(v_numEqs_2324_);
{
struct lean_results_1 _res = l_Lean_Meta_Cases_unifyEqs_x3f(v_numEqs_2324_, v_mvarId_2348_, v_subst_2350_, v_ctorName_2344_, v_invertBijections_2325_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_);
v___y_2354_ = _res.v0;
v___y_2355_ = _res.v1;
}
if (v___y_2355_ == 0)
{
if (!lean_is_scalar(v___y_2354_))
{
lean_object* v_val_2356_; lean_object* v_fst_2357_; lean_object* v_snd_2358_; size_t v_sz_2359_; size_t v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2363_; 
v_val_2356_ = lean_ctor_get(v___y_2354_, 0);
lean_inc(v_val_2356_);
lean_dec_ref_known(v___y_2354_, 1);
v_fst_2357_ = lean_ctor_get(v_val_2356_, 0);
lean_inc(v_fst_2357_);
v_snd_2358_ = lean_ctor_get(v_val_2356_, 1);
lean_inc_n(v_snd_2358_, 2);
lean_dec(v_val_2356_);
v_sz_2359_ = lean_array_size(v_fields_2349_);
v___x_2360_ = ((size_t)0ULL);
v___x_2361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__0(v_snd_2358_, v_sz_2359_, v___x_2360_, v_fields_2349_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 2, v_snd_2358_);
lean_ctor_set(v___x_2352_, 1, v___x_2361_);
lean_ctor_set(v___x_2352_, 0, v_fst_2357_);
v___x_2363_ = v___x_2352_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_fst_2357_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v___x_2361_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_snd_2358_);
v___x_2363_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
lean_object* v___x_2365_; 
if (v_isShared_2347_ == 0)
{
lean_ctor_set(v___x_2346_, 0, v___x_2363_);
v___x_2365_ = v___x_2346_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v___x_2363_);
lean_ctor_set(v_reuseFailAlloc_2367_, 1, v_ctorName_2344_);
v___x_2365_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
lean_object* v___x_2366_; 
v___x_2366_ = lean_array_push(v_b_2329_, v___x_2365_);
v_a_2336_ = v___x_2366_;
goto v___jp_2335_;
}
}
}
else
{
lean_del_object(v___x_2352_);
lean_dec_ref(v_fields_2349_);
lean_del_object(v___x_2346_);
lean_dec(v_ctorName_2344_);
v_a_2336_ = v_b_2329_;
goto v___jp_2335_;
}
}
else
{
uint8_t v_tag_2369_; 
lean_del_object(v___x_2352_);
lean_dec_ref(v_fields_2349_);
lean_del_object(v___x_2346_);
lean_dec(v_ctorName_2344_);
lean_dec_ref(v_b_2329_);
lean_dec(v_numEqs_2324_);
v_tag_2369_ = 1;
struct lean_results_1 _res = {v___y_2354_, v_tag_2369_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2372_; 
lean_dec(v_numEqs_2324_);
v_tag_2372_ = 0;
struct lean_results_1 _res = {v_b_2329_, v_tag_2372_};
return _res;
}
v___jp_2335_:
{
size_t v___x_2337_; size_t v___x_2338_; 
v___x_2337_ = ((size_t)1ULL);
v___x_2338_ = lean_usize_add(v_i_2327_, v___x_2337_);
v_i_2327_ = v___x_2338_;
v_b_2329_ = v_a_2336_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1___boxed(lean_object* v_numEqs_2373_, lean_object* v_invertBijections_2374_, lean_object* v_as_2375_, lean_object* v_i_2376_, lean_object* v_stop_2377_, lean_object* v_b_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_){
_start:
{
uint8_t v_invertBijections_boxed_2384_; size_t v_i_boxed_2385_; size_t v_stop_boxed_2386_; lean_object* v_res_2387_; 
v_invertBijections_boxed_2384_ = lean_unbox(v_invertBijections_2374_);
v_i_boxed_2385_ = lean_unbox_usize(v_i_2376_);
lean_dec(v_i_2376_);
v_stop_boxed_2386_ = lean_unbox_usize(v_stop_2377_);
lean_dec(v_stop_2377_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1(v_numEqs_2373_, v_invertBijections_boxed_2384_, v_as_2375_, v_i_boxed_2385_, v_stop_boxed_2386_, v_b_2378_, v___y_2379_, v___y_2380_, v___y_2381_, v___y_2382_);
v_res_2387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2387_, 0, _res.v0);
}
lean_dec(v___y_2382_);
lean_dec_ref(v___y_2381_);
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2379_);
lean_dec_ref(v_as_2375_);
return v_res_2387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1(lean_object* v_numEqs_2390_, uint8_t v_invertBijections_2391_, lean_object* v_as_2392_, lean_object* v_start_2393_, lean_object* v_stop_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_){
_start:
{
lean_object* v___x_2400_; uint8_t v___x_2401_; 
v___x_2400_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1___closed__0));
v___x_2401_ = lean_nat_dec_lt(v_start_2393_, v_stop_2394_);
if (v___x_2401_ == 0)
{
uint8_t v_tag_2402_; 
lean_dec(v_numEqs_2390_);
v_tag_2402_ = 0;
struct lean_results_1 _res = {v___x_2400_, v_tag_2402_};
return _res;
}
else
{
lean_object* v___x_2403_; uint8_t v___x_2404_; 
v___x_2403_ = lean_array_get_size(v_as_2392_);
v___x_2404_ = lean_nat_dec_le(v_stop_2394_, v___x_2403_);
if (v___x_2404_ == 0)
{
uint8_t v___x_2405_; 
v___x_2405_ = lean_nat_dec_lt(v_start_2393_, v___x_2403_);
if (v___x_2405_ == 0)
{
uint8_t v_tag_2406_; 
lean_dec(v_numEqs_2390_);
v_tag_2406_ = 0;
struct lean_results_1 _res = {v___x_2400_, v_tag_2406_};
return _res;
}
else
{
size_t v___x_2407_; size_t v___x_2408_; 
v___x_2407_ = lean_usize_of_nat(v_start_2393_);
v___x_2408_ = lean_usize_of_nat(v___x_2403_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1(v_numEqs_2390_, v_invertBijections_2391_, v_as_2392_, v___x_2407_, v___x_2408_, v___x_2400_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_);
}
}
else
{
size_t v___x_2411_; size_t v___x_2412_; 
v___x_2411_ = lean_usize_of_nat(v_start_2393_);
v___x_2412_ = lean_usize_of_nat(v_stop_2394_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1_spec__1(v_numEqs_2390_, v_invertBijections_2391_, v_as_2392_, v___x_2411_, v___x_2412_, v___x_2400_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1___boxed(lean_object* v_numEqs_2415_, lean_object* v_invertBijections_2416_, lean_object* v_as_2417_, lean_object* v_start_2418_, lean_object* v_stop_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
uint8_t v_invertBijections_boxed_2425_; lean_object* v_res_2426_; 
v_invertBijections_boxed_2425_ = lean_unbox(v_invertBijections_2416_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1(v_numEqs_2415_, v_invertBijections_boxed_2425_, v_as_2417_, v_start_2418_, v_stop_2419_, v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_);
v_res_2426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2426_, 0, _res.v0);
}
lean_dec(v___y_2423_);
lean_dec_ref(v___y_2422_);
lean_dec(v___y_2421_);
lean_dec_ref(v___y_2420_);
lean_dec(v_stop_2419_);
lean_dec(v_start_2418_);
lean_dec_ref(v_as_2417_);
return v_res_2426_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs(lean_object* v_numEqs_2427_, lean_object* v_subgoals_2428_, uint8_t v_invertBijections_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_){
_start:
{
lean_object* v___x_2435_; lean_object* v___x_2436_; 
v___x_2435_ = lean_unsigned_to_nat(0u);
v___x_2436_ = lean_array_get_size(v_subgoals_2428_);
return l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs_spec__1(v_numEqs_2427_, v_invertBijections_2429_, v_subgoals_2428_, v___x_2435_, v___x_2436_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs___boxed(lean_object* v_numEqs_2439_, lean_object* v_subgoals_2440_, lean_object* v_invertBijections_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_){
_start:
{
uint8_t v_invertBijections_boxed_2447_; lean_object* v_res_2448_; 
v_invertBijections_boxed_2447_ = lean_unbox(v_invertBijections_2441_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs(v_numEqs_2439_, v_subgoals_2440_, v_invertBijections_boxed_2447_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_);
v_res_2448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2448_, 0, _res.v0);
}
lean_dec(v_a_2445_);
lean_dec_ref(v_a_2444_);
lean_dec(v_a_2443_);
lean_dec_ref(v_a_2442_);
lean_dec_ref(v_subgoals_2440_);
return v_res_2448_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0(lean_object* v___x_2461_, lean_object* v_ctx_2462_, lean_object* v_mvarId_2463_, lean_object* v_majorFVarId_2464_, lean_object* v_givenNames_2465_, uint8_t v_useNatCasesAuxOn_2466_, lean_object* v_interestingCtors_x3f_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_){
_start:
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_infer_type(v___x_2461_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
if (lean_ptr_tag(v___x_2473_) == 0)
{
lean_object* v_a_2474_; lean_object* v___y_2475_; uint8_t v___y_2476_; 
v_a_2474_ = lean_ctor_get(v___x_2473_, 0);
lean_inc(v_a_2474_);
lean_dec_ref_known(v___x_2473_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getInductiveUniverseAndParams(v_a_2474_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
if (v___y_2476_ == 0)
{
lean_object* v_fst_2477_; lean_object* v_snd_2478_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; lean_object* v___y_2497_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v___y_2505_; lean_object* v___y_2506_; 
v_fst_2477_ = lean_ctor_get(v___y_2475_, 0);
lean_inc(v_fst_2477_);
v_snd_2478_ = lean_ctor_get(v___y_2475_, 1);
lean_inc(v_snd_2478_);
lean_dec(v___y_2475_);
if (lean_obj_tag(v_interestingCtors_x3f_2467_) == 1)
{
lean_object* v_val_2516_; lean_object* v___x_2517_; lean_object* v_env_2518_; lean_object* v___x_2519_; uint8_t v___x_2520_; uint8_t v___x_2521_; lean_object* v___x_2522_; 
v_val_2516_ = lean_ctor_get(v_interestingCtors_x3f_2467_, 0);
lean_inc(v_val_2516_);
lean_dec_ref_known(v_interestingCtors_x3f_2467_, 1);
v___x_2517_ = lean_st_ref_get(v___y_2471_);
v_env_2518_ = lean_ctor_get(v___x_2517_, 0);
lean_inc_ref(v_env_2518_);
lean_dec(v___x_2517_);
v___x_2519_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__6));
v___x_2520_ = 1;
v___x_2521_ = l_Lean_Environment_contains(v_env_2518_, v___x_2519_, v___x_2520_);
lean_dec_ref(v_env_2518_);
v___x_2522_ = lean_st_ref_get(v___y_2471_);
if (v___x_2521_ == 0)
{
lean_dec(v___x_2522_);
lean_dec(v_val_2516_);
v___y_2503_ = v___y_2468_;
v___y_2504_ = v___y_2469_;
v___y_2505_ = v___y_2470_;
v___y_2506_ = v___y_2471_;
goto v___jp_2502_;
}
else
{
lean_object* v_inductiveVal_2523_; lean_object* v_toConstantVal_2524_; lean_object* v_ctors_2525_; lean_object* v_name_2526_; lean_object* v_env_2527_; lean_object* v___x_2528_; uint8_t v___x_2529_; 
v_inductiveVal_2523_ = lean_ctor_get(v_ctx_2462_, 0);
v_toConstantVal_2524_ = lean_ctor_get(v_inductiveVal_2523_, 0);
v_ctors_2525_ = lean_ctor_get(v_inductiveVal_2523_, 4);
v_name_2526_ = lean_ctor_get(v_toConstantVal_2524_, 0);
v_env_2527_ = lean_ctor_get(v___x_2522_, 0);
lean_inc_ref(v_env_2527_);
lean_dec(v___x_2522_);
lean_inc(v_name_2526_);
v___x_2528_ = l_Lean_mkCtorIdxName(v_name_2526_);
v___x_2529_ = l_Lean_Environment_contains(v_env_2527_, v___x_2528_, v___x_2520_);
lean_dec(v___x_2528_);
lean_dec_ref(v_env_2527_);
if (v___x_2529_ == 0)
{
lean_dec(v_val_2516_);
v___y_2503_ = v___y_2468_;
v___y_2504_ = v___y_2469_;
v___y_2505_ = v___y_2470_;
v___y_2506_ = v___y_2471_;
goto v___jp_2502_;
}
else
{
lean_object* v___x_2530_; lean_object* v___x_2531_; uint8_t v___x_2532_; 
v___x_2530_ = lean_array_get_size(v_val_2516_);
v___x_2531_ = lean_unsigned_to_nat(0u);
v___x_2532_ = lean_nat_dec_eq(v___x_2530_, v___x_2531_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; uint8_t v___x_2534_; 
v___x_2533_ = l_List_lengthTR___redArg(v_ctors_2525_);
v___x_2534_ = lean_nat_dec_lt(v___x_2530_, v___x_2533_);
lean_dec(v___x_2533_);
if (v___x_2534_ == 0)
{
lean_dec(v_val_2516_);
v___y_2503_ = v___y_2468_;
v___y_2504_ = v___y_2469_;
v___y_2505_ = v___y_2470_;
v___y_2506_ = v___y_2471_;
goto v___jp_2502_;
}
else
{
lean_object* v___y_2535_; uint8_t v___y_2536_; 
lean_inc(v_name_2526_);
lean_dec_ref(v_ctx_2462_);
lean_inc(v_val_2516_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSparseCasesOn(v_name_2526_, v_val_2516_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
v___y_2535_ = _res.v0;
v___y_2536_ = _res.v1;
}
if (v___y_2536_ == 0)
{
lean_object* v___y_2537_; uint8_t v___y_2538_; 
lean_inc(v_majorFVarId_2464_);
{
struct lean_results_1 _res = l_Lean_MVarId_induction(v_mvarId_2463_, v_majorFVarId_2464_, v___y_2535_, v_givenNames_2465_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
v___y_2537_ = _res.v0;
v___y_2538_ = _res.v1;
}
if (v___y_2538_ == 0)
{
lean_object* v___x_2539_; uint8_t v_tag_2540_; 
v___x_2539_ = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals(v___y_2537_, v_val_2516_, v_majorFVarId_2464_, v_fst_2477_, v_snd_2478_);
lean_dec(v_snd_2478_);
lean_dec(v_val_2516_);
v_tag_2540_ = 0;
struct lean_results_1 _res = {v___x_2539_, v_tag_2540_};
return _res;
}
else
{
uint8_t v_tag_2541_; 
lean_dec(v_val_2516_);
lean_dec(v_snd_2478_);
lean_dec(v_fst_2477_);
lean_dec(v_majorFVarId_2464_);
v_tag_2541_ = 1;
struct lean_results_1 _res = {v___y_2537_, v_tag_2541_};
return _res;
}
}
else
{
uint8_t v_tag_2542_; 
lean_dec(v_val_2516_);
lean_dec(v_snd_2478_);
lean_dec(v_fst_2477_);
lean_dec_ref(v_givenNames_2465_);
lean_dec(v_majorFVarId_2464_);
lean_dec(v_mvarId_2463_);
v_tag_2542_ = 1;
struct lean_results_1 _res = {v___y_2535_, v_tag_2542_};
return _res;
}
}
}
else
{
lean_dec(v_val_2516_);
v___y_2503_ = v___y_2468_;
v___y_2504_ = v___y_2469_;
v___y_2505_ = v___y_2470_;
v___y_2506_ = v___y_2471_;
goto v___jp_2502_;
}
}
}
}
else
{
lean_dec(v_interestingCtors_x3f_2467_);
v___y_2503_ = v___y_2468_;
v___y_2504_ = v___y_2469_;
v___y_2505_ = v___y_2470_;
v___y_2506_ = v___y_2471_;
goto v___jp_2502_;
}
v___jp_2479_:
{
lean_object* v_inductiveVal_2485_; lean_object* v_ctors_2486_; lean_object* v___x_2487_; lean_object* v___y_2488_; uint8_t v___y_2489_; 
v_inductiveVal_2485_ = lean_ctor_get(v_ctx_2462_, 0);
lean_inc_ref(v_inductiveVal_2485_);
lean_dec_ref(v_ctx_2462_);
v_ctors_2486_ = lean_ctor_get(v_inductiveVal_2485_, 4);
lean_inc(v_ctors_2486_);
lean_dec_ref(v_inductiveVal_2485_);
v___x_2487_ = lean_array_mk(v_ctors_2486_);
lean_inc(v_majorFVarId_2464_);
{
struct lean_results_1 _res = l_Lean_MVarId_induction(v_mvarId_2463_, v_majorFVarId_2464_, v___y_2484_, v_givenNames_2465_, v___y_2480_, v___y_2482_, v___y_2481_, v___y_2483_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
lean_object* v___x_2490_; uint8_t v_tag_2491_; 
v___x_2490_ = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_toCasesSubgoals(v___y_2488_, v___x_2487_, v_majorFVarId_2464_, v_fst_2477_, v_snd_2478_);
lean_dec(v_snd_2478_);
lean_dec_ref(v___x_2487_);
v_tag_2491_ = 0;
struct lean_results_1 _res = {v___x_2490_, v_tag_2491_};
return _res;
}
else
{
uint8_t v_tag_2492_; 
lean_dec_ref(v___x_2487_);
lean_dec(v_snd_2478_);
lean_dec(v_fst_2477_);
lean_dec(v_majorFVarId_2464_);
v_tag_2492_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2492_};
return _res;
}
}
v___jp_2493_:
{
lean_object* v_inductiveVal_2498_; lean_object* v_toConstantVal_2499_; lean_object* v_name_2500_; lean_object* v___x_2501_; 
v_inductiveVal_2498_ = lean_ctor_get(v_ctx_2462_, 0);
v_toConstantVal_2499_ = lean_ctor_get(v_inductiveVal_2498_, 0);
v_name_2500_ = lean_ctor_get(v_toConstantVal_2499_, 0);
lean_inc(v_name_2500_);
v___x_2501_ = l_Lean_mkCasesOnName(v_name_2500_);
v___y_2480_ = v___y_2494_;
v___y_2481_ = v___y_2495_;
v___y_2482_ = v___y_2496_;
v___y_2483_ = v___y_2497_;
v___y_2484_ = v___x_2501_;
goto v___jp_2479_;
}
v___jp_2502_:
{
lean_object* v___x_2507_; 
v___x_2507_ = lean_st_ref_get(v___y_2506_);
if (v_useNatCasesAuxOn_2466_ == 0)
{
lean_dec(v___x_2507_);
v___y_2494_ = v___y_2503_;
v___y_2495_ = v___y_2505_;
v___y_2496_ = v___y_2504_;
v___y_2497_ = v___y_2506_;
goto v___jp_2493_;
}
else
{
lean_object* v_inductiveVal_2508_; lean_object* v_toConstantVal_2509_; lean_object* v_env_2510_; lean_object* v_name_2511_; lean_object* v___x_2512_; uint8_t v___x_2513_; 
v_inductiveVal_2508_ = lean_ctor_get(v_ctx_2462_, 0);
v_toConstantVal_2509_ = lean_ctor_get(v_inductiveVal_2508_, 0);
v_env_2510_ = lean_ctor_get(v___x_2507_, 0);
lean_inc_ref(v_env_2510_);
lean_dec(v___x_2507_);
v_name_2511_ = lean_ctor_get(v_toConstantVal_2509_, 0);
v___x_2512_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__1));
v___x_2513_ = lean_name_eq(v_name_2511_, v___x_2512_);
if (v___x_2513_ == 0)
{
lean_dec_ref(v_env_2510_);
v___y_2494_ = v___y_2503_;
v___y_2495_ = v___y_2505_;
v___y_2496_ = v___y_2504_;
v___y_2497_ = v___y_2506_;
goto v___jp_2493_;
}
else
{
lean_object* v___x_2514_; uint8_t v___x_2515_; 
v___x_2514_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___closed__3));
v___x_2515_ = l_Lean_Environment_contains(v_env_2510_, v___x_2514_, v___x_2513_);
lean_dec_ref(v_env_2510_);
if (v___x_2515_ == 0)
{
v___y_2494_ = v___y_2503_;
v___y_2495_ = v___y_2505_;
v___y_2496_ = v___y_2504_;
v___y_2497_ = v___y_2506_;
goto v___jp_2493_;
}
else
{
v___y_2480_ = v___y_2503_;
v___y_2481_ = v___y_2505_;
v___y_2482_ = v___y_2504_;
v___y_2483_ = v___y_2506_;
v___y_2484_ = v___x_2514_;
goto v___jp_2479_;
}
}
}
}
}
else
{
uint8_t v_tag_2543_; 
lean_dec(v_interestingCtors_x3f_2467_);
lean_dec_ref(v_givenNames_2465_);
lean_dec(v_majorFVarId_2464_);
lean_dec(v_mvarId_2463_);
lean_dec_ref(v_ctx_2462_);
v_tag_2543_ = 1;
struct lean_results_1 _res = {v___y_2475_, v_tag_2543_};
return _res;
}
}
else
{
lean_object* v_a_2544_; uint8_t v_tag_2545_; 
lean_dec(v_interestingCtors_x3f_2467_);
lean_dec_ref(v_givenNames_2465_);
lean_dec(v_majorFVarId_2464_);
lean_dec(v_mvarId_2463_);
lean_dec_ref(v_ctx_2462_);
v_a_2544_ = lean_ctor_get(v___x_2473_, 0);
lean_inc(v_a_2544_);
lean_dec_ref_known(v___x_2473_, 1);
v_tag_2545_ = 1;
struct lean_results_1 _res = {v_a_2544_, v_tag_2545_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___boxed(lean_object* v___x_2546_, lean_object* v_ctx_2547_, lean_object* v_mvarId_2548_, lean_object* v_majorFVarId_2549_, lean_object* v_givenNames_2550_, lean_object* v_useNatCasesAuxOn_2551_, lean_object* v_interestingCtors_x3f_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
uint8_t v_useNatCasesAuxOn_boxed_2558_; lean_object* v_res_2559_; 
v_useNatCasesAuxOn_boxed_2558_ = lean_unbox(v_useNatCasesAuxOn_2551_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0(v___x_2546_, v_ctx_2547_, v_mvarId_2548_, v_majorFVarId_2549_, v_givenNames_2550_, v_useNatCasesAuxOn_boxed_2558_, v_interestingCtors_x3f_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
v_res_2559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2559_, 0, _res.v0);
}
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
return v_res_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn(lean_object* v_mvarId_2560_, lean_object* v_majorFVarId_2561_, lean_object* v_givenNames_2562_, lean_object* v_ctx_2563_, uint8_t v_useNatCasesAuxOn_2564_, lean_object* v_interestingCtors_x3f_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_){
_start:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___f_2573_; 
lean_inc(v_majorFVarId_2561_);
v___x_2571_ = l_Lean_mkFVar(v_majorFVarId_2561_);
v___x_2572_ = lean_box(v_useNatCasesAuxOn_2564_);
lean_inc(v_mvarId_2560_);
v___f_2573_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___lam__0___boxed), 12, 7);
lean_closure_set(v___f_2573_, 0, v___x_2571_);
lean_closure_set(v___f_2573_, 1, v_ctx_2563_);
lean_closure_set(v___f_2573_, 2, v_mvarId_2560_);
lean_closure_set(v___f_2573_, 3, v_majorFVarId_2561_);
lean_closure_set(v___f_2573_, 4, v_givenNames_2562_);
lean_closure_set(v___f_2573_, 5, v___x_2572_);
lean_closure_set(v___f_2573_, 6, v_interestingCtors_x3f_2565_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_2560_, v___f_2573_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn___boxed(lean_object* v_mvarId_2576_, lean_object* v_majorFVarId_2577_, lean_object* v_givenNames_2578_, lean_object* v_ctx_2579_, lean_object* v_useNatCasesAuxOn_2580_, lean_object* v_interestingCtors_x3f_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_){
_start:
{
uint8_t v_useNatCasesAuxOn_boxed_2587_; lean_object* v_res_2588_; 
v_useNatCasesAuxOn_boxed_2587_ = lean_unbox(v_useNatCasesAuxOn_2580_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn(v_mvarId_2576_, v_majorFVarId_2577_, v_givenNames_2578_, v_ctx_2579_, v_useNatCasesAuxOn_boxed_2587_, v_interestingCtors_x3f_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_);
v_res_2588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2588_, 0, _res.v0);
}
lean_dec(v_a_2585_);
lean_dec_ref(v_a_2584_);
lean_dec(v_a_2583_);
lean_dec_ref(v_a_2582_);
return v_res_2588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0(lean_object* v_cls_2592_, lean_object* v_msg_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_){
_start:
{
lean_object* v_ref_2599_; lean_object* v___y_2600_; uint8_t v___y_2601_; lean_object* v___x_2602_; lean_object* v_traceState_2603_; lean_object* v_env_2604_; lean_object* v_nextMacroScope_2605_; lean_object* v_ngen_2606_; lean_object* v_auxDeclNGen_2607_; lean_object* v_cache_2608_; lean_object* v_recordedDeps_2609_; lean_object* v_messages_2610_; lean_object* v_infoState_2611_; lean_object* v_snapshotTasks_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2640_; 
v_ref_2599_ = lean_ctor_get(v___y_2596_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_throwInductiveTypeExpected_spec__0_spec__0(v_msg_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_);
v___y_2600_ = _res.v0;
v___y_2601_ = _res.v1;
}
v___x_2602_ = lean_st_ref_take(v___y_2597_);
v_traceState_2603_ = lean_ctor_get(v___x_2602_, 4);
v_env_2604_ = lean_ctor_get(v___x_2602_, 0);
v_nextMacroScope_2605_ = lean_ctor_get(v___x_2602_, 1);
v_ngen_2606_ = lean_ctor_get(v___x_2602_, 2);
v_auxDeclNGen_2607_ = lean_ctor_get(v___x_2602_, 3);
v_cache_2608_ = lean_ctor_get(v___x_2602_, 5);
v_recordedDeps_2609_ = lean_ctor_get(v___x_2602_, 6);
v_messages_2610_ = lean_ctor_get(v___x_2602_, 7);
v_infoState_2611_ = lean_ctor_get(v___x_2602_, 8);
v_snapshotTasks_2612_ = lean_ctor_get(v___x_2602_, 9);
v_isSharedCheck_2640_ = !lean_is_exclusive(v___x_2602_);
if (v_isSharedCheck_2640_ == 0)
{
v___x_2614_ = v___x_2602_;
v_isShared_2615_ = v_isSharedCheck_2640_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_snapshotTasks_2612_);
lean_inc(v_infoState_2611_);
lean_inc(v_messages_2610_);
lean_inc(v_recordedDeps_2609_);
lean_inc(v_cache_2608_);
lean_inc(v_traceState_2603_);
lean_inc(v_auxDeclNGen_2607_);
lean_inc(v_ngen_2606_);
lean_inc(v_nextMacroScope_2605_);
lean_inc(v_env_2604_);
lean_dec(v___x_2602_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2640_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
uint64_t v_tid_2616_; lean_object* v_traces_2617_; lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2639_; 
v_tid_2616_ = lean_ctor_get_uint64(v_traceState_2603_, sizeof(void*)*1);
v_traces_2617_ = lean_ctor_get(v_traceState_2603_, 0);
v_isSharedCheck_2639_ = !lean_is_exclusive(v_traceState_2603_);
if (v_isSharedCheck_2639_ == 0)
{
v___x_2619_ = v_traceState_2603_;
v_isShared_2620_ = v_isSharedCheck_2639_;
goto v_resetjp_2618_;
}
else
{
lean_inc(v_traces_2617_);
lean_dec(v_traceState_2603_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2639_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; double v___x_2623_; uint8_t v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2632_; 
v___x_2621_ = lean_box(0);
v___x_2622_ = lean_box(0);
v___x_2623_ = lean_float_of_bits(0ULL);
v___x_2624_ = 0;
v___x_2625_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__0));
v___x_2626_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2626_, 0, v_cls_2592_);
lean_ctor_set(v___x_2626_, 1, v___x_2622_);
lean_ctor_set(v___x_2626_, 2, v___x_2625_);
lean_ctor_set_float(v___x_2626_, sizeof(void*)*3, v___x_2623_);
lean_ctor_set_float(v___x_2626_, sizeof(void*)*3 + 8, v___x_2623_);
lean_ctor_set_uint8(v___x_2626_, sizeof(void*)*3 + 16, v___x_2624_);
v___x_2627_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___closed__1));
v___x_2628_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2626_);
lean_ctor_set(v___x_2628_, 1, v___y_2600_);
lean_ctor_set(v___x_2628_, 2, v___x_2627_);
lean_inc(v_ref_2599_);
v___x_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2629_, 0, v_ref_2599_);
lean_ctor_set(v___x_2629_, 1, v___x_2628_);
v___x_2630_ = l_Lean_PersistentArray_push___redArg(v_traces_2617_, v___x_2629_);
if (v_isShared_2620_ == 0)
{
lean_ctor_set(v___x_2619_, 0, v___x_2630_);
v___x_2632_ = v___x_2619_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v___x_2630_);
lean_ctor_set_uint64(v_reuseFailAlloc_2638_, sizeof(void*)*1, v_tid_2616_);
v___x_2632_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
lean_object* v___x_2634_; 
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 4, v___x_2632_);
v___x_2634_ = v___x_2614_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_env_2604_);
lean_ctor_set(v_reuseFailAlloc_2637_, 1, v_nextMacroScope_2605_);
lean_ctor_set(v_reuseFailAlloc_2637_, 2, v_ngen_2606_);
lean_ctor_set(v_reuseFailAlloc_2637_, 3, v_auxDeclNGen_2607_);
lean_ctor_set(v_reuseFailAlloc_2637_, 4, v___x_2632_);
lean_ctor_set(v_reuseFailAlloc_2637_, 5, v_cache_2608_);
lean_ctor_set(v_reuseFailAlloc_2637_, 6, v_recordedDeps_2609_);
lean_ctor_set(v_reuseFailAlloc_2637_, 7, v_messages_2610_);
lean_ctor_set(v_reuseFailAlloc_2637_, 8, v_infoState_2611_);
lean_ctor_set(v_reuseFailAlloc_2637_, 9, v_snapshotTasks_2612_);
v___x_2634_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
lean_object* v___x_2635_; uint8_t v_tag_2636_; 
v___x_2635_ = lean_st_ref_put(v___y_2597_, v___x_2634_);
v_tag_2636_ = 0;
struct lean_results_1 _res = {v___x_2621_, v_tag_2636_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0___boxed(lean_object* v_cls_2641_, lean_object* v_msg_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_){
_start:
{
lean_object* v_res_2648_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0(v_cls_2641_, v_msg_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_);
v_res_2648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2648_, 0, _res.v0);
}
lean_dec(v___y_2646_);
lean_dec_ref(v___y_2645_);
lean_dec(v___y_2644_);
lean_dec_ref(v___y_2643_);
return v_res_2648_;
}
}
static lean_object* _init_l_Lean_Meta_Cases_cases___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2662_; lean_object* v___x_2663_; 
v___x_2662_ = ((lean_object*)(l_Lean_Meta_Cases_cases___lam__0___closed__8));
v___x_2663_ = l_Lean_stringToMessageData(v___x_2662_);
return v___x_2663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Cases_cases___lam__0(lean_object* v_mvarId_2664_, lean_object* v___x_2665_, lean_object* v_majorFVarId_2666_, lean_object* v_givenNames_2667_, lean_object* v_interestingCtors_x3f_2668_, uint8_t v_invertBijections_2669_, lean_object* v___x_2670_, uint8_t v_useNatCasesAuxOn_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_){
_start:
{
lean_object* v___y_2677_; uint8_t v___y_2678_; 
lean_inc(v___x_2665_);
lean_inc(v_mvarId_2664_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2664_, v___x_2665_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
v___y_2677_ = _res.v0;
v___y_2678_ = _res.v1;
}
if (v___y_2678_ == 0)
{
lean_object* v___y_2679_; uint8_t v___y_2680_; 
lean_dec(v___y_2677_);
lean_inc(v_majorFVarId_2666_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_mkCasesContext_x3f(v_majorFVarId_2666_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
v___y_2679_ = _res.v0;
v___y_2680_ = _res.v1;
}
if (v___y_2680_ == 0)
{
if (!lean_is_scalar(v___y_2679_))
{
lean_object* v_val_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2732_; 
lean_dec(v___x_2665_);
v_val_2685_ = lean_ctor_get(v___y_2679_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___y_2679_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2687_ = v___y_2679_;
v_isShared_2688_ = v_isSharedCheck_2732_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_val_2685_);
lean_dec(v___y_2679_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2732_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v___y_2689_; uint8_t v___y_2690_; 
lean_inc(v_val_2685_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_hasIndepIndices(v_val_2685_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
v___y_2689_ = _res.v0;
v___y_2690_ = _res.v1;
}
if (v___y_2690_ == 0)
{
uint8_t v___x_2691_; 
v___x_2691_ = lean_unbox(v___y_2689_);
if (v___x_2691_ == 0)
{
lean_object* v___y_2692_; uint8_t v___y_2693_; 
{
struct lean_results_1 _res = l_Lean_Meta_generalizeIndices(v_mvarId_2664_, v_majorFVarId_2666_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
v___y_2692_ = _res.v0;
v___y_2693_ = _res.v1;
}
if (v___y_2693_ == 0)
{
lean_object* v___y_2695_; lean_object* v___y_2696_; lean_object* v___y_2697_; lean_object* v___y_2698_; lean_object* v_toCold_2709_; lean_object* v_options_2710_; uint8_t v_hasTrace_2711_; 
v_toCold_2709_ = lean_ctor_get(v___y_2674_, 0);
v_options_2710_ = lean_ctor_get(v_toCold_2709_, 2);
v_hasTrace_2711_ = lean_ctor_get_uint8(v_options_2710_, sizeof(void*)*1);
if (v_hasTrace_2711_ == 0)
{
lean_del_object(v___x_2687_);
lean_dec_ref(v___x_2670_);
v___y_2695_ = v___y_2672_;
v___y_2696_ = v___y_2673_;
v___y_2697_ = v___y_2674_;
v___y_2698_ = v___y_2675_;
goto v___jp_2694_;
}
else
{
lean_object* v_inheritedTraceOptions_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v_inheritedTraceOptions_2712_ = lean_ctor_get(v_toCold_2709_, 11);
v___x_2713_ = ((lean_object*)(l_Lean_Meta_Cases_cases___lam__0___closed__4));
v___x_2714_ = ((lean_object*)(l_Lean_Meta_Cases_cases___lam__0___closed__5));
v___x_2715_ = l_Lean_Name_mkStr3(v___x_2713_, v___x_2714_, v___x_2670_);
v___x_2716_ = ((lean_object*)(l_Lean_Meta_Cases_cases___lam__0___closed__7));
lean_inc(v___x_2715_);
v___x_2717_ = l_Lean_Name_append(v___x_2716_, v___x_2715_);
v___x_2718_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2712_, v_options_2710_, v___x_2717_);
lean_dec(v___x_2717_);
if (v___x_2718_ == 0)
{
lean_dec(v___x_2715_);
lean_del_object(v___x_2687_);
v___y_2695_ = v___y_2672_;
v___y_2696_ = v___y_2673_;
v___y_2697_ = v___y_2674_;
v___y_2698_ = v___y_2675_;
goto v___jp_2694_;
}
else
{
lean_object* v_mvarId_2719_; lean_object* v___x_2720_; lean_object* v___x_2722_; 
v_mvarId_2719_ = lean_ctor_get(v___y_2692_, 0);
v___x_2720_ = lean_obj_once(&l_Lean_Meta_Cases_cases___lam__0___closed__9, &l_Lean_Meta_Cases_cases___lam__0___closed__9_once, _init_l_Lean_Meta_Cases_cases___lam__0___closed__9);
lean_inc(v_mvarId_2719_);
if (v_isShared_2688_ == 0)
{
lean_ctor_set_tag(v___x_2687_, 2);
lean_ctor_set(v___x_2687_, 0, v_mvarId_2719_);
v___x_2722_ = v___x_2687_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v_mvarId_2719_);
v___x_2722_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
lean_object* v___x_2723_; lean_object* v___y_2724_; uint8_t v___y_2725_; 
v___x_2723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2723_, 0, v___x_2720_);
lean_ctor_set(v___x_2723_, 1, v___x_2722_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Cases_cases_spec__0(v___x_2715_, v___x_2723_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
v___y_2724_ = _res.v0;
v___y_2725_ = _res.v1;
}
if (v___y_2725_ == 0)
{
lean_dec(v___y_2724_);
v___y_2695_ = v___y_2672_;
v___y_2696_ = v___y_2673_;
v___y_2697_ = v___y_2674_;
v___y_2698_ = v___y_2675_;
goto v___jp_2694_;
}
else
{
uint8_t v_tag_2726_; 
lean_dec(v___y_2692_);
lean_dec(v___y_2689_);
lean_dec(v_val_2685_);
lean_dec(v_interestingCtors_x3f_2668_);
lean_dec_ref(v_givenNames_2667_);
v_tag_2726_ = 1;
struct lean_results_1 _res = {v___y_2724_, v_tag_2726_};
return _res;
}
}
}
}
v___jp_2694_:
{
lean_object* v_mvarId_2699_; lean_object* v_fvarId_2700_; lean_object* v_numEqs_2701_; uint8_t v___x_2702_; lean_object* v___y_2703_; uint8_t v___y_2704_; 
v_mvarId_2699_ = lean_ctor_get(v___y_2692_, 0);
v_fvarId_2700_ = lean_ctor_get(v___y_2692_, 2);
v_numEqs_2701_ = lean_ctor_get(v___y_2692_, 3);
lean_inc(v_numEqs_2701_);
v___x_2702_ = lean_unbox(v___y_2689_);
lean_dec(v___y_2689_);
lean_inc(v_fvarId_2700_);
lean_inc(v_mvarId_2699_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn(v_mvarId_2699_, v_fvarId_2700_, v_givenNames_2667_, v_val_2685_, v___x_2702_, v_interestingCtors_x3f_2668_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
v___y_2703_ = _res.v0;
v___y_2704_ = _res.v1;
}
if (v___y_2704_ == 0)
{
lean_object* v___y_2705_; uint8_t v___y_2706_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_elimAuxIndices(v___y_2692_, v___y_2703_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
v___y_2705_ = _res.v0;
v___y_2706_ = _res.v1;
}
lean_dec(v___y_2692_);
if (v___y_2706_ == 0)
{
lean_object* v___y_2707_; uint8_t v___y_2708_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_unifyCasesEqs(v_numEqs_2701_, v___y_2705_, v_invertBijections_2669_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
v___y_2707_ = _res.v0;
v___y_2708_ = _res.v1;
}
lean_dec(v___y_2705_);
struct lean_results_1 _res = {v___y_2707_, v___y_2708_};
return _res;
}
else
{
lean_dec(v_numEqs_2701_);
struct lean_results_1 _res = {v___y_2705_, v___y_2706_};
return _res;
}
}
else
{
lean_dec(v_numEqs_2701_);
lean_dec(v___y_2692_);
struct lean_results_1 _res = {v___y_2703_, v___y_2704_};
return _res;
}
}
}
else
{
uint8_t v_tag_2728_; 
lean_dec(v___y_2689_);
lean_del_object(v___x_2687_);
lean_dec(v_val_2685_);
lean_dec_ref(v___x_2670_);
lean_dec(v_interestingCtors_x3f_2668_);
lean_dec_ref(v_givenNames_2667_);
v_tag_2728_ = 1;
struct lean_results_1 _res = {v___y_2692_, v_tag_2728_};
return _res;
}
}
else
{
lean_dec(v___y_2689_);
lean_del_object(v___x_2687_);
lean_dec_ref(v___x_2670_);
return l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_Cases_inductionCasesOn(v_mvarId_2664_, v_majorFVarId_2666_, v_givenNames_2667_, v_val_2685_, v_useNatCasesAuxOn_2671_, v_interestingCtors_x3f_2668_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
}
}
else
{
uint8_t v_tag_2731_; 
lean_del_object(v___x_2687_);
lean_dec(v_val_2685_);
lean_dec_ref(v___x_2670_);
lean_dec(v_interestingCtors_x3f_2668_);
lean_dec_ref(v_givenNames_2667_);
lean_dec(v_majorFVarId_2666_);
lean_dec(v_mvarId_2664_);
v_tag_2731_ = 1;
struct lean_results_1 _res = {v___y_2689_, v_tag_2731_};
return _res;
}
}
}
else
{
lean_object* v___x_2681_; lean_object* v___x_2682_; 
lean_dec_ref(v___x_2670_);
lean_dec(v_interestingCtors_x3f_2668_);
lean_dec_ref(v_givenNames_2667_);
lean_dec(v_majorFVarId_2666_);
v___x_2681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2681_, 0, v_mvarId_2664_);
v___x_2682_ = ((lean_object*)(l_Lean_Meta_Cases_cases___lam__0___closed__3));
return l_Lean_Meta_throwTacticEx___redArg(v___x_2665_, v___x_2681_, v___x_2682_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_);
}
}
else
{
uint8_t v_tag_2733_; 
lean_dec_ref(v___x_2670_);
lean_dec(v_interestingCtors_x3f_2668_);
lean_dec_ref(v_givenNames_2667_);
lean_dec(v_majorFVarId_2666_);
lean_dec(v___x_2665_);
lean_dec(v_mvarId_2664_);
v_tag_2733_ = 1;
struct lean_results_1 _res = {v___y_2679_, v_tag_2733_};
return _res;
}
}
else
{
uint8_t v_tag_2734_; 
lean_dec_ref(v___x_2670_);
lean_dec(v_interestingCtors_x3f_2668_);
lean_dec_ref(v_givenNames_2667_);
lean_dec(v_majorFVarId_2666_);
lean_dec(v___x_2665_);
lean_dec(v_mvarId_2664_);
v_tag_2734_ = 1;
struct lean_results_1 _res = {v___y_2677_, v_tag_2734_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Cases_cases___lam__0___boxed(lean_object* v_mvarId_2735_, lean_object* v___x_2736_, lean_object* v_majorFVarId_2737_, lean_object* v_givenNames_2738_, lean_object* v_interestingCtors_x3f_2739_, lean_object* v_invertBijections_2740_, lean_object* v___x_2741_, lean_object* v_useNatCasesAuxOn_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_){
_start:
{
uint8_t v_invertBijections_boxed_2748_; uint8_t v_useNatCasesAuxOn_boxed_2749_; lean_object* v_res_2750_; 
v_invertBijections_boxed_2748_ = lean_unbox(v_invertBijections_2740_);
v_useNatCasesAuxOn_boxed_2749_ = lean_unbox(v_useNatCasesAuxOn_2742_);
{
struct lean_results_1 _res = l_Lean_Meta_Cases_cases___lam__0(v_mvarId_2735_, v___x_2736_, v_majorFVarId_2737_, v_givenNames_2738_, v_interestingCtors_x3f_2739_, v_invertBijections_boxed_2748_, v___x_2741_, v_useNatCasesAuxOn_boxed_2749_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_);
v_res_2750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2750_, 0, _res.v0);
}
lean_dec(v___y_2746_);
lean_dec_ref(v___y_2745_);
lean_dec(v___y_2744_);
lean_dec_ref(v___y_2743_);
return v_res_2750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Cases_cases(lean_object* v_mvarId_2754_, lean_object* v_majorFVarId_2755_, lean_object* v_givenNames_2756_, uint8_t v_useNatCasesAuxOn_2757_, lean_object* v_interestingCtors_x3f_2758_, uint8_t v_invertBijections_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_){
_start:
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___f_2769_; lean_object* v___y_2770_; uint8_t v___y_2771_; 
v___x_2765_ = ((lean_object*)(l_Lean_Meta_Cases_cases___closed__0));
v___x_2766_ = ((lean_object*)(l_Lean_Meta_Cases_cases___closed__1));
v___x_2767_ = lean_box(v_invertBijections_2759_);
v___x_2768_ = lean_box(v_useNatCasesAuxOn_2757_);
lean_inc(v_mvarId_2754_);
v___f_2769_ = lean_alloc_closure((void*)(l_Lean_Meta_Cases_cases___lam__0___boxed), 13, 8);
lean_closure_set(v___f_2769_, 0, v_mvarId_2754_);
lean_closure_set(v___f_2769_, 1, v___x_2766_);
lean_closure_set(v___f_2769_, 2, v_majorFVarId_2755_);
lean_closure_set(v___f_2769_, 3, v_givenNames_2756_);
lean_closure_set(v___f_2769_, 4, v_interestingCtors_x3f_2758_);
lean_closure_set(v___f_2769_, 5, v___x_2767_);
lean_closure_set(v___f_2769_, 6, v___x_2765_);
lean_closure_set(v___f_2769_, 7, v___x_2768_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_2754_, v___f_2769_, v_a_2760_, v_a_2761_, v_a_2762_, v_a_2763_);
v___y_2770_ = _res.v0;
v___y_2771_ = _res.v1;
}
if (v___y_2771_ == 0)
{
struct lean_results_1 _res = {v___y_2770_, v___y_2771_};
return _res;
}
else
{
uint8_t v___x_2772_; 
v___x_2772_ = l_Lean_Exception_isInterrupt(v___y_2770_);
if (v___x_2772_ == 0)
{
uint8_t v___x_2773_; 
lean_inc(v___y_2770_);
v___x_2773_ = l_Lean_Exception_isRuntime(v___y_2770_);
if (v___x_2773_ == 0)
{
lean_object* v___y_2774_; uint8_t v___y_2775_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwNestedTacticEx___redArg(v___x_2766_, v___y_2770_, v_a_2760_, v_a_2761_, v_a_2762_, v_a_2763_);
v___y_2774_ = _res.v0;
v___y_2775_ = _res.v1;
}
lean_dec(v___y_2770_);
struct lean_results_1 _res = {v___y_2774_, v___y_2775_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2770_, v___y_2771_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2770_, v___y_2771_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Cases_cases___boxed(lean_object* v_mvarId_2776_, lean_object* v_majorFVarId_2777_, lean_object* v_givenNames_2778_, lean_object* v_useNatCasesAuxOn_2779_, lean_object* v_interestingCtors_x3f_2780_, lean_object* v_invertBijections_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_){
_start:
{
uint8_t v_useNatCasesAuxOn_boxed_2787_; uint8_t v_invertBijections_boxed_2788_; lean_object* v_res_2789_; 
v_useNatCasesAuxOn_boxed_2787_ = lean_unbox(v_useNatCasesAuxOn_2779_);
v_invertBijections_boxed_2788_ = lean_unbox(v_invertBijections_2781_);
{
struct lean_results_1 _res = l_Lean_Meta_Cases_cases(v_mvarId_2776_, v_majorFVarId_2777_, v_givenNames_2778_, v_useNatCasesAuxOn_boxed_2787_, v_interestingCtors_x3f_2780_, v_invertBijections_boxed_2788_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_);
v_res_2789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2789_, 0, _res.v0);
}
lean_dec(v_a_2785_);
lean_dec_ref(v_a_2784_);
lean_dec(v_a_2783_);
lean_dec_ref(v_a_2782_);
return v_res_2789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_cases(lean_object* v_mvarId_2790_, lean_object* v_majorFVarId_2791_, lean_object* v_givenNames_2792_, uint8_t v_useNatCasesAuxOn_2793_, lean_object* v_interestingCtors_x3f_2794_, uint8_t v_invertBijections_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_, lean_object* v_a_2799_){
_start:
{
return l_Lean_Meta_Cases_cases(v_mvarId_2790_, v_majorFVarId_2791_, v_givenNames_2792_, v_useNatCasesAuxOn_2793_, v_interestingCtors_x3f_2794_, v_invertBijections_2795_, v_a_2796_, v_a_2797_, v_a_2798_, v_a_2799_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_cases___boxed(lean_object* v_mvarId_2803_, lean_object* v_majorFVarId_2804_, lean_object* v_givenNames_2805_, lean_object* v_useNatCasesAuxOn_2806_, lean_object* v_interestingCtors_x3f_2807_, lean_object* v_invertBijections_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_){
_start:
{
uint8_t v_useNatCasesAuxOn_boxed_2814_; uint8_t v_invertBijections_boxed_2815_; lean_object* v_res_2816_; 
v_useNatCasesAuxOn_boxed_2814_ = lean_unbox(v_useNatCasesAuxOn_2806_);
v_invertBijections_boxed_2815_ = lean_unbox(v_invertBijections_2808_);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_2803_, v_majorFVarId_2804_, v_givenNames_2805_, v_useNatCasesAuxOn_boxed_2814_, v_interestingCtors_x3f_2807_, v_invertBijections_boxed_2815_, v_a_2809_, v_a_2810_, v_a_2811_, v_a_2812_);
v_res_2816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2816_, 0, _res.v0);
}
lean_dec(v_a_2812_);
lean_dec_ref(v_a_2811_);
lean_dec(v_a_2810_);
lean_dec_ref(v_a_2809_);
return v_res_2816_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(lean_object* v_x_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
lean_object* v___y_2823_; uint8_t v___y_2824_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2819_, v___y_2821_);
v___y_2823_ = _res.v0;
v___y_2824_ = _res.v1;
}
if (v___y_2824_ == 0)
{
lean_object* v___x_2825_; 
lean_inc(v___y_2821_);
lean_inc_ref(v___y_2820_);
lean_inc(v___y_2819_);
lean_inc_ref(v___y_2818_);
v___x_2825_ = lean_apply_5(v_x_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, lean_box(0));
if (lean_ptr_tag(v___x_2825_) == 0)
{
lean_object* v_a_2826_; lean_object* v___x_2828_; uint8_t v_isShared_2829_; uint8_t v_isSharedCheck_2834_; 
lean_dec(v___y_2823_);
v_a_2826_ = lean_ctor_get(v___x_2825_, 0);
v_isSharedCheck_2834_ = !lean_is_exclusive(v___x_2825_);
if (v_isSharedCheck_2834_ == 0)
{
v___x_2828_ = v___x_2825_;
v_isShared_2829_ = v_isSharedCheck_2834_;
goto v_resetjp_2827_;
}
else
{
lean_inc(v_a_2826_);
lean_dec(v___x_2825_);
v___x_2828_ = lean_box(0);
v_isShared_2829_ = v_isSharedCheck_2834_;
goto v_resetjp_2827_;
}
v_resetjp_2827_:
{
lean_object* v___x_2831_; 
if (v_isShared_2829_ == 0)
{
lean_ctor_set_tag(v___x_2828_, 1);
v___x_2831_ = v___x_2828_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v_a_2826_);
v___x_2831_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
uint8_t v_tag_2832_; 
v_tag_2832_ = 0;
struct lean_results_1 _res = {v___x_2831_, v_tag_2832_};
return _res;
}
}
}
else
{
lean_object* v_a_2835_; uint8_t v___x_2836_; 
v_a_2835_ = lean_ctor_get(v___x_2825_, 0);
lean_inc(v_a_2835_);
lean_dec_ref_known(v___x_2825_, 1);
v___x_2836_ = l_Lean_Exception_isInterrupt(v_a_2835_);
if (v___x_2836_ == 0)
{
uint8_t v___x_2837_; 
lean_inc(v_a_2835_);
v___x_2837_ = l_Lean_Exception_isRuntime(v_a_2835_);
if (v___x_2837_ == 0)
{
lean_object* v___y_2838_; uint8_t v___y_2839_; 
lean_dec(v_a_2835_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2823_, v___y_2819_, v___y_2821_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
lean_object* v___x_2840_; uint8_t v_tag_2841_; 
lean_dec(v___y_2838_);
v___x_2840_ = lean_box(0);
v_tag_2841_ = 0;
struct lean_results_1 _res = {v___x_2840_, v_tag_2841_};
return _res;
}
else
{
uint8_t v_tag_2842_; 
v_tag_2842_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2842_};
return _res;
}
}
else
{
uint8_t v_tag_2843_; 
lean_dec(v___y_2823_);
v_tag_2843_ = 1;
struct lean_results_1 _res = {v_a_2835_, v_tag_2843_};
return _res;
}
}
else
{
uint8_t v_tag_2844_; 
lean_dec(v___y_2823_);
v_tag_2844_ = 1;
struct lean_results_1 _res = {v_a_2835_, v_tag_2844_};
return _res;
}
}
}
else
{
uint8_t v_tag_2845_; 
lean_dec_ref(v_x_2817_);
v_tag_2845_ = 1;
struct lean_results_1 _res = {v___y_2823_, v_tag_2845_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg___boxed(lean_object* v_x_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_){
_start:
{
lean_object* v_res_2852_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(v_x_2846_, v___y_2847_, v___y_2848_, v___y_2849_, v___y_2850_);
v_res_2852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2852_, 0, _res.v0);
}
lean_dec(v___y_2850_);
lean_dec_ref(v___y_2849_);
lean_dec(v___y_2848_);
lean_dec_ref(v___y_2847_);
return v_res_2852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1(lean_object* v_00_u03b1_2853_, lean_object* v_x_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(v_x_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___boxed(lean_object* v_00_u03b1_2862_, lean_object* v_x_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_){
_start:
{
lean_object* v_res_2869_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1(v_00_u03b1_2862_, v_x_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
return v_res_2869_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_MVarId_casesRec_spec__0(lean_object* v_a_2870_, lean_object* v_a_2871_){
_start:
{
if (!lean_is_scalar(v_a_2870_))
{
lean_object* v_head_2873_; lean_object* v_toInductionSubgoal_2874_; lean_object* v_tail_2875_; lean_object* v___x_2877_; uint8_t v_isShared_2878_; uint8_t v_isSharedCheck_2884_; 
v_head_2873_ = lean_ctor_get(v_a_2870_, 0);
v_toInductionSubgoal_2874_ = lean_ctor_get(v_head_2873_, 0);
lean_inc_ref(v_toInductionSubgoal_2874_);
v_tail_2875_ = lean_ctor_get(v_a_2870_, 1);
v_isSharedCheck_2884_ = !lean_is_exclusive(v_a_2870_);
if (v_isSharedCheck_2884_ == 0)
{
lean_object* v_unused_2885_; 
v_unused_2885_ = lean_ctor_get(v_a_2870_, 0);
lean_dec(v_unused_2885_);
v___x_2877_ = v_a_2870_;
v_isShared_2878_ = v_isSharedCheck_2884_;
goto v_resetjp_2876_;
}
else
{
lean_inc(v_tail_2875_);
lean_dec(v_a_2870_);
v___x_2877_ = lean_box(0);
v_isShared_2878_ = v_isSharedCheck_2884_;
goto v_resetjp_2876_;
}
v_resetjp_2876_:
{
lean_object* v_mvarId_2879_; lean_object* v___x_2881_; 
v_mvarId_2879_ = lean_ctor_get(v_toInductionSubgoal_2874_, 0);
lean_inc(v_mvarId_2879_);
lean_dec_ref(v_toInductionSubgoal_2874_);
if (v_isShared_2878_ == 0)
{
lean_ctor_set(v___x_2877_, 1, v_a_2871_);
lean_ctor_set(v___x_2877_, 0, v_mvarId_2879_);
v___x_2881_ = v___x_2877_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2883_; 
v_reuseFailAlloc_2883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2883_, 0, v_mvarId_2879_);
lean_ctor_set(v_reuseFailAlloc_2883_, 1, v_a_2871_);
v___x_2881_ = v_reuseFailAlloc_2883_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
v_a_2870_ = v_tail_2875_;
v_a_2871_ = v___x_2881_;
goto _start;
}
}
}
else
{
lean_object* v___x_2872_; 
v___x_2872_ = l_List_reverse___redArg(v_a_2871_);
return v___x_2872_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0(lean_object* v_mvarId_2886_, lean_object* v___x_2887_, lean_object* v___x_2888_, uint8_t v___x_2889_, lean_object* v___x_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v___y_2896_; uint8_t v___y_2897_; 
{
struct lean_results_1 _res = l_Lean_Meta_Cases_cases(v_mvarId_2886_, v___x_2887_, v___x_2888_, v___x_2889_, v___x_2890_, v___x_2889_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
v___y_2896_ = _res.v0;
v___y_2897_ = _res.v1;
}
if (v___y_2897_ == 0)
{
lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v_tag_2901_; 
v___x_2898_ = lean_array_to_list(v___y_2896_);
v___x_2899_ = lean_box(0);
v___x_2900_ = l_List_mapTR_loop___at___00Lean_MVarId_casesRec_spec__0(v___x_2898_, v___x_2899_);
v_tag_2901_ = 0;
struct lean_results_1 _res = {v___x_2900_, v_tag_2901_};
return _res;
}
else
{
uint8_t v_tag_2902_; 
v_tag_2902_ = 1;
struct lean_results_1 _res = {v___y_2896_, v_tag_2902_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0___boxed(lean_object* v_mvarId_2903_, lean_object* v___x_2904_, lean_object* v___x_2905_, lean_object* v___x_2906_, lean_object* v___x_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
uint8_t v___x_4877__boxed_2913_; lean_object* v_res_2914_; 
v___x_4877__boxed_2913_ = lean_unbox(v___x_2906_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0(v_mvarId_2903_, v___x_2904_, v___x_2905_, v___x_4877__boxed_2913_, v___x_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v_res_2914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2914_, 0, _res.v0);
}
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
return v_res_2914_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5(lean_object* v_p_2920_, lean_object* v_mvarId_2921_, lean_object* v_as_2922_, size_t v_sz_2923_, size_t v_i_2924_, lean_object* v_b_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_){
_start:
{
uint8_t v___x_2931_; 
v___x_2931_ = lean_usize_dec_lt(v_i_2924_, v_sz_2923_);
if (v___x_2931_ == 0)
{
uint8_t v_tag_2932_; 
lean_dec(v_mvarId_2921_);
lean_dec_ref(v_p_2920_);
v_tag_2932_ = 0;
struct lean_results_1 _res = {v_b_2925_, v_tag_2932_};
return _res;
}
else
{
lean_object* v_snd_2933_; lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_2982_; 
v_snd_2933_ = lean_ctor_get(v_b_2925_, 1);
v_isSharedCheck_2982_ = !lean_is_exclusive(v_b_2925_);
if (v_isSharedCheck_2982_ == 0)
{
lean_object* v_unused_2983_; 
v_unused_2983_ = lean_ctor_get(v_b_2925_, 0);
lean_dec(v_unused_2983_);
v___x_2935_ = v_b_2925_;
v_isShared_2936_ = v_isSharedCheck_2982_;
goto v_resetjp_2934_;
}
else
{
lean_inc(v_snd_2933_);
lean_dec(v_b_2925_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_2982_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
lean_object* v___x_2937_; lean_object* v_a_2939_; lean_object* v_a_2947_; 
v___x_2937_ = lean_box(0);
v_a_2947_ = lean_array_uget(v_as_2922_, v_i_2924_);
if (!lean_is_scalar(v_a_2947_))
{
lean_object* v_val_2948_; lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_2981_; 
v_val_2948_ = lean_ctor_get(v_a_2947_, 0);
v_isSharedCheck_2981_ = !lean_is_exclusive(v_a_2947_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2950_ = v_a_2947_;
v_isShared_2951_ = v_isSharedCheck_2981_;
goto v_resetjp_2949_;
}
else
{
lean_inc(v_val_2948_);
lean_dec(v_a_2947_);
v___x_2950_ = lean_box(0);
v_isShared_2951_ = v_isSharedCheck_2981_;
goto v_resetjp_2949_;
}
v_resetjp_2949_:
{
lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2952_ = lean_box(0);
v___x_2953_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__0));
lean_inc_ref(v_p_2920_);
lean_inc(v___y_2929_);
lean_inc_ref(v___y_2928_);
lean_inc(v___y_2927_);
lean_inc_ref(v___y_2926_);
lean_inc(v_val_2948_);
v___x_2954_ = lean_apply_6(v_p_2920_, v_val_2948_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_, lean_box(0));
if (lean_ptr_tag(v___x_2954_) == 0)
{
lean_object* v_a_2955_; lean_object* v___x_2957_; uint8_t v_isShared_2958_; uint8_t v_isSharedCheck_2978_; 
v_a_2955_ = lean_ctor_get(v___x_2954_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2954_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2957_ = v___x_2954_;
v_isShared_2958_ = v_isSharedCheck_2978_;
goto v_resetjp_2956_;
}
else
{
lean_inc(v_a_2955_);
lean_dec(v___x_2954_);
v___x_2957_ = lean_box(0);
v_isShared_2958_ = v_isSharedCheck_2978_;
goto v_resetjp_2956_;
}
v_resetjp_2956_:
{
uint8_t v___x_2959_; 
v___x_2959_ = lean_unbox(v_a_2955_);
lean_dec(v_a_2955_);
if (v___x_2959_ == 0)
{
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_val_2948_);
lean_dec(v_snd_2933_);
v_a_2939_ = v___x_2953_;
goto v___jp_2938_;
}
else
{
lean_object* v___x_2960_; lean_object* v___x_2961_; uint8_t v___x_2962_; lean_object* v___x_2963_; lean_object* v___f_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2960_ = l_Lean_LocalDecl_fvarId(v_val_2948_);
lean_dec(v_val_2948_);
v___x_2961_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1));
v___x_2962_ = 0;
v___x_2963_ = lean_box(v___x_2962_);
lean_inc(v_mvarId_2921_);
v___f_2964_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0___boxed), 10, 5);
lean_closure_set(v___f_2964_, 0, v_mvarId_2921_);
lean_closure_set(v___f_2964_, 1, v___x_2960_);
lean_closure_set(v___f_2964_, 2, v___x_2961_);
lean_closure_set(v___f_2964_, 3, v___x_2963_);
lean_closure_set(v___f_2964_, 4, v___x_2937_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(v___f_2964_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
if (!lean_is_scalar(v___y_2965_))
{
lean_object* v___x_2968_; 
lean_del_object(v___x_2935_);
lean_dec(v_mvarId_2921_);
lean_dec_ref(v_p_2920_);
if (v_isShared_2951_ == 0)
{
lean_ctor_set(v___x_2950_, 0, v___y_2965_);
v___x_2968_ = v___x_2950_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v___y_2965_);
v___x_2968_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2969_; lean_object* v___x_2971_; 
v___x_2969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
lean_ctor_set(v___x_2969_, 1, v___x_2952_);
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 0, v___x_2969_);
v___x_2971_ = v___x_2957_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v___x_2969_);
v___x_2971_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; uint8_t v_tag_2974_; 
v___x_2972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2972_, 0, v___x_2971_);
v___x_2973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2973_, 0, v___x_2972_);
lean_ctor_set(v___x_2973_, 1, v_snd_2933_);
v_tag_2974_ = 0;
struct lean_results_1 _res = {v___x_2973_, v_tag_2974_};
return _res;
}
}
}
else
{
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_snd_2933_);
v_a_2939_ = v___x_2953_;
goto v___jp_2938_;
}
}
else
{
uint8_t v_tag_2977_; 
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_mvarId_2921_);
lean_dec_ref(v_p_2920_);
v_tag_2977_ = 1;
struct lean_results_1 _res = {v___y_2965_, v_tag_2977_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2979_; uint8_t v_tag_2980_; 
lean_del_object(v___x_2950_);
lean_dec(v_val_2948_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_mvarId_2921_);
lean_dec_ref(v_p_2920_);
v_a_2979_ = lean_ctor_get(v___x_2954_, 0);
lean_inc(v_a_2979_);
lean_dec_ref_known(v___x_2954_, 1);
v_tag_2980_ = 1;
struct lean_results_1 _res = {v_a_2979_, v_tag_2980_};
return _res;
}
}
}
else
{
v_a_2939_ = v_snd_2933_;
goto v___jp_2938_;
}
v___jp_2938_:
{
lean_object* v___x_2941_; 
if (v_isShared_2936_ == 0)
{
lean_ctor_set(v___x_2935_, 1, v_a_2939_);
lean_ctor_set(v___x_2935_, 0, v___x_2937_);
v___x_2941_ = v___x_2935_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v___x_2937_);
lean_ctor_set(v_reuseFailAlloc_2946_, 1, v_a_2939_);
v___x_2941_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
size_t v___x_2942_; size_t v___x_2943_; 
v___x_2942_ = ((size_t)1ULL);
v___x_2943_ = lean_usize_add(v_i_2924_, v___x_2942_);
v_i_2924_ = v___x_2943_;
v_b_2925_ = v___x_2941_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___boxed(lean_object* v_p_2984_, lean_object* v_mvarId_2985_, lean_object* v_as_2986_, lean_object* v_sz_2987_, lean_object* v_i_2988_, lean_object* v_b_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
size_t v_sz_boxed_2995_; size_t v_i_boxed_2996_; lean_object* v_res_2997_; 
v_sz_boxed_2995_ = lean_unbox_usize(v_sz_2987_);
lean_dec(v_sz_2987_);
v_i_boxed_2996_ = lean_unbox_usize(v_i_2988_);
lean_dec(v_i_2988_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5(v_p_2984_, v_mvarId_2985_, v_as_2986_, v_sz_boxed_2995_, v_i_boxed_2996_, v_b_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
v_res_2997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2997_, 0, _res.v0);
}
lean_dec(v___y_2993_);
lean_dec_ref(v___y_2992_);
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
lean_dec_ref(v_as_2986_);
return v_res_2997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4(lean_object* v_p_2998_, lean_object* v_mvarId_2999_, lean_object* v_as_3000_, size_t v_sz_3001_, size_t v_i_3002_, lean_object* v_b_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_){
_start:
{
uint8_t v___x_3009_; 
v___x_3009_ = lean_usize_dec_lt(v_i_3002_, v_sz_3001_);
if (v___x_3009_ == 0)
{
uint8_t v_tag_3010_; 
lean_dec(v_mvarId_2999_);
lean_dec_ref(v_p_2998_);
v_tag_3010_ = 0;
struct lean_results_1 _res = {v_b_3003_, v_tag_3010_};
return _res;
}
else
{
lean_object* v_snd_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3060_; 
v_snd_3011_ = lean_ctor_get(v_b_3003_, 1);
v_isSharedCheck_3060_ = !lean_is_exclusive(v_b_3003_);
if (v_isSharedCheck_3060_ == 0)
{
lean_object* v_unused_3061_; 
v_unused_3061_ = lean_ctor_get(v_b_3003_, 0);
lean_dec(v_unused_3061_);
v___x_3013_ = v_b_3003_;
v_isShared_3014_ = v_isSharedCheck_3060_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_snd_3011_);
lean_dec(v_b_3003_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3060_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3015_; lean_object* v_a_3017_; lean_object* v_a_3025_; 
v___x_3015_ = lean_box(0);
v_a_3025_ = lean_array_uget(v_as_3000_, v_i_3002_);
if (!lean_is_scalar(v_a_3025_))
{
lean_object* v_val_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3059_; 
v_val_3026_ = lean_ctor_get(v_a_3025_, 0);
v_isSharedCheck_3059_ = !lean_is_exclusive(v_a_3025_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3028_ = v_a_3025_;
v_isShared_3029_ = v_isSharedCheck_3059_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_val_3026_);
lean_dec(v_a_3025_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3059_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___x_3030_ = lean_box(0);
v___x_3031_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__0));
lean_inc_ref(v_p_2998_);
lean_inc(v___y_3007_);
lean_inc_ref(v___y_3006_);
lean_inc(v___y_3005_);
lean_inc_ref(v___y_3004_);
lean_inc(v_val_3026_);
v___x_3032_ = lean_apply_6(v_p_2998_, v_val_3026_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, lean_box(0));
if (lean_ptr_tag(v___x_3032_) == 0)
{
lean_object* v_a_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3056_; 
v_a_3033_ = lean_ctor_get(v___x_3032_, 0);
v_isSharedCheck_3056_ = !lean_is_exclusive(v___x_3032_);
if (v_isSharedCheck_3056_ == 0)
{
v___x_3035_ = v___x_3032_;
v_isShared_3036_ = v_isSharedCheck_3056_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_a_3033_);
lean_dec(v___x_3032_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3056_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
uint8_t v___x_3037_; 
v___x_3037_ = lean_unbox(v_a_3033_);
lean_dec(v_a_3033_);
if (v___x_3037_ == 0)
{
lean_del_object(v___x_3035_);
lean_del_object(v___x_3028_);
lean_dec(v_val_3026_);
lean_dec(v_snd_3011_);
v_a_3017_ = v___x_3031_;
goto v___jp_3016_;
}
else
{
lean_object* v___x_3038_; lean_object* v___x_3039_; uint8_t v___x_3040_; lean_object* v___x_3041_; lean_object* v___f_3042_; lean_object* v___y_3043_; uint8_t v___y_3044_; 
v___x_3038_ = l_Lean_LocalDecl_fvarId(v_val_3026_);
lean_dec(v_val_3026_);
v___x_3039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1));
v___x_3040_ = 0;
v___x_3041_ = lean_box(v___x_3040_);
lean_inc(v_mvarId_2999_);
v___f_3042_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0___boxed), 10, 5);
lean_closure_set(v___f_3042_, 0, v_mvarId_2999_);
lean_closure_set(v___f_3042_, 1, v___x_3038_);
lean_closure_set(v___f_3042_, 2, v___x_3039_);
lean_closure_set(v___f_3042_, 3, v___x_3041_);
lean_closure_set(v___f_3042_, 4, v___x_3015_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(v___f_3042_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_);
v___y_3043_ = _res.v0;
v___y_3044_ = _res.v1;
}
if (v___y_3044_ == 0)
{
if (!lean_is_scalar(v___y_3043_))
{
lean_object* v___x_3046_; 
lean_del_object(v___x_3013_);
lean_dec(v_mvarId_2999_);
lean_dec_ref(v_p_2998_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 0, v___y_3043_);
v___x_3046_ = v___x_3028_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3054_; 
v_reuseFailAlloc_3054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3054_, 0, v___y_3043_);
v___x_3046_ = v_reuseFailAlloc_3054_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
lean_object* v___x_3047_; lean_object* v___x_3049_; 
v___x_3047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3046_);
lean_ctor_set(v___x_3047_, 1, v___x_3030_);
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 0, v___x_3047_);
v___x_3049_ = v___x_3035_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3053_; 
v_reuseFailAlloc_3053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3053_, 0, v___x_3047_);
v___x_3049_ = v_reuseFailAlloc_3053_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
lean_object* v___x_3050_; lean_object* v___x_3051_; uint8_t v_tag_3052_; 
v___x_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3050_, 0, v___x_3049_);
v___x_3051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3051_, 0, v___x_3050_);
lean_ctor_set(v___x_3051_, 1, v_snd_3011_);
v_tag_3052_ = 0;
struct lean_results_1 _res = {v___x_3051_, v_tag_3052_};
return _res;
}
}
}
else
{
lean_del_object(v___x_3035_);
lean_del_object(v___x_3028_);
lean_dec(v_snd_3011_);
v_a_3017_ = v___x_3031_;
goto v___jp_3016_;
}
}
else
{
uint8_t v_tag_3055_; 
lean_del_object(v___x_3035_);
lean_del_object(v___x_3028_);
lean_del_object(v___x_3013_);
lean_dec(v_snd_3011_);
lean_dec(v_mvarId_2999_);
lean_dec_ref(v_p_2998_);
v_tag_3055_ = 1;
struct lean_results_1 _res = {v___y_3043_, v_tag_3055_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3057_; uint8_t v_tag_3058_; 
lean_del_object(v___x_3028_);
lean_dec(v_val_3026_);
lean_del_object(v___x_3013_);
lean_dec(v_snd_3011_);
lean_dec(v_mvarId_2999_);
lean_dec_ref(v_p_2998_);
v_a_3057_ = lean_ctor_get(v___x_3032_, 0);
lean_inc(v_a_3057_);
lean_dec_ref_known(v___x_3032_, 1);
v_tag_3058_ = 1;
struct lean_results_1 _res = {v_a_3057_, v_tag_3058_};
return _res;
}
}
}
else
{
v_a_3017_ = v_snd_3011_;
goto v___jp_3016_;
}
v___jp_3016_:
{
lean_object* v___x_3019_; 
if (v_isShared_3014_ == 0)
{
lean_ctor_set(v___x_3013_, 1, v_a_3017_);
lean_ctor_set(v___x_3013_, 0, v___x_3015_);
v___x_3019_ = v___x_3013_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v___x_3015_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_a_3017_);
v___x_3019_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
size_t v___x_3020_; size_t v___x_3021_; 
v___x_3020_ = ((size_t)1ULL);
v___x_3021_ = lean_usize_add(v_i_3002_, v___x_3020_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5(v_p_2998_, v_mvarId_2999_, v_as_3000_, v_sz_3001_, v___x_3021_, v___x_3019_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4___boxed(lean_object* v_p_3062_, lean_object* v_mvarId_3063_, lean_object* v_as_3064_, lean_object* v_sz_3065_, lean_object* v_i_3066_, lean_object* v_b_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_){
_start:
{
size_t v_sz_boxed_3073_; size_t v_i_boxed_3074_; lean_object* v_res_3075_; 
v_sz_boxed_3073_ = lean_unbox_usize(v_sz_3065_);
lean_dec(v_sz_3065_);
v_i_boxed_3074_ = lean_unbox_usize(v_i_3066_);
lean_dec(v_i_3066_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4(v_p_3062_, v_mvarId_3063_, v_as_3064_, v_sz_boxed_3073_, v_i_boxed_3074_, v_b_3067_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_);
v_res_3075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3075_, 0, _res.v0);
}
lean_dec(v___y_3071_);
lean_dec_ref(v___y_3070_);
lean_dec(v___y_3069_);
lean_dec_ref(v___y_3068_);
lean_dec_ref(v_as_3064_);
return v_res_3075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2(lean_object* v_init_3076_, lean_object* v_p_3077_, lean_object* v_mvarId_3078_, lean_object* v_n_3079_, lean_object* v_b_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_){
_start:
{
if (lean_ptr_tag(v_n_3079_) == 0)
{
lean_object* v_cs_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; size_t v_sz_3089_; size_t v___x_3090_; lean_object* v___y_3091_; uint8_t v___y_3092_; 
v_cs_3086_ = lean_ctor_get(v_n_3079_, 0);
v___x_3087_ = lean_box(0);
v___x_3088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3088_, 0, v___x_3087_);
lean_ctor_set(v___x_3088_, 1, v_b_3080_);
v_sz_3089_ = lean_array_size(v_cs_3086_);
v___x_3090_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__3(v_init_3076_, v_p_3077_, v_mvarId_3078_, v_cs_3086_, v_sz_3089_, v___x_3090_, v___x_3088_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_);
v___y_3091_ = _res.v0;
v___y_3092_ = _res.v1;
}
if (v___y_3092_ == 0)
{
lean_object* v_fst_3093_; 
v_fst_3093_ = lean_ctor_get(v___y_3091_, 0);
if (!lean_is_scalar(v_fst_3093_))
{
lean_object* v_val_3097_; uint8_t v_tag_3098_; 
lean_inc_ref(v_fst_3093_);
lean_dec(v___y_3091_);
v_val_3097_ = lean_ctor_get(v_fst_3093_, 0);
lean_inc(v_val_3097_);
lean_dec_ref_known(v_fst_3093_, 1);
v_tag_3098_ = 0;
struct lean_results_1 _res = {v_val_3097_, v_tag_3098_};
return _res;
}
else
{
lean_object* v_snd_3094_; lean_object* v___x_3095_; uint8_t v_tag_3096_; 
v_snd_3094_ = lean_ctor_get(v___y_3091_, 1);
lean_inc(v_snd_3094_);
lean_dec(v___y_3091_);
v___x_3095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3095_, 0, v_snd_3094_);
v_tag_3096_ = 0;
struct lean_results_1 _res = {v___x_3095_, v_tag_3096_};
return _res;
}
}
else
{
uint8_t v_tag_3099_; 
v_tag_3099_ = 1;
struct lean_results_1 _res = {v___y_3091_, v_tag_3099_};
return _res;
}
}
else
{
lean_object* v_vs_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; size_t v_sz_3103_; size_t v___x_3104_; lean_object* v___y_3105_; uint8_t v___y_3106_; 
v_vs_3100_ = lean_ctor_get(v_n_3079_, 0);
v___x_3101_ = lean_box(0);
v___x_3102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3102_, 0, v___x_3101_);
lean_ctor_set(v___x_3102_, 1, v_b_3080_);
v_sz_3103_ = lean_array_size(v_vs_3100_);
v___x_3104_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4(v_p_3077_, v_mvarId_3078_, v_vs_3100_, v_sz_3103_, v___x_3104_, v___x_3102_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_);
v___y_3105_ = _res.v0;
v___y_3106_ = _res.v1;
}
if (v___y_3106_ == 0)
{
lean_object* v_fst_3107_; 
v_fst_3107_ = lean_ctor_get(v___y_3105_, 0);
if (!lean_is_scalar(v_fst_3107_))
{
lean_object* v_val_3111_; uint8_t v_tag_3112_; 
lean_inc_ref(v_fst_3107_);
lean_dec(v___y_3105_);
v_val_3111_ = lean_ctor_get(v_fst_3107_, 0);
lean_inc(v_val_3111_);
lean_dec_ref_known(v_fst_3107_, 1);
v_tag_3112_ = 0;
struct lean_results_1 _res = {v_val_3111_, v_tag_3112_};
return _res;
}
else
{
lean_object* v_snd_3108_; lean_object* v___x_3109_; uint8_t v_tag_3110_; 
v_snd_3108_ = lean_ctor_get(v___y_3105_, 1);
lean_inc(v_snd_3108_);
lean_dec(v___y_3105_);
v___x_3109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3109_, 0, v_snd_3108_);
v_tag_3110_ = 0;
struct lean_results_1 _res = {v___x_3109_, v_tag_3110_};
return _res;
}
}
else
{
uint8_t v_tag_3113_; 
v_tag_3113_ = 1;
struct lean_results_1 _res = {v___y_3105_, v_tag_3113_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__3(lean_object* v_init_3114_, lean_object* v_p_3115_, lean_object* v_mvarId_3116_, lean_object* v_as_3117_, size_t v_sz_3118_, size_t v_i_3119_, lean_object* v_b_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
uint8_t v___x_3126_; 
v___x_3126_ = lean_usize_dec_lt(v_i_3119_, v_sz_3118_);
if (v___x_3126_ == 0)
{
uint8_t v_tag_3127_; 
lean_dec(v_mvarId_3116_);
lean_dec_ref(v_p_3115_);
v_tag_3127_ = 0;
struct lean_results_1 _res = {v_b_3120_, v_tag_3127_};
return _res;
}
else
{
lean_object* v_snd_3128_; lean_object* v___x_3130_; uint8_t v_isShared_3131_; uint8_t v_isSharedCheck_3150_; 
v_snd_3128_ = lean_ctor_get(v_b_3120_, 1);
v_isSharedCheck_3150_ = !lean_is_exclusive(v_b_3120_);
if (v_isSharedCheck_3150_ == 0)
{
lean_object* v_unused_3151_; 
v_unused_3151_ = lean_ctor_get(v_b_3120_, 0);
lean_dec(v_unused_3151_);
v___x_3130_ = v_b_3120_;
v_isShared_3131_ = v_isSharedCheck_3150_;
goto v_resetjp_3129_;
}
else
{
lean_inc(v_snd_3128_);
lean_dec(v_b_3120_);
v___x_3130_ = lean_box(0);
v_isShared_3131_ = v_isSharedCheck_3150_;
goto v_resetjp_3129_;
}
v_resetjp_3129_:
{
lean_object* v___x_3132_; lean_object* v_a_3133_; lean_object* v___y_3134_; uint8_t v___y_3135_; 
v___x_3132_ = lean_box(0);
v_a_3133_ = lean_array_uget_borrowed(v_as_3117_, v_i_3119_);
lean_inc(v_snd_3128_);
lean_inc(v_mvarId_3116_);
lean_inc_ref(v_p_3115_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2(v_init_3114_, v_p_3115_, v_mvarId_3116_, v_a_3133_, v_snd_3128_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3134_ = _res.v0;
v___y_3135_ = _res.v1;
}
if (v___y_3135_ == 0)
{
if (lean_obj_tag(v___y_3134_) == 0)
{
lean_object* v___x_3136_; lean_object* v___x_3138_; 
lean_dec(v_mvarId_3116_);
lean_dec_ref(v_p_3115_);
v___x_3136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3136_, 0, v___y_3134_);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 0, v___x_3136_);
v___x_3138_ = v___x_3130_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v___x_3136_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v_snd_3128_);
v___x_3138_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
uint8_t v_tag_3139_; 
v_tag_3139_ = 0;
struct lean_results_1 _res = {v___x_3138_, v_tag_3139_};
return _res;
}
}
else
{
lean_object* v_a_3141_; lean_object* v___x_3143_; 
lean_dec(v_snd_3128_);
v_a_3141_ = lean_ctor_get(v___y_3134_, 0);
lean_inc(v_a_3141_);
lean_dec_ref_known(v___y_3134_, 1);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 1, v_a_3141_);
lean_ctor_set(v___x_3130_, 0, v___x_3132_);
v___x_3143_ = v___x_3130_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v___x_3132_);
lean_ctor_set(v_reuseFailAlloc_3148_, 1, v_a_3141_);
v___x_3143_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
size_t v___x_3144_; size_t v___x_3145_; 
v___x_3144_ = ((size_t)1ULL);
v___x_3145_ = lean_usize_add(v_i_3119_, v___x_3144_);
v_i_3119_ = v___x_3145_;
v_b_3120_ = v___x_3143_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3149_; 
lean_del_object(v___x_3130_);
lean_dec(v_snd_3128_);
lean_dec(v_mvarId_3116_);
lean_dec_ref(v_p_3115_);
v_tag_3149_ = 1;
struct lean_results_1 _res = {v___y_3134_, v_tag_3149_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__3___boxed(lean_object* v_init_3152_, lean_object* v_p_3153_, lean_object* v_mvarId_3154_, lean_object* v_as_3155_, lean_object* v_sz_3156_, lean_object* v_i_3157_, lean_object* v_b_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_){
_start:
{
size_t v_sz_boxed_3164_; size_t v_i_boxed_3165_; lean_object* v_res_3166_; 
v_sz_boxed_3164_ = lean_unbox_usize(v_sz_3156_);
lean_dec(v_sz_3156_);
v_i_boxed_3165_ = lean_unbox_usize(v_i_3157_);
lean_dec(v_i_3157_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__3(v_init_3152_, v_p_3153_, v_mvarId_3154_, v_as_3155_, v_sz_boxed_3164_, v_i_boxed_3165_, v_b_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_);
v_res_3166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3166_, 0, _res.v0);
}
lean_dec(v___y_3162_);
lean_dec_ref(v___y_3161_);
lean_dec(v___y_3160_);
lean_dec_ref(v___y_3159_);
lean_dec_ref(v_as_3155_);
lean_dec_ref(v_init_3152_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2___boxed(lean_object* v_init_3167_, lean_object* v_p_3168_, lean_object* v_mvarId_3169_, lean_object* v_n_3170_, lean_object* v_b_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_){
_start:
{
lean_object* v_res_3177_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2(v_init_3167_, v_p_3168_, v_mvarId_3169_, v_n_3170_, v_b_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v_res_3177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3177_, 0, _res.v0);
}
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec_ref(v_n_3170_);
lean_dec_ref(v_init_3167_);
return v_res_3177_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6(lean_object* v_p_3181_, lean_object* v_mvarId_3182_, lean_object* v_as_3183_, size_t v_sz_3184_, size_t v_i_3185_, lean_object* v_b_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_){
_start:
{
uint8_t v___x_3192_; 
v___x_3192_ = lean_usize_dec_lt(v_i_3185_, v_sz_3184_);
if (v___x_3192_ == 0)
{
uint8_t v_tag_3193_; 
lean_dec(v_mvarId_3182_);
lean_dec_ref(v_p_3181_);
v_tag_3193_ = 0;
struct lean_results_1 _res = {v_b_3186_, v_tag_3193_};
return _res;
}
else
{
lean_object* v_snd_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3242_; 
v_snd_3194_ = lean_ctor_get(v_b_3186_, 1);
v_isSharedCheck_3242_ = !lean_is_exclusive(v_b_3186_);
if (v_isSharedCheck_3242_ == 0)
{
lean_object* v_unused_3243_; 
v_unused_3243_ = lean_ctor_get(v_b_3186_, 0);
lean_dec(v_unused_3243_);
v___x_3196_ = v_b_3186_;
v_isShared_3197_ = v_isSharedCheck_3242_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_snd_3194_);
lean_dec(v_b_3186_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3242_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v___x_3198_; lean_object* v_a_3200_; lean_object* v_a_3208_; 
v___x_3198_ = lean_box(0);
v_a_3208_ = lean_array_uget(v_as_3183_, v_i_3185_);
if (!lean_is_scalar(v_a_3208_))
{
lean_object* v_val_3209_; lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3241_; 
v_val_3209_ = lean_ctor_get(v_a_3208_, 0);
v_isSharedCheck_3241_ = !lean_is_exclusive(v_a_3208_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3211_ = v_a_3208_;
v_isShared_3212_ = v_isSharedCheck_3241_;
goto v_resetjp_3210_;
}
else
{
lean_inc(v_val_3209_);
lean_dec(v_a_3208_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3241_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3213_ = lean_box(0);
v___x_3214_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___closed__0));
lean_inc_ref(v_p_3181_);
lean_inc(v___y_3190_);
lean_inc_ref(v___y_3189_);
lean_inc(v___y_3188_);
lean_inc_ref(v___y_3187_);
lean_inc(v_val_3209_);
v___x_3215_ = lean_apply_6(v_p_3181_, v_val_3209_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, lean_box(0));
if (lean_ptr_tag(v___x_3215_) == 0)
{
lean_object* v_a_3216_; lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3238_; 
v_a_3216_ = lean_ctor_get(v___x_3215_, 0);
v_isSharedCheck_3238_ = !lean_is_exclusive(v___x_3215_);
if (v_isSharedCheck_3238_ == 0)
{
v___x_3218_ = v___x_3215_;
v_isShared_3219_ = v_isSharedCheck_3238_;
goto v_resetjp_3217_;
}
else
{
lean_inc(v_a_3216_);
lean_dec(v___x_3215_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3238_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
uint8_t v___x_3220_; 
v___x_3220_ = lean_unbox(v_a_3216_);
lean_dec(v_a_3216_);
if (v___x_3220_ == 0)
{
lean_del_object(v___x_3218_);
lean_del_object(v___x_3211_);
lean_dec(v_val_3209_);
lean_dec(v_snd_3194_);
v_a_3200_ = v___x_3214_;
goto v___jp_3199_;
}
else
{
lean_object* v___x_3221_; lean_object* v___x_3222_; uint8_t v___x_3223_; lean_object* v___x_3224_; lean_object* v___f_3225_; lean_object* v___y_3226_; uint8_t v___y_3227_; 
v___x_3221_ = l_Lean_LocalDecl_fvarId(v_val_3209_);
lean_dec(v_val_3209_);
v___x_3222_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1));
v___x_3223_ = 0;
v___x_3224_ = lean_box(v___x_3223_);
lean_inc(v_mvarId_3182_);
v___f_3225_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0___boxed), 10, 5);
lean_closure_set(v___f_3225_, 0, v_mvarId_3182_);
lean_closure_set(v___f_3225_, 1, v___x_3221_);
lean_closure_set(v___f_3225_, 2, v___x_3222_);
lean_closure_set(v___f_3225_, 3, v___x_3224_);
lean_closure_set(v___f_3225_, 4, v___x_3198_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(v___f_3225_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_);
v___y_3226_ = _res.v0;
v___y_3227_ = _res.v1;
}
if (v___y_3227_ == 0)
{
if (!lean_is_scalar(v___y_3226_))
{
lean_object* v___x_3229_; 
lean_del_object(v___x_3196_);
lean_dec(v_mvarId_3182_);
lean_dec_ref(v_p_3181_);
if (v_isShared_3212_ == 0)
{
lean_ctor_set(v___x_3211_, 0, v___y_3226_);
v___x_3229_ = v___x_3211_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v___y_3226_);
v___x_3229_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
lean_object* v___x_3230_; lean_object* v___x_3232_; 
v___x_3230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3230_, 0, v___x_3229_);
lean_ctor_set(v___x_3230_, 1, v___x_3213_);
if (v_isShared_3219_ == 0)
{
lean_ctor_set_tag(v___x_3218_, 1);
lean_ctor_set(v___x_3218_, 0, v___x_3230_);
v___x_3232_ = v___x_3218_;
goto v_reusejp_3231_;
}
else
{
lean_object* v_reuseFailAlloc_3235_; 
v_reuseFailAlloc_3235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3235_, 0, v___x_3230_);
v___x_3232_ = v_reuseFailAlloc_3235_;
goto v_reusejp_3231_;
}
v_reusejp_3231_:
{
lean_object* v___x_3233_; uint8_t v_tag_3234_; 
v___x_3233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3233_, 0, v___x_3232_);
lean_ctor_set(v___x_3233_, 1, v_snd_3194_);
v_tag_3234_ = 0;
struct lean_results_1 _res = {v___x_3233_, v_tag_3234_};
return _res;
}
}
}
else
{
lean_del_object(v___x_3218_);
lean_del_object(v___x_3211_);
lean_dec(v_snd_3194_);
v_a_3200_ = v___x_3214_;
goto v___jp_3199_;
}
}
else
{
uint8_t v_tag_3237_; 
lean_del_object(v___x_3218_);
lean_del_object(v___x_3211_);
lean_del_object(v___x_3196_);
lean_dec(v_snd_3194_);
lean_dec(v_mvarId_3182_);
lean_dec_ref(v_p_3181_);
v_tag_3237_ = 1;
struct lean_results_1 _res = {v___y_3226_, v_tag_3237_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3239_; uint8_t v_tag_3240_; 
lean_del_object(v___x_3211_);
lean_dec(v_val_3209_);
lean_del_object(v___x_3196_);
lean_dec(v_snd_3194_);
lean_dec(v_mvarId_3182_);
lean_dec_ref(v_p_3181_);
v_a_3239_ = lean_ctor_get(v___x_3215_, 0);
lean_inc(v_a_3239_);
lean_dec_ref_known(v___x_3215_, 1);
v_tag_3240_ = 1;
struct lean_results_1 _res = {v_a_3239_, v_tag_3240_};
return _res;
}
}
}
else
{
v_a_3200_ = v_snd_3194_;
goto v___jp_3199_;
}
v___jp_3199_:
{
lean_object* v___x_3202_; 
if (v_isShared_3197_ == 0)
{
lean_ctor_set(v___x_3196_, 1, v_a_3200_);
lean_ctor_set(v___x_3196_, 0, v___x_3198_);
v___x_3202_ = v___x_3196_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v___x_3198_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v_a_3200_);
v___x_3202_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
size_t v___x_3203_; size_t v___x_3204_; 
v___x_3203_ = ((size_t)1ULL);
v___x_3204_ = lean_usize_add(v_i_3185_, v___x_3203_);
v_i_3185_ = v___x_3204_;
v_b_3186_ = v___x_3202_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___boxed(lean_object* v_p_3244_, lean_object* v_mvarId_3245_, lean_object* v_as_3246_, lean_object* v_sz_3247_, lean_object* v_i_3248_, lean_object* v_b_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_){
_start:
{
size_t v_sz_boxed_3255_; size_t v_i_boxed_3256_; lean_object* v_res_3257_; 
v_sz_boxed_3255_ = lean_unbox_usize(v_sz_3247_);
lean_dec(v_sz_3247_);
v_i_boxed_3256_ = lean_unbox_usize(v_i_3248_);
lean_dec(v_i_3248_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6(v_p_3244_, v_mvarId_3245_, v_as_3246_, v_sz_boxed_3255_, v_i_boxed_3256_, v_b_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_);
v_res_3257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3257_, 0, _res.v0);
}
lean_dec(v___y_3253_);
lean_dec_ref(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v_as_3246_);
return v_res_3257_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3(lean_object* v_p_3258_, lean_object* v_mvarId_3259_, lean_object* v_as_3260_, size_t v_sz_3261_, size_t v_i_3262_, lean_object* v_b_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_){
_start:
{
uint8_t v___x_3269_; 
v___x_3269_ = lean_usize_dec_lt(v_i_3262_, v_sz_3261_);
if (v___x_3269_ == 0)
{
uint8_t v_tag_3270_; 
lean_dec(v_mvarId_3259_);
lean_dec_ref(v_p_3258_);
v_tag_3270_ = 0;
struct lean_results_1 _res = {v_b_3263_, v_tag_3270_};
return _res;
}
else
{
lean_object* v_snd_3271_; lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3319_; 
v_snd_3271_ = lean_ctor_get(v_b_3263_, 1);
v_isSharedCheck_3319_ = !lean_is_exclusive(v_b_3263_);
if (v_isSharedCheck_3319_ == 0)
{
lean_object* v_unused_3320_; 
v_unused_3320_ = lean_ctor_get(v_b_3263_, 0);
lean_dec(v_unused_3320_);
v___x_3273_ = v_b_3263_;
v_isShared_3274_ = v_isSharedCheck_3319_;
goto v_resetjp_3272_;
}
else
{
lean_inc(v_snd_3271_);
lean_dec(v_b_3263_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3319_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3275_; lean_object* v_a_3277_; lean_object* v_a_3285_; 
v___x_3275_ = lean_box(0);
v_a_3285_ = lean_array_uget(v_as_3260_, v_i_3262_);
if (!lean_is_scalar(v_a_3285_))
{
lean_object* v_val_3286_; lean_object* v___x_3288_; uint8_t v_isShared_3289_; uint8_t v_isSharedCheck_3318_; 
v_val_3286_ = lean_ctor_get(v_a_3285_, 0);
v_isSharedCheck_3318_ = !lean_is_exclusive(v_a_3285_);
if (v_isSharedCheck_3318_ == 0)
{
v___x_3288_ = v_a_3285_;
v_isShared_3289_ = v_isSharedCheck_3318_;
goto v_resetjp_3287_;
}
else
{
lean_inc(v_val_3286_);
lean_dec(v_a_3285_);
v___x_3288_ = lean_box(0);
v_isShared_3289_ = v_isSharedCheck_3318_;
goto v_resetjp_3287_;
}
v_resetjp_3287_:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; 
v___x_3290_ = lean_box(0);
v___x_3291_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6___closed__0));
lean_inc_ref(v_p_3258_);
lean_inc(v___y_3267_);
lean_inc_ref(v___y_3266_);
lean_inc(v___y_3265_);
lean_inc_ref(v___y_3264_);
lean_inc(v_val_3286_);
v___x_3292_ = lean_apply_6(v_p_3258_, v_val_3286_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, lean_box(0));
if (lean_ptr_tag(v___x_3292_) == 0)
{
lean_object* v_a_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3315_; 
v_a_3293_ = lean_ctor_get(v___x_3292_, 0);
v_isSharedCheck_3315_ = !lean_is_exclusive(v___x_3292_);
if (v_isSharedCheck_3315_ == 0)
{
v___x_3295_ = v___x_3292_;
v_isShared_3296_ = v_isSharedCheck_3315_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_a_3293_);
lean_dec(v___x_3292_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3315_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
uint8_t v___x_3297_; 
v___x_3297_ = lean_unbox(v_a_3293_);
lean_dec(v_a_3293_);
if (v___x_3297_ == 0)
{
lean_del_object(v___x_3295_);
lean_del_object(v___x_3288_);
lean_dec(v_val_3286_);
lean_dec(v_snd_3271_);
v_a_3277_ = v___x_3291_;
goto v___jp_3276_;
}
else
{
lean_object* v___x_3298_; lean_object* v___x_3299_; uint8_t v___x_3300_; lean_object* v___x_3301_; lean_object* v___f_3302_; lean_object* v___y_3303_; uint8_t v___y_3304_; 
v___x_3298_ = l_Lean_LocalDecl_fvarId(v_val_3286_);
lean_dec(v_val_3286_);
v___x_3299_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2_spec__4_spec__5___closed__1));
v___x_3300_ = 0;
v___x_3301_ = lean_box(v___x_3300_);
lean_inc(v_mvarId_3259_);
v___f_3302_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___lam__0___boxed), 10, 5);
lean_closure_set(v___f_3302_, 0, v_mvarId_3259_);
lean_closure_set(v___f_3302_, 1, v___x_3298_);
lean_closure_set(v___f_3302_, 2, v___x_3299_);
lean_closure_set(v___f_3302_, 3, v___x_3301_);
lean_closure_set(v___f_3302_, 4, v___x_3275_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_casesRec_spec__1___redArg(v___f_3302_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_);
v___y_3303_ = _res.v0;
v___y_3304_ = _res.v1;
}
if (v___y_3304_ == 0)
{
if (!lean_is_scalar(v___y_3303_))
{
lean_object* v___x_3306_; 
lean_del_object(v___x_3273_);
lean_dec(v_mvarId_3259_);
lean_dec_ref(v_p_3258_);
if (v_isShared_3289_ == 0)
{
lean_ctor_set(v___x_3288_, 0, v___y_3303_);
v___x_3306_ = v___x_3288_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v___y_3303_);
v___x_3306_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
lean_object* v___x_3307_; lean_object* v___x_3309_; 
v___x_3307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3307_, 0, v___x_3306_);
lean_ctor_set(v___x_3307_, 1, v___x_3290_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set_tag(v___x_3295_, 1);
lean_ctor_set(v___x_3295_, 0, v___x_3307_);
v___x_3309_ = v___x_3295_;
goto v_reusejp_3308_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v___x_3307_);
v___x_3309_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3308_;
}
v_reusejp_3308_:
{
lean_object* v___x_3310_; uint8_t v_tag_3311_; 
v___x_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3310_, 0, v___x_3309_);
lean_ctor_set(v___x_3310_, 1, v_snd_3271_);
v_tag_3311_ = 0;
struct lean_results_1 _res = {v___x_3310_, v_tag_3311_};
return _res;
}
}
}
else
{
lean_del_object(v___x_3295_);
lean_del_object(v___x_3288_);
lean_dec(v_snd_3271_);
v_a_3277_ = v___x_3291_;
goto v___jp_3276_;
}
}
else
{
uint8_t v_tag_3314_; 
lean_del_object(v___x_3295_);
lean_del_object(v___x_3288_);
lean_del_object(v___x_3273_);
lean_dec(v_snd_3271_);
lean_dec(v_mvarId_3259_);
lean_dec_ref(v_p_3258_);
v_tag_3314_ = 1;
struct lean_results_1 _res = {v___y_3303_, v_tag_3314_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3316_; uint8_t v_tag_3317_; 
lean_del_object(v___x_3288_);
lean_dec(v_val_3286_);
lean_del_object(v___x_3273_);
lean_dec(v_snd_3271_);
lean_dec(v_mvarId_3259_);
lean_dec_ref(v_p_3258_);
v_a_3316_ = lean_ctor_get(v___x_3292_, 0);
lean_inc(v_a_3316_);
lean_dec_ref_known(v___x_3292_, 1);
v_tag_3317_ = 1;
struct lean_results_1 _res = {v_a_3316_, v_tag_3317_};
return _res;
}
}
}
else
{
v_a_3277_ = v_snd_3271_;
goto v___jp_3276_;
}
v___jp_3276_:
{
lean_object* v___x_3279_; 
if (v_isShared_3274_ == 0)
{
lean_ctor_set(v___x_3273_, 1, v_a_3277_);
lean_ctor_set(v___x_3273_, 0, v___x_3275_);
v___x_3279_ = v___x_3273_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v___x_3275_);
lean_ctor_set(v_reuseFailAlloc_3284_, 1, v_a_3277_);
v___x_3279_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
size_t v___x_3280_; size_t v___x_3281_; 
v___x_3280_ = ((size_t)1ULL);
v___x_3281_ = lean_usize_add(v_i_3262_, v___x_3280_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3_spec__6(v_p_3258_, v_mvarId_3259_, v_as_3260_, v_sz_3261_, v___x_3281_, v___x_3279_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3___boxed(lean_object* v_p_3321_, lean_object* v_mvarId_3322_, lean_object* v_as_3323_, lean_object* v_sz_3324_, lean_object* v_i_3325_, lean_object* v_b_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_){
_start:
{
size_t v_sz_boxed_3332_; size_t v_i_boxed_3333_; lean_object* v_res_3334_; 
v_sz_boxed_3332_ = lean_unbox_usize(v_sz_3324_);
lean_dec(v_sz_3324_);
v_i_boxed_3333_ = lean_unbox_usize(v_i_3325_);
lean_dec(v_i_3325_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3(v_p_3321_, v_mvarId_3322_, v_as_3323_, v_sz_boxed_3332_, v_i_boxed_3333_, v_b_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
v_res_3334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3334_, 0, _res.v0);
}
lean_dec(v___y_3330_);
lean_dec_ref(v___y_3329_);
lean_dec(v___y_3328_);
lean_dec_ref(v___y_3327_);
lean_dec_ref(v_as_3323_);
return v_res_3334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2(lean_object* v_p_3335_, lean_object* v_mvarId_3336_, lean_object* v_t_3337_, lean_object* v_init_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_){
_start:
{
lean_object* v_root_3344_; lean_object* v_tail_3345_; lean_object* v___y_3346_; uint8_t v___y_3347_; 
v_root_3344_ = lean_ctor_get(v_t_3337_, 0);
v_tail_3345_ = lean_ctor_get(v_t_3337_, 1);
lean_inc(v_mvarId_3336_);
lean_inc_ref(v_p_3335_);
lean_inc_ref(v_init_3338_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__2(v_init_3338_, v_p_3335_, v_mvarId_3336_, v_root_3344_, v_init_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
v___y_3346_ = _res.v0;
v___y_3347_ = _res.v1;
}
lean_dec_ref(v_init_3338_);
if (v___y_3347_ == 0)
{
if (lean_obj_tag(v___y_3346_) == 0)
{
lean_object* v_a_3348_; uint8_t v_tag_3349_; 
lean_dec(v_mvarId_3336_);
lean_dec_ref(v_p_3335_);
v_a_3348_ = lean_ctor_get(v___y_3346_, 0);
lean_inc(v_a_3348_);
lean_dec_ref_known(v___y_3346_, 1);
v_tag_3349_ = 0;
struct lean_results_1 _res = {v_a_3348_, v_tag_3349_};
return _res;
}
else
{
lean_object* v_a_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; size_t v_sz_3353_; size_t v___x_3354_; lean_object* v___y_3355_; uint8_t v___y_3356_; 
v_a_3350_ = lean_ctor_get(v___y_3346_, 0);
lean_inc(v_a_3350_);
lean_dec_ref_known(v___y_3346_, 1);
v___x_3351_ = lean_box(0);
v___x_3352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3352_, 0, v___x_3351_);
lean_ctor_set(v___x_3352_, 1, v_a_3350_);
v_sz_3353_ = lean_array_size(v_tail_3345_);
v___x_3354_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2_spec__3(v_p_3335_, v_mvarId_3336_, v_tail_3345_, v_sz_3353_, v___x_3354_, v___x_3352_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
v___y_3355_ = _res.v0;
v___y_3356_ = _res.v1;
}
if (v___y_3356_ == 0)
{
lean_object* v_fst_3357_; 
v_fst_3357_ = lean_ctor_get(v___y_3355_, 0);
if (!lean_is_scalar(v_fst_3357_))
{
lean_object* v_val_3360_; uint8_t v_tag_3361_; 
lean_inc_ref(v_fst_3357_);
lean_dec(v___y_3355_);
v_val_3360_ = lean_ctor_get(v_fst_3357_, 0);
lean_inc(v_val_3360_);
lean_dec_ref_known(v_fst_3357_, 1);
v_tag_3361_ = 0;
struct lean_results_1 _res = {v_val_3360_, v_tag_3361_};
return _res;
}
else
{
lean_object* v_snd_3358_; uint8_t v_tag_3359_; 
v_snd_3358_ = lean_ctor_get(v___y_3355_, 1);
lean_inc(v_snd_3358_);
lean_dec(v___y_3355_);
v_tag_3359_ = 0;
struct lean_results_1 _res = {v_snd_3358_, v_tag_3359_};
return _res;
}
}
else
{
uint8_t v_tag_3362_; 
v_tag_3362_ = 1;
struct lean_results_1 _res = {v___y_3355_, v_tag_3362_};
return _res;
}
}
}
else
{
uint8_t v_tag_3363_; 
lean_dec(v_mvarId_3336_);
lean_dec_ref(v_p_3335_);
v_tag_3363_ = 1;
struct lean_results_1 _res = {v___y_3346_, v_tag_3363_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2___boxed(lean_object* v_p_3364_, lean_object* v_mvarId_3365_, lean_object* v_t_3366_, lean_object* v_init_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_){
_start:
{
lean_object* v_res_3373_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2(v_p_3364_, v_mvarId_3365_, v_t_3366_, v_init_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_);
v_res_3373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3373_, 0, _res.v0);
}
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
lean_dec(v___y_3369_);
lean_dec_ref(v___y_3368_);
lean_dec_ref(v_t_3366_);
return v_res_3373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesRec___lam__0(lean_object* v_p_3377_, lean_object* v_mvarId_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_){
_start:
{
lean_object* v_lctx_3384_; lean_object* v_decls_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___y_3388_; uint8_t v___y_3389_; 
v_lctx_3384_ = lean_ctor_get(v___y_3379_, 2);
v_decls_3385_ = lean_ctor_get(v_lctx_3384_, 1);
v___x_3386_ = lean_box(0);
v___x_3387_ = ((lean_object*)(l_Lean_MVarId_casesRec___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_casesRec_spec__2(v_p_3377_, v_mvarId_3378_, v_decls_3385_, v___x_3387_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_);
v___y_3388_ = _res.v0;
v___y_3389_ = _res.v1;
}
if (v___y_3389_ == 0)
{
lean_object* v_fst_3390_; 
v_fst_3390_ = lean_ctor_get(v___y_3388_, 0);
lean_inc(v_fst_3390_);
lean_dec(v___y_3388_);
if (!lean_is_scalar(v_fst_3390_))
{
lean_object* v_val_3392_; uint8_t v_tag_3393_; 
v_val_3392_ = lean_ctor_get(v_fst_3390_, 0);
lean_inc(v_val_3392_);
lean_dec_ref_known(v_fst_3390_, 1);
v_tag_3393_ = 0;
struct lean_results_1 _res = {v_val_3392_, v_tag_3393_};
return _res;
}
else
{
uint8_t v_tag_3391_; 
v_tag_3391_ = 0;
struct lean_results_1 _res = {v___x_3386_, v_tag_3391_};
return _res;
}
}
else
{
uint8_t v_tag_3394_; 
v_tag_3394_ = 1;
struct lean_results_1 _res = {v___y_3388_, v_tag_3394_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_casesRec___lam__0___boxed(lean_object* v_p_3395_, lean_object* v_mvarId_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_){
_start:
{
lean_object* v_res_3402_; 
{
struct lean_results_1 _res = l_Lean_MVarId_casesRec___lam__0(v_p_3395_, v_mvarId_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_);
v_res_3402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3402_, 0, _res.v0);
}
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
return v_res_3402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesRec___lam__1(lean_object* v_p_3403_, lean_object* v_mvarId_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_){
_start:
{
lean_object* v___f_3410_; 
lean_inc(v_mvarId_3404_);
v___f_3410_ = lean_alloc_closure((void*)(l_Lean_MVarId_casesRec___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3410_, 0, v_p_3403_);
lean_closure_set(v___f_3410_, 1, v_mvarId_3404_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_3404_, v___f_3410_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_casesRec___lam__1___boxed(lean_object* v_p_3413_, lean_object* v_mvarId_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_){
_start:
{
lean_object* v_res_3420_; 
{
struct lean_results_1 _res = l_Lean_MVarId_casesRec___lam__1(v_p_3413_, v_mvarId_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
v_res_3420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3420_, 0, _res.v0);
}
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
lean_dec(v___y_3416_);
lean_dec_ref(v___y_3415_);
return v_res_3420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesRec(lean_object* v_mvarId_3421_, lean_object* v_p_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_){
_start:
{
lean_object* v___f_3428_; 
v___f_3428_ = lean_alloc_closure((void*)(l_Lean_MVarId_casesRec___lam__1___boxed), 7, 1);
lean_closure_set(v___f_3428_, 0, v_p_3422_);
return l_Lean_Meta_saturate(v_mvarId_3421_, v___f_3428_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_casesRec___boxed(lean_object* v_mvarId_3431_, lean_object* v_p_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_){
_start:
{
lean_object* v_res_3438_; 
{
struct lean_results_1 _res = l_Lean_MVarId_casesRec(v_mvarId_3431_, v_p_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
v_res_3438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3438_, 0, _res.v0);
}
lean_dec(v_a_3436_);
lean_dec_ref(v_a_3435_);
lean_dec(v_a_3434_);
lean_dec_ref(v_a_3433_);
return v_res_3438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg(lean_object* v_e_3439_, lean_object* v___y_3440_){
_start:
{
uint8_t v___x_3442_; 
v___x_3442_ = l_Lean_Expr_hasMVar(v_e_3439_);
if (v___x_3442_ == 0)
{
uint8_t v_tag_3443_; 
v_tag_3443_ = 0;
struct lean_results_1 _res = {v_e_3439_, v_tag_3443_};
return _res;
}
else
{
lean_object* v___x_3444_; lean_object* v_mctx_3445_; lean_object* v___x_3446_; lean_object* v_fst_3447_; lean_object* v_snd_3448_; lean_object* v___x_3449_; lean_object* v_cache_3450_; lean_object* v_zetaDeltaFVarIds_3451_; lean_object* v_postponed_3452_; lean_object* v_diag_3453_; lean_object* v___x_3455_; uint8_t v_isShared_3456_; uint8_t v_isSharedCheck_3462_; 
v___x_3444_ = lean_st_ref_get(v___y_3440_);
v_mctx_3445_ = lean_ctor_get(v___x_3444_, 0);
lean_inc_ref(v_mctx_3445_);
lean_dec(v___x_3444_);
v___x_3446_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_3439_, v_mctx_3445_);
v_fst_3447_ = lean_ctor_get(v___x_3446_, 0);
lean_inc(v_fst_3447_);
v_snd_3448_ = lean_ctor_get(v___x_3446_, 1);
lean_inc(v_snd_3448_);
lean_dec_ref(v___x_3446_);
v___x_3449_ = lean_st_ref_take(v___y_3440_);
v_cache_3450_ = lean_ctor_get(v___x_3449_, 1);
v_zetaDeltaFVarIds_3451_ = lean_ctor_get(v___x_3449_, 2);
v_postponed_3452_ = lean_ctor_get(v___x_3449_, 3);
v_diag_3453_ = lean_ctor_get(v___x_3449_, 4);
v_isSharedCheck_3462_ = !lean_is_exclusive(v___x_3449_);
if (v_isSharedCheck_3462_ == 0)
{
lean_object* v_unused_3463_; 
v_unused_3463_ = lean_ctor_get(v___x_3449_, 0);
lean_dec(v_unused_3463_);
v___x_3455_ = v___x_3449_;
v_isShared_3456_ = v_isSharedCheck_3462_;
goto v_resetjp_3454_;
}
else
{
lean_inc(v_diag_3453_);
lean_inc(v_postponed_3452_);
lean_inc(v_zetaDeltaFVarIds_3451_);
lean_inc(v_cache_3450_);
lean_dec(v___x_3449_);
v___x_3455_ = lean_box(0);
v_isShared_3456_ = v_isSharedCheck_3462_;
goto v_resetjp_3454_;
}
v_resetjp_3454_:
{
lean_object* v___x_3458_; 
if (v_isShared_3456_ == 0)
{
lean_ctor_set(v___x_3455_, 0, v_snd_3448_);
v___x_3458_ = v___x_3455_;
goto v_reusejp_3457_;
}
else
{
lean_object* v_reuseFailAlloc_3461_; 
v_reuseFailAlloc_3461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3461_, 0, v_snd_3448_);
lean_ctor_set(v_reuseFailAlloc_3461_, 1, v_cache_3450_);
lean_ctor_set(v_reuseFailAlloc_3461_, 2, v_zetaDeltaFVarIds_3451_);
lean_ctor_set(v_reuseFailAlloc_3461_, 3, v_postponed_3452_);
lean_ctor_set(v_reuseFailAlloc_3461_, 4, v_diag_3453_);
v___x_3458_ = v_reuseFailAlloc_3461_;
goto v_reusejp_3457_;
}
v_reusejp_3457_:
{
lean_object* v___x_3459_; uint8_t v_tag_3460_; 
v___x_3459_ = lean_st_ref_put(v___y_3440_, v___x_3458_);
v_tag_3460_ = 0;
struct lean_results_1 _res = {v_fst_3447_, v_tag_3460_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg___boxed(lean_object* v_e_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_){
_start:
{
lean_object* v_res_3467_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg(v_e_3464_, v___y_3465_);
v_res_3467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3467_, 0, _res.v0);
}
lean_dec(v___y_3465_);
return v_res_3467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0(lean_object* v_e_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg(v_e_3468_, v___y_3470_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___boxed(lean_object* v_e_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_){
_start:
{
lean_object* v_res_3482_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0(v_e_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_);
v_res_3482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3482_, 0, _res.v0);
}
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
return v_res_3482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesAnd___lam__0(lean_object* v_localDecl_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_){
_start:
{
lean_object* v___x_3492_; lean_object* v___y_3493_; uint8_t v___y_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; uint8_t v_tag_3498_; lean_object* v___x_3499_; 
v___x_3492_ = l_Lean_LocalDecl_type(v_localDecl_3486_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg(v___x_3492_, v___y_3488_);
v___y_3493_ = _res.v0;
v___y_3494_ = _res.v1;
}
v___x_3495_ = ((lean_object*)(l_Lean_MVarId_casesAnd___lam__0___closed__1));
v___x_3496_ = lean_unsigned_to_nat(2u);
v___x_3497_ = l_Lean_Expr_isAppOfArity(v___y_3493_, v___x_3495_, v___x_3496_);
lean_dec(v___y_3493_);
v_tag_3498_ = 0;
v___x_3499_ = lean_box(v___x_3497_);
struct lean_results_1 _res = {v___x_3499_, v_tag_3498_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_casesAnd___lam__0___boxed(lean_object* v_localDecl_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_){
_start:
{
lean_object* v_res_3506_; 
{
struct lean_results_1 _res = l_Lean_MVarId_casesAnd___lam__0(v_localDecl_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
v_res_3506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3506_, 0, _res.v0);
}
lean_dec(v___y_3504_);
lean_dec_ref(v___y_3503_);
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
lean_dec_ref(v_localDecl_3500_);
return v_res_3506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_casesAnd(lean_object* v_mvarId_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_){
_start:
{
lean_object* v___f_3519_; lean_object* v___y_3520_; uint8_t v___y_3521_; 
v___f_3519_ = ((lean_object*)(l_Lean_MVarId_casesAnd___closed__0));
{
struct lean_results_1 _res = l_Lean_MVarId_casesRec(v_mvarId_3513_, v___f_3519_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
v___y_3520_ = _res.v0;
v___y_3521_ = _res.v1;
}
if (v___y_3521_ == 0)
{
lean_object* v___x_3522_; lean_object* v___y_3523_; uint8_t v___y_3524_; 
v___x_3522_ = ((lean_object*)(l_Lean_MVarId_casesAnd___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_exactlyOne(v___y_3520_, v___x_3522_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
v___y_3523_ = _res.v0;
v___y_3524_ = _res.v1;
}
lean_dec(v___y_3520_);
struct lean_results_1 _res = {v___y_3523_, v___y_3524_};
return _res;
}
else
{
uint8_t v_tag_3525_; 
v_tag_3525_ = 1;
struct lean_results_1 _res = {v___y_3520_, v_tag_3525_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_casesAnd___boxed(lean_object* v_mvarId_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_){
_start:
{
lean_object* v_res_3532_; 
{
struct lean_results_1 _res = l_Lean_MVarId_casesAnd(v_mvarId_3526_, v_a_3527_, v_a_3528_, v_a_3529_, v_a_3530_);
v_res_3532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3532_, 0, _res.v0);
}
lean_dec(v_a_3530_);
lean_dec_ref(v_a_3529_);
lean_dec(v_a_3528_);
lean_dec_ref(v_a_3527_);
return v_res_3532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_substEqs___lam__0(lean_object* v_localDecl_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_){
_start:
{
lean_object* v___x_3539_; lean_object* v___y_3540_; uint8_t v___y_3541_; uint8_t v___x_3542_; 
v___x_3539_ = l_Lean_LocalDecl_type(v_localDecl_3533_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_casesAnd_spec__0___redArg(v___x_3539_, v___y_3535_);
v___y_3540_ = _res.v0;
v___y_3541_ = _res.v1;
}
v___x_3542_ = l_Lean_Expr_isEq(v___y_3540_);
if (v___x_3542_ == 0)
{
uint8_t v___x_3543_; uint8_t v_tag_3544_; lean_object* v___x_3545_; 
v___x_3543_ = l_Lean_Expr_isHEq(v___y_3540_);
lean_dec(v___y_3540_);
v_tag_3544_ = 0;
v___x_3545_ = lean_box(v___x_3543_);
struct lean_results_1 _res = {v___x_3545_, v_tag_3544_};
return _res;
}
else
{
uint8_t v_tag_3546_; lean_object* v___x_3547_; 
lean_dec(v___y_3540_);
v_tag_3546_ = 0;
v___x_3547_ = lean_box(v___x_3542_);
struct lean_results_1 _res = {v___x_3547_, v_tag_3546_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_substEqs___lam__0___boxed(lean_object* v_localDecl_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_){
_start:
{
lean_object* v_res_3554_; 
{
struct lean_results_1 _res = l_Lean_MVarId_substEqs___lam__0(v_localDecl_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
v_res_3554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3554_, 0, _res.v0);
}
lean_dec(v___y_3552_);
lean_dec_ref(v___y_3551_);
lean_dec(v___y_3550_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v_localDecl_3548_);
return v_res_3554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_substEqs(lean_object* v_mvarId_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_){
_start:
{
lean_object* v___f_3562_; lean_object* v___y_3563_; uint8_t v___y_3564_; 
v___f_3562_ = ((lean_object*)(l_Lean_MVarId_substEqs___closed__0));
{
struct lean_results_1 _res = l_Lean_MVarId_casesRec(v_mvarId_3556_, v___f_3562_, v_a_3557_, v_a_3558_, v_a_3559_, v_a_3560_);
v___y_3563_ = _res.v0;
v___y_3564_ = _res.v1;
}
if (v___y_3564_ == 0)
{
lean_object* v___x_3565_; lean_object* v___y_3566_; uint8_t v___y_3567_; 
v___x_3565_ = ((lean_object*)(l_Lean_MVarId_casesAnd___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_ensureAtMostOne(v___y_3563_, v___x_3565_, v_a_3557_, v_a_3558_, v_a_3559_, v_a_3560_);
v___y_3566_ = _res.v0;
v___y_3567_ = _res.v1;
}
lean_dec(v___y_3563_);
struct lean_results_1 _res = {v___y_3566_, v___y_3567_};
return _res;
}
else
{
uint8_t v_tag_3568_; 
v_tag_3568_ = 1;
struct lean_results_1 _res = {v___y_3563_, v_tag_3568_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_substEqs___boxed(lean_object* v_mvarId_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_){
_start:
{
lean_object* v_res_3575_; 
{
struct lean_results_1 _res = l_Lean_MVarId_substEqs(v_mvarId_3569_, v_a_3570_, v_a_3571_, v_a_3572_, v_a_3573_);
v_res_3575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3575_, 0, _res.v0);
}
lean_dec(v_a_3573_);
lean_dec_ref(v_a_3572_);
lean_dec(v_a_3571_);
lean_dec_ref(v_a_3570_);
return v_res_3575_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___lam__0(lean_object* v_goalType_3576_, lean_object* v_tag_3577_, lean_object* v_hyp_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_){
_start:
{
lean_object* v___y_3584_; uint8_t v___y_3585_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_goalType_3576_, v_tag_3577_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_);
v___y_3584_ = _res.v0;
v___y_3585_ = _res.v1;
}
if (v___y_3585_ == 0)
{
lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; uint8_t v___x_3589_; uint8_t v___x_3590_; uint8_t v___x_3591_; lean_object* v___y_3592_; uint8_t v___y_3593_; 
v___x_3586_ = lean_unsigned_to_nat(1u);
v___x_3587_ = lean_mk_empty_array_with_capacity(v___x_3586_);
lean_inc_ref(v_hyp_3578_);
v___x_3588_ = lean_array_push(v___x_3587_, v_hyp_3578_);
v___x_3589_ = 0;
v___x_3590_ = 1;
v___x_3591_ = 1;
lean_inc(v___y_3584_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3588_, v___y_3584_, v___x_3589_, v___x_3590_, v___x_3589_, v___x_3590_, v___x_3591_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_);
v___y_3592_ = _res.v0;
v___y_3593_ = _res.v1;
}
lean_dec_ref(v___x_3588_);
if (v___y_3593_ == 0)
{
lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; uint8_t v_tag_3598_; 
v___x_3594_ = l_Lean_Expr_mvarId_x21(v___y_3584_);
lean_dec(v___y_3584_);
v___x_3595_ = l_Lean_Expr_fvarId_x21(v_hyp_3578_);
lean_dec_ref(v_hyp_3578_);
v___x_3596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3596_, 0, v___x_3594_);
lean_ctor_set(v___x_3596_, 1, v___x_3595_);
v___x_3597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3597_, 0, v___y_3592_);
lean_ctor_set(v___x_3597_, 1, v___x_3596_);
v_tag_3598_ = 0;
struct lean_results_1 _res = {v___x_3597_, v_tag_3598_};
return _res;
}
else
{
uint8_t v_tag_3599_; 
lean_dec(v___y_3584_);
lean_dec_ref(v_hyp_3578_);
v_tag_3599_ = 1;
struct lean_results_1 _res = {v___y_3592_, v_tag_3599_};
return _res;
}
}
else
{
uint8_t v_tag_3600_; 
lean_dec_ref(v_hyp_3578_);
v_tag_3600_ = 1;
struct lean_results_1 _res = {v___y_3584_, v_tag_3600_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___lam__0___boxed(lean_object* v_goalType_3601_, lean_object* v_tag_3602_, lean_object* v_hyp_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_){
_start:
{
lean_object* v_res_3609_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___lam__0(v_goalType_3601_, v_tag_3602_, v_hyp_3603_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_);
v_res_3609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3609_, 0, _res.v0);
}
lean_dec(v___y_3607_);
lean_dec_ref(v___y_3606_);
lean_dec(v___y_3605_);
lean_dec_ref(v___y_3604_);
return v_res_3609_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(lean_object* v_p_3610_, lean_object* v_hName_3611_, lean_object* v_goalType_3612_, lean_object* v_tag_3613_, lean_object* v_a_3614_, lean_object* v_a_3615_, lean_object* v_a_3616_, lean_object* v_a_3617_){
_start:
{
lean_object* v___f_3619_; 
v___f_3619_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3619_, 0, v_goalType_3612_);
lean_closure_set(v___f_3619_, 1, v_tag_3613_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Cases_0__Lean_Meta_withNewEqs_loop_spec__0___redArg(v_hName_3611_, v_p_3610_, v___f_3619_, v_a_3614_, v_a_3615_, v_a_3616_, v_a_3617_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal___boxed(lean_object* v_p_3622_, lean_object* v_hName_3623_, lean_object* v_goalType_3624_, lean_object* v_tag_3625_, lean_object* v_a_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_){
_start:
{
lean_object* v_res_3631_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(v_p_3622_, v_hName_3623_, v_goalType_3624_, v_tag_3625_, v_a_3626_, v_a_3627_, v_a_3628_, v_a_3629_);
v_res_3631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3631_, 0, _res.v0);
}
lean_dec(v_a_3629_);
lean_dec_ref(v_a_3628_);
lean_dec(v_a_3627_);
lean_dec_ref(v_a_3626_);
return v_res_3631_;
}
}
static lean_object* _init_l_Lean_MVarId_byCases___lam__0___closed__7(void){
_start:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3643_ = lean_box(0);
v___x_3644_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__6));
v___x_3645_ = l_Lean_Expr_const___override(v___x_3644_, v___x_3643_);
return v___x_3645_;
}
}
static lean_object* _init_l_Lean_MVarId_byCases___lam__0___closed__10(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__9));
v___x_3650_ = l_Lean_stringToMessageData(v___x_3649_);
return v___x_3650_;
}
}
static lean_object* _init_l_Lean_MVarId_byCases___lam__0___closed__11(void){
_start:
{
lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3651_ = lean_obj_once(&l_Lean_MVarId_byCases___lam__0___closed__10, &l_Lean_MVarId_byCases___lam__0___closed__10_once, _init_l_Lean_MVarId_byCases___lam__0___closed__10);
v___x_3652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3652_, 0, v___x_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCases___lam__0(lean_object* v_mvarId_3653_, lean_object* v_p_3654_, lean_object* v_hName_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_){
_start:
{
lean_object* v___y_3661_; uint8_t v___y_3662_; 
lean_inc(v_mvarId_3653_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3653_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v___y_3661_ = _res.v0;
v___y_3662_ = _res.v1;
}
if (v___y_3662_ == 0)
{
lean_object* v___y_3663_; uint8_t v___y_3664_; 
lean_inc(v_mvarId_3653_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_3653_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v___y_3663_ = _res.v0;
v___y_3664_ = _res.v1;
}
if (v___y_3664_ == 0)
{
lean_object* v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3669_; lean_object* v___y_3697_; uint8_t v___y_3698_; 
lean_inc(v___y_3661_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_3661_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v___y_3697_ = _res.v0;
v___y_3698_ = _res.v1;
}
if (v___y_3698_ == 0)
{
uint8_t v___x_3699_; 
v___x_3699_ = lean_unbox(v___y_3697_);
lean_dec(v___y_3697_);
if (v___x_3699_ == 0)
{
lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___y_3703_; uint8_t v___y_3704_; 
v___x_3700_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__8));
lean_inc(v_mvarId_3653_);
v___x_3701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3701_, 0, v_mvarId_3653_);
v___x_3702_ = lean_obj_once(&l_Lean_MVarId_byCases___lam__0___closed__11, &l_Lean_MVarId_byCases___lam__0___closed__11_once, _init_l_Lean_MVarId_byCases___lam__0___closed__11);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___x_3700_, v___x_3701_, v___x_3702_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v___y_3703_ = _res.v0;
v___y_3704_ = _res.v1;
}
if (v___y_3704_ == 0)
{
lean_dec(v___y_3703_);
v___y_3666_ = v___y_3656_;
v___y_3667_ = v___y_3657_;
v___y_3668_ = v___y_3658_;
v___y_3669_ = v___y_3659_;
goto v___jp_3665_;
}
else
{
uint8_t v_tag_3705_; 
lean_dec(v___y_3663_);
lean_dec(v___y_3661_);
lean_dec(v_hName_3655_);
lean_dec_ref(v_p_3654_);
lean_dec(v_mvarId_3653_);
v_tag_3705_ = 1;
struct lean_results_1 _res = {v___y_3703_, v_tag_3705_};
return _res;
}
}
else
{
v___y_3666_ = v___y_3656_;
v___y_3667_ = v___y_3657_;
v___y_3668_ = v___y_3658_;
v___y_3669_ = v___y_3659_;
goto v___jp_3665_;
}
}
else
{
uint8_t v_tag_3706_; 
lean_dec(v___y_3663_);
lean_dec(v___y_3661_);
lean_dec(v_hName_3655_);
lean_dec_ref(v_p_3654_);
lean_dec(v_mvarId_3653_);
v_tag_3706_ = 1;
struct lean_results_1 _res = {v___y_3697_, v_tag_3706_};
return _res;
}
v___jp_3665_:
{
lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___y_3672_; uint8_t v___y_3673_; 
v___x_3670_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__1));
lean_inc(v___y_3663_);
v___x_3671_ = l_Lean_Name_append(v___y_3663_, v___x_3670_);
lean_inc(v___y_3661_);
lean_inc(v_hName_3655_);
lean_inc_ref(v_p_3654_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(v_p_3654_, v_hName_3655_, v___y_3661_, v___x_3671_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
v___y_3672_ = _res.v0;
v___y_3673_ = _res.v1;
}
if (v___y_3673_ == 0)
{
lean_object* v_fst_3674_; lean_object* v_snd_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___y_3679_; uint8_t v___y_3680_; 
v_fst_3674_ = lean_ctor_get(v___y_3672_, 0);
lean_inc(v_fst_3674_);
v_snd_3675_ = lean_ctor_get(v___y_3672_, 1);
lean_inc(v_snd_3675_);
lean_dec(v___y_3672_);
lean_inc_ref(v_p_3654_);
v___x_3676_ = l_Lean_mkNot(v_p_3654_);
v___x_3677_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__3));
v___x_3678_ = l_Lean_Name_append(v___y_3663_, v___x_3677_);
lean_inc(v___y_3661_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(v___x_3676_, v_hName_3655_, v___y_3661_, v___x_3678_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
v___y_3679_ = _res.v0;
v___y_3680_ = _res.v1;
}
if (v___y_3680_ == 0)
{
lean_object* v_fst_3681_; lean_object* v_snd_3682_; lean_object* v___x_3684_; uint8_t v_isShared_3685_; uint8_t v_isSharedCheck_3694_; 
v_fst_3681_ = lean_ctor_get(v___y_3679_, 0);
v_snd_3682_ = lean_ctor_get(v___y_3679_, 1);
v_isSharedCheck_3694_ = !lean_is_exclusive(v___y_3679_);
if (v_isSharedCheck_3694_ == 0)
{
v___x_3684_ = v___y_3679_;
v_isShared_3685_ = v_isSharedCheck_3694_;
goto v_resetjp_3683_;
}
else
{
lean_inc(v_snd_3682_);
lean_inc(v_fst_3681_);
lean_dec(v___y_3679_);
v___x_3684_ = lean_box(0);
v_isShared_3685_ = v_isSharedCheck_3694_;
goto v_resetjp_3683_;
}
v_resetjp_3683_:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___y_3688_; uint8_t v___y_3689_; lean_object* v___x_3691_; 
v___x_3686_ = lean_obj_once(&l_Lean_MVarId_byCases___lam__0___closed__7, &l_Lean_MVarId_byCases___lam__0___closed__7_once, _init_l_Lean_MVarId_byCases___lam__0___closed__7);
v___x_3687_ = l_Lean_mkApp4(v___x_3686_, v_p_3654_, v___y_3661_, v_fst_3674_, v_fst_3681_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(v_mvarId_3653_, v___x_3687_, v___y_3667_);
v___y_3688_ = _res.v0;
v___y_3689_ = _res.v1;
}
lean_dec(v___y_3688_);
if (v_isShared_3685_ == 0)
{
lean_ctor_set(v___x_3684_, 0, v_snd_3675_);
v___x_3691_ = v___x_3684_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v_snd_3675_);
lean_ctor_set(v_reuseFailAlloc_3693_, 1, v_snd_3682_);
v___x_3691_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
uint8_t v_tag_3692_; 
v_tag_3692_ = 0;
struct lean_results_1 _res = {v___x_3691_, v_tag_3692_};
return _res;
}
}
}
else
{
uint8_t v_tag_3695_; 
lean_dec(v_snd_3675_);
lean_dec(v_fst_3674_);
lean_dec(v___y_3661_);
lean_dec_ref(v_p_3654_);
lean_dec(v_mvarId_3653_);
v_tag_3695_ = 1;
struct lean_results_1 _res = {v___y_3679_, v_tag_3695_};
return _res;
}
}
else
{
uint8_t v_tag_3696_; 
lean_dec(v___y_3663_);
lean_dec(v___y_3661_);
lean_dec(v_hName_3655_);
lean_dec_ref(v_p_3654_);
lean_dec(v_mvarId_3653_);
v_tag_3696_ = 1;
struct lean_results_1 _res = {v___y_3672_, v_tag_3696_};
return _res;
}
}
}
else
{
uint8_t v_tag_3707_; 
lean_dec(v___y_3661_);
lean_dec(v_hName_3655_);
lean_dec_ref(v_p_3654_);
lean_dec(v_mvarId_3653_);
v_tag_3707_ = 1;
struct lean_results_1 _res = {v___y_3663_, v_tag_3707_};
return _res;
}
}
else
{
uint8_t v_tag_3708_; 
lean_dec(v_hName_3655_);
lean_dec_ref(v_p_3654_);
lean_dec(v_mvarId_3653_);
v_tag_3708_ = 1;
struct lean_results_1 _res = {v___y_3661_, v_tag_3708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_byCases___lam__0___boxed(lean_object* v_mvarId_3709_, lean_object* v_p_3710_, lean_object* v_hName_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_){
_start:
{
lean_object* v_res_3717_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byCases___lam__0(v_mvarId_3709_, v_p_3710_, v_hName_3711_, v___y_3712_, v___y_3713_, v___y_3714_, v___y_3715_);
v_res_3717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3717_, 0, _res.v0);
}
lean_dec(v___y_3715_);
lean_dec_ref(v___y_3714_);
lean_dec(v___y_3713_);
lean_dec_ref(v___y_3712_);
return v_res_3717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCases(lean_object* v_mvarId_3718_, lean_object* v_p_3719_, lean_object* v_hName_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_){
_start:
{
lean_object* v___f_3726_; 
lean_inc(v_mvarId_3718_);
v___f_3726_ = lean_alloc_closure((void*)(l_Lean_MVarId_byCases___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3726_, 0, v_mvarId_3718_);
lean_closure_set(v___f_3726_, 1, v_p_3719_);
lean_closure_set(v___f_3726_, 2, v_hName_3720_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_3718_, v___f_3726_, v_a_3721_, v_a_3722_, v_a_3723_, v_a_3724_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_byCases___boxed(lean_object* v_mvarId_3729_, lean_object* v_p_3730_, lean_object* v_hName_3731_, lean_object* v_a_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_, lean_object* v_a_3736_){
_start:
{
lean_object* v_res_3737_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byCases(v_mvarId_3729_, v_p_3730_, v_hName_3731_, v_a_3732_, v_a_3733_, v_a_3734_, v_a_3735_);
v_res_3737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3737_, 0, _res.v0);
}
lean_dec(v_a_3735_);
lean_dec_ref(v_a_3734_);
lean_dec(v_a_3733_);
lean_dec_ref(v_a_3732_);
return v_res_3737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCasesDec___lam__0(lean_object* v_mvarId_3741_, lean_object* v_p_3742_, lean_object* v_hName_3743_, lean_object* v_dec_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_){
_start:
{
lean_object* v___y_3750_; uint8_t v___y_3751_; 
lean_inc(v_mvarId_3741_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3741_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_);
v___y_3750_ = _res.v0;
v___y_3751_ = _res.v1;
}
if (v___y_3751_ == 0)
{
lean_object* v___y_3752_; uint8_t v___y_3753_; 
lean_inc(v_mvarId_3741_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_3741_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_);
v___y_3752_ = _res.v0;
v___y_3753_ = _res.v1;
}
if (v___y_3753_ == 0)
{
lean_object* v___y_3754_; uint8_t v___y_3755_; 
lean_inc(v___y_3750_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_3750_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_);
v___y_3754_ = _res.v0;
v___y_3755_ = _res.v1;
}
if (v___y_3755_ == 0)
{
lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___y_3758_; uint8_t v___y_3759_; 
v___x_3756_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__1));
lean_inc(v___y_3752_);
v___x_3757_ = l_Lean_Name_append(v___y_3752_, v___x_3756_);
lean_inc(v___y_3750_);
lean_inc(v_hName_3743_);
lean_inc_ref(v_p_3742_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(v_p_3742_, v_hName_3743_, v___y_3750_, v___x_3757_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_);
v___y_3758_ = _res.v0;
v___y_3759_ = _res.v1;
}
if (v___y_3759_ == 0)
{
lean_object* v_fst_3760_; lean_object* v_snd_3761_; lean_object* v___x_3763_; uint8_t v_isShared_3764_; uint8_t v_isSharedCheck_3790_; 
v_fst_3760_ = lean_ctor_get(v___y_3758_, 0);
v_snd_3761_ = lean_ctor_get(v___y_3758_, 1);
v_isSharedCheck_3790_ = !lean_is_exclusive(v___y_3758_);
if (v_isSharedCheck_3790_ == 0)
{
v___x_3763_ = v___y_3758_;
v_isShared_3764_ = v_isSharedCheck_3790_;
goto v_resetjp_3762_;
}
else
{
lean_inc(v_snd_3761_);
lean_inc(v_fst_3760_);
lean_dec(v___y_3758_);
v___x_3763_ = lean_box(0);
v_isShared_3764_ = v_isSharedCheck_3790_;
goto v_resetjp_3762_;
}
v_resetjp_3762_:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___y_3768_; uint8_t v___y_3769_; 
lean_inc_ref(v_p_3742_);
v___x_3765_ = l_Lean_mkNot(v_p_3742_);
v___x_3766_ = ((lean_object*)(l_Lean_MVarId_byCases___lam__0___closed__3));
v___x_3767_ = l_Lean_Name_append(v___y_3752_, v___x_3766_);
lean_inc(v___y_3750_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_mkByCasesSubgoal(v___x_3765_, v_hName_3743_, v___y_3750_, v___x_3767_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_);
v___y_3768_ = _res.v0;
v___y_3769_ = _res.v1;
}
if (v___y_3769_ == 0)
{
lean_object* v_fst_3770_; lean_object* v_snd_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3788_; 
v_fst_3770_ = lean_ctor_get(v___y_3768_, 0);
v_snd_3771_ = lean_ctor_get(v___y_3768_, 1);
v_isSharedCheck_3788_ = !lean_is_exclusive(v___y_3768_);
if (v_isSharedCheck_3788_ == 0)
{
v___x_3773_ = v___y_3768_;
v_isShared_3774_ = v_isSharedCheck_3788_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_snd_3771_);
lean_inc(v_fst_3770_);
lean_dec(v___y_3768_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3788_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3778_; 
v___x_3775_ = ((lean_object*)(l_Lean_MVarId_byCasesDec___lam__0___closed__1));
v___x_3776_ = lean_box(0);
if (v_isShared_3764_ == 0)
{
lean_ctor_set_tag(v___x_3763_, 1);
lean_ctor_set(v___x_3763_, 1, v___x_3776_);
lean_ctor_set(v___x_3763_, 0, v___y_3754_);
v___x_3778_ = v___x_3763_;
goto v_reusejp_3777_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v___y_3754_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v___x_3776_);
v___x_3778_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3777_;
}
v_reusejp_3777_:
{
lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___y_3781_; uint8_t v___y_3782_; lean_object* v___x_3784_; 
v___x_3779_ = l_Lean_Expr_const___override(v___x_3775_, v___x_3778_);
v___x_3780_ = l_Lean_mkApp5(v___x_3779_, v___y_3750_, v_p_3742_, v_dec_3744_, v_fst_3760_, v_fst_3770_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_generalizeTargetsEq_spec__1___redArg(v_mvarId_3741_, v___x_3780_, v___y_3746_);
v___y_3781_ = _res.v0;
v___y_3782_ = _res.v1;
}
lean_dec(v___y_3781_);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 0, v_snd_3761_);
v___x_3784_ = v___x_3773_;
goto v_reusejp_3783_;
}
else
{
lean_object* v_reuseFailAlloc_3786_; 
v_reuseFailAlloc_3786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3786_, 0, v_snd_3761_);
lean_ctor_set(v_reuseFailAlloc_3786_, 1, v_snd_3771_);
v___x_3784_ = v_reuseFailAlloc_3786_;
goto v_reusejp_3783_;
}
v_reusejp_3783_:
{
uint8_t v_tag_3785_; 
v_tag_3785_ = 0;
struct lean_results_1 _res = {v___x_3784_, v_tag_3785_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3789_; 
lean_del_object(v___x_3763_);
lean_dec(v_snd_3761_);
lean_dec(v_fst_3760_);
lean_dec(v___y_3754_);
lean_dec(v___y_3750_);
lean_dec_ref(v_dec_3744_);
lean_dec_ref(v_p_3742_);
lean_dec(v_mvarId_3741_);
v_tag_3789_ = 1;
struct lean_results_1 _res = {v___y_3768_, v_tag_3789_};
return _res;
}
}
}
else
{
uint8_t v_tag_3791_; 
lean_dec(v___y_3754_);
lean_dec(v___y_3752_);
lean_dec(v___y_3750_);
lean_dec_ref(v_dec_3744_);
lean_dec(v_hName_3743_);
lean_dec_ref(v_p_3742_);
lean_dec(v_mvarId_3741_);
v_tag_3791_ = 1;
struct lean_results_1 _res = {v___y_3758_, v_tag_3791_};
return _res;
}
}
else
{
uint8_t v_tag_3792_; 
lean_dec(v___y_3752_);
lean_dec(v___y_3750_);
lean_dec_ref(v_dec_3744_);
lean_dec(v_hName_3743_);
lean_dec_ref(v_p_3742_);
lean_dec(v_mvarId_3741_);
v_tag_3792_ = 1;
struct lean_results_1 _res = {v___y_3754_, v_tag_3792_};
return _res;
}
}
else
{
uint8_t v_tag_3793_; 
lean_dec(v___y_3750_);
lean_dec_ref(v_dec_3744_);
lean_dec(v_hName_3743_);
lean_dec_ref(v_p_3742_);
lean_dec(v_mvarId_3741_);
v_tag_3793_ = 1;
struct lean_results_1 _res = {v___y_3752_, v_tag_3793_};
return _res;
}
}
else
{
uint8_t v_tag_3794_; 
lean_dec_ref(v_dec_3744_);
lean_dec(v_hName_3743_);
lean_dec_ref(v_p_3742_);
lean_dec(v_mvarId_3741_);
v_tag_3794_ = 1;
struct lean_results_1 _res = {v___y_3750_, v_tag_3794_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_byCasesDec___lam__0___boxed(lean_object* v_mvarId_3795_, lean_object* v_p_3796_, lean_object* v_hName_3797_, lean_object* v_dec_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_){
_start:
{
lean_object* v_res_3804_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byCasesDec___lam__0(v_mvarId_3795_, v_p_3796_, v_hName_3797_, v_dec_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_);
v_res_3804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3804_, 0, _res.v0);
}
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3801_);
lean_dec(v___y_3800_);
lean_dec_ref(v___y_3799_);
return v_res_3804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_byCasesDec(lean_object* v_mvarId_3805_, lean_object* v_p_3806_, lean_object* v_dec_3807_, lean_object* v_hName_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_, lean_object* v_a_3811_, lean_object* v_a_3812_){
_start:
{
lean_object* v___f_3814_; 
lean_inc(v_mvarId_3805_);
v___f_3814_ = lean_alloc_closure((void*)(l_Lean_MVarId_byCasesDec___lam__0___boxed), 9, 4);
lean_closure_set(v___f_3814_, 0, v_mvarId_3805_);
lean_closure_set(v___f_3814_, 1, v_p_3806_);
lean_closure_set(v___f_3814_, 2, v_hName_3808_);
lean_closure_set(v___f_3814_, 3, v_dec_3807_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_generalizeTargetsEq_spec__2___redArg(v_mvarId_3805_, v___f_3814_, v_a_3809_, v_a_3810_, v_a_3811_, v_a_3812_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_byCasesDec___boxed(lean_object* v_mvarId_3817_, lean_object* v_p_3818_, lean_object* v_dec_3819_, lean_object* v_hName_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_){
_start:
{
lean_object* v_res_3826_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byCasesDec(v_mvarId_3817_, v_p_3818_, v_dec_3819_, v_hName_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_);
v_res_3826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3826_, 0, _res.v0);
}
lean_dec(v_a_3824_);
lean_dec_ref(v_a_3823_);
lean_dec(v_a_3822_);
lean_dec_ref(v_a_3821_);
return v_res_3826_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; 
v___x_3877_ = lean_unsigned_to_nat(4241171151u);
v___x_3878_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_));
v___x_3879_ = l_Lean_Name_num___override(v___x_3878_, v___x_3877_);
return v___x_3879_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; 
v___x_3881_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_));
v___x_3882_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_);
v___x_3883_ = l_Lean_Name_str___override(v___x_3882_, v___x_3881_);
return v___x_3883_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3885_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_));
v___x_3886_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_);
v___x_3887_ = l_Lean_Name_str___override(v___x_3886_, v___x_3885_);
return v___x_3887_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3888_ = lean_unsigned_to_nat(2u);
v___x_3889_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_);
v___x_3890_ = l_Lean_Name_num___override(v___x_3889_, v___x_3888_);
return v___x_3890_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3892_; uint8_t v___x_3893_; lean_object* v___x_3894_; 
v___x_3892_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_));
v___x_3893_ = 0;
v___x_3894_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3892_, v___x_3893_, v___x_3894_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2____boxed(lean_object* v_a_3897_){
_start:
{
lean_object* v_res_3898_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2_();
v_res_3898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3898_, 0, _res.v0);
}
return v_res_3898_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Induction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Acyclic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_UnifyEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_SparseCasesOn(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Induction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Acyclic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_UnifyEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_SparseCasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cases_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Cases_4241171151____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Induction(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Acyclic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_UnifyEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_SparseCasesOn(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Cases(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Induction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Acyclic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_UnifyEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_SparseCasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Cases(builtin);
}
#ifdef __cplusplus
}
#endif
