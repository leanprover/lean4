// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize
// Imports: public import Lean.Meta.Tactic.Grind.Arith.CommRing.RingId import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.Arith.Util import Lean.Meta.Tactic.Grind.Arith.CommRing.Reify import Lean.Meta.Tactic.Grind.Arith.CommRing.DenoteExpr import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util import Lean.Meta.Sym.Arith.Classify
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushNewFactCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_Expr_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_forM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getIntValue_x3f(lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint8_t l_Lean_PersistentHashMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Sym_isNatValue(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_ringExt;
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermSemiringId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommRingId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_sreify_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_ncreify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_ncsreify_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "IntCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "intCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 186, 193, 83, 149, 255, 18, 69)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(190, 203, 124, 26, 63, 107, 241, 61)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__16_value),LEAN_SCALAR_PTR_LITERAL(23, 127, 6, 115, 121, 139, 223, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__18_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__21_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__23_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__22_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__24_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__24_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__25_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__27_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__29_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__30_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__1_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__3_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__4_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__5_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__3_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__4_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to find instance"};
static const lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Ring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNeg"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(100, 233, 103, 154, 53, 22, 86, 139)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Field"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toInv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 152, 64, 108, 234, 163, 46, 107)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Inv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(142, 68, 231, 210, 96, 163, 154, 19)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(142, 68, 231, 210, 96, 163, 154, 19)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(63, 31, 248, 222, 13, 64, 40, 141)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "internal error: type is not a field"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___lam__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(232, 23, 103, 115, 5, 120, 143, 98)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__18_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(103, 49, 23, 61, 125, 46, 165, 129)}};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CommRing"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "inv_split"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__1_value),LEAN_SCALAR_PTR_LITERAL(145, 213, 231, 249, 53, 164, 241, 56)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "inv_int_eqC"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__4_value),LEAN_SCALAR_PTR_LITERAL(153, 82, 86, 32, 91, 2, 111, 119)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "inv_zero_eqC"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__6_value),LEAN_SCALAR_PTR_LITERAL(59, 171, 80, 119, 126, 116, 37, 65)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "inv_int_eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__8_value),LEAN_SCALAR_PTR_LITERAL(187, 42, 227, 251, 174, 7, 5, 152)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "inv_zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__10_value),LEAN_SCALAR_PTR_LITERAL(103, 152, 135, 191, 44, 26, 55, 129)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "PowIdentity"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "pow_eq"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value_aux_1),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 166, 196, 137, 32, 118, 33, 172)}};
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value_aux_2),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(235, 179, 238, 185, 247, 4, 37, 103)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ring"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(17, 56, 209, 254, 185, 203, 153, 57)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5_value;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "PowIdentity: pushing x^"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__9 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__9_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " = x for "};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__11 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__11_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNatCastInt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 224, 75, 57, 255, 108, 159, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "intCast_natCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(45, 152, 136, 100, 130, 220, 111, 17)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 189, 244, 99, 68, 50, 19, 202)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 186, 193, 83, 149, 255, 18, 69)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cast"};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__27_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(181, 4, 252, 84, 28, 16, 24, 6)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(84, 97, 73, 37, 143, 22, 233, 204)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___boxed(lean_object**);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "internalize"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(17, 56, 209, 254, 185, 203, 153, 57)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 40, 248, 182, 136, 181, 0, 182)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "]: "};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "semiring ["};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "(non-comm) ring ["};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "(non-comm) semiring ["};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(lean_object* v_e_52_){
_start:
{
lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_53_ = l_Lean_Expr_cleanupAnnotations(v_e_52_);
v___x_54_ = l_Lean_Expr_isApp(v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; 
lean_dec_ref(v___x_53_);
v___x_55_ = lean_box(0);
return v___x_55_;
}
else
{
lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_56_ = l_Lean_Expr_appFnCleanup___redArg(v___x_53_);
lean_dec_ref(v___x_53_);
v___x_57_ = l_Lean_Expr_isApp(v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; 
lean_dec_ref(v___x_56_);
v___x_58_ = lean_box(0);
return v___x_58_;
}
else
{
lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_59_ = l_Lean_Expr_appFnCleanup___redArg(v___x_56_);
lean_dec_ref(v___x_56_);
v___x_60_ = l_Lean_Expr_isApp(v___x_59_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; 
lean_dec_ref(v___x_59_);
v___x_61_ = lean_box(0);
return v___x_61_;
}
else
{
lean_object* v_arg_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v_arg_62_ = lean_ctor_get(v___x_59_, 1);
lean_inc_ref(v_arg_62_);
v___x_63_ = l_Lean_Expr_appFnCleanup___redArg(v___x_59_);
lean_dec_ref(v___x_59_);
v___x_64_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_65_ = l_Lean_Expr_isConstOf(v___x_63_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_67_ = l_Lean_Expr_isConstOf(v___x_63_, v___x_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_68_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_69_ = l_Lean_Expr_isConstOf(v___x_63_, v___x_68_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; uint8_t v___x_71_; 
v___x_70_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
v___x_71_ = l_Lean_Expr_isConstOf(v___x_63_, v___x_70_);
if (v___x_71_ == 0)
{
uint8_t v___x_72_; 
lean_dec_ref(v_arg_62_);
v___x_72_ = l_Lean_Expr_isApp(v___x_63_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; 
lean_dec_ref(v___x_63_);
v___x_73_ = lean_box(0);
return v___x_73_;
}
else
{
lean_object* v___x_74_; uint8_t v___x_75_; 
v___x_74_ = l_Lean_Expr_appFnCleanup___redArg(v___x_63_);
v___x_75_ = l_Lean_Expr_isApp(v___x_74_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; 
lean_dec_ref(v___x_74_);
lean_dec_ref(v___x_63_);
v___x_76_ = lean_box(0);
return v___x_76_;
}
else
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = l_Lean_Expr_appFnCleanup___redArg(v___x_74_);
v___x_78_ = l_Lean_Expr_isApp(v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; 
lean_dec_ref(v___x_77_);
lean_dec_ref(v___x_74_);
lean_dec_ref(v___x_63_);
v___x_79_ = lean_box(0);
return v___x_79_;
}
else
{
lean_object* v_arg_80_; lean_object* v_arg_81_; lean_object* v_arg_82_; lean_object* v___x_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v_arg_80_ = lean_ctor_get(v___x_63_, 1);
lean_inc_ref(v_arg_80_);
lean_dec_ref(v___x_63_);
v_arg_81_ = lean_ctor_get(v___x_74_, 1);
lean_inc_ref(v_arg_81_);
lean_dec_ref(v___x_74_);
v_arg_82_ = lean_ctor_get(v___x_77_, 1);
lean_inc_ref(v_arg_82_);
v___x_83_ = l_Lean_Expr_appFnCleanup___redArg(v___x_77_);
lean_dec_ref(v___x_77_);
v___x_84_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__14));
v___x_85_ = l_Lean_Expr_isConstOf(v___x_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__17));
v___x_87_ = l_Lean_Expr_isConstOf(v___x_83_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; uint8_t v___x_89_; 
v___x_88_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20));
v___x_89_ = l_Lean_Expr_isConstOf(v___x_83_, v___x_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_90_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__23));
v___x_91_ = l_Lean_Expr_isConstOf(v___x_83_, v___x_90_);
if (v___x_91_ == 0)
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__26));
v___x_93_ = l_Lean_Expr_isConstOf(v___x_83_, v___x_92_);
lean_dec_ref(v___x_83_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; 
lean_dec_ref(v_arg_82_);
lean_dec_ref(v_arg_81_);
lean_dec_ref(v_arg_80_);
v___x_94_ = lean_box(0);
return v___x_94_;
}
else
{
lean_object* v___x_95_; 
v___x_95_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_82_, v_arg_81_, v_arg_80_);
lean_dec_ref(v_arg_80_);
lean_dec_ref(v_arg_81_);
return v___x_95_;
}
}
else
{
lean_object* v___x_96_; 
lean_dec_ref(v___x_83_);
v___x_96_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_82_, v_arg_81_, v_arg_80_);
lean_dec_ref(v_arg_80_);
lean_dec_ref(v_arg_81_);
return v___x_96_;
}
}
else
{
lean_object* v___x_97_; 
lean_dec_ref(v___x_83_);
v___x_97_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_82_, v_arg_81_, v_arg_80_);
lean_dec_ref(v_arg_80_);
lean_dec_ref(v_arg_81_);
return v___x_97_;
}
}
else
{
lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
lean_dec_ref(v___x_83_);
v___x_98_ = l_Lean_Expr_cleanupAnnotations(v_arg_82_);
lean_dec_ref(v_arg_82_);
v___x_99_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28));
v___x_100_ = l_Lean_Expr_isConstOf(v___x_98_, v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__30));
v___x_102_ = l_Lean_Expr_isConstOf(v___x_98_, v___x_101_);
lean_dec_ref(v___x_98_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; 
lean_dec_ref(v_arg_81_);
lean_dec_ref(v_arg_80_);
v___x_103_ = lean_box(0);
return v___x_103_;
}
else
{
lean_object* v___x_104_; 
lean_inc_ref(v_arg_81_);
v___x_104_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_81_, v_arg_81_, v_arg_80_);
lean_dec_ref(v_arg_80_);
lean_dec_ref(v_arg_81_);
return v___x_104_;
}
}
else
{
lean_object* v___x_105_; 
lean_dec_ref(v___x_98_);
lean_inc_ref(v_arg_81_);
v___x_105_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_81_, v_arg_81_, v_arg_80_);
lean_dec_ref(v_arg_80_);
lean_dec_ref(v_arg_81_);
return v___x_105_;
}
}
}
else
{
lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
lean_dec_ref(v___x_83_);
v___x_106_ = l_Lean_Expr_cleanupAnnotations(v_arg_81_);
lean_dec_ref(v_arg_81_);
v___x_107_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__30));
v___x_108_ = l_Lean_Expr_isConstOf(v___x_106_, v___x_107_);
lean_dec_ref(v___x_106_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; 
lean_dec_ref(v_arg_82_);
lean_dec_ref(v_arg_80_);
v___x_109_ = lean_box(0);
return v___x_109_;
}
else
{
lean_object* v___x_110_; 
lean_inc_ref(v_arg_82_);
v___x_110_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_82_, v_arg_82_, v_arg_80_);
lean_dec_ref(v_arg_80_);
lean_dec_ref(v_arg_82_);
return v___x_110_;
}
}
}
}
}
}
else
{
lean_object* v___x_111_; 
lean_dec_ref(v___x_63_);
v___x_111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_111_, 0, v_arg_62_);
return v___x_111_;
}
}
else
{
lean_object* v___x_112_; 
lean_dec_ref(v___x_63_);
v___x_112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_112_, 0, v_arg_62_);
return v___x_112_;
}
}
else
{
lean_object* v___x_113_; 
lean_dec_ref(v___x_63_);
v___x_113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_113_, 0, v_arg_62_);
return v___x_113_;
}
}
else
{
lean_object* v___x_114_; 
lean_dec_ref(v___x_63_);
v___x_114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_114_, 0, v_arg_62_);
return v___x_114_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___boxed(lean_object* v_e_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(v_e_115_);
lean_dec_ref(v_e_115_);
return v_res_116_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent(lean_object* v_parent_x3f_127_){
_start:
{
if (lean_obj_tag(v_parent_x3f_127_) == 1)
{
lean_object* v_val_128_; lean_object* v___x_129_; 
v_val_128_ = lean_ctor_get(v_parent_x3f_127_, 0);
v___x_129_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(v_val_128_);
if (!lean_is_scalar(v___x_129_))
{
uint8_t v___x_148_; 
lean_dec_ref_known(v___x_129_, 1);
v___x_148_ = 1;
return v___x_148_;
}
else
{
uint8_t v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_130_ = 0;
v___x_131_ = l_Lean_Expr_cleanupAnnotations(v_val_128_);
v___x_132_ = l_Lean_Expr_isApp(v___x_131_);
if (v___x_132_ == 0)
{
lean_dec_ref(v___x_131_);
return v___x_130_;
}
else
{
lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_133_ = l_Lean_Expr_appFnCleanup___redArg(v___x_131_);
lean_dec_ref(v___x_131_);
v___x_134_ = l_Lean_Expr_isApp(v___x_133_);
if (v___x_134_ == 0)
{
lean_dec_ref(v___x_133_);
return v___x_130_;
}
else
{
lean_object* v___x_135_; uint8_t v___x_136_; 
v___x_135_ = l_Lean_Expr_appFnCleanup___redArg(v___x_133_);
lean_dec_ref(v___x_133_);
v___x_136_ = l_Lean_Expr_isApp(v___x_135_);
if (v___x_136_ == 0)
{
lean_dec_ref(v___x_135_);
return v___x_130_;
}
else
{
lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = l_Lean_Expr_appFnCleanup___redArg(v___x_135_);
lean_dec_ref(v___x_135_);
v___x_138_ = l_Lean_Expr_isApp(v___x_137_);
if (v___x_138_ == 0)
{
lean_dec_ref(v___x_137_);
return v___x_130_;
}
else
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = l_Lean_Expr_appFnCleanup___redArg(v___x_137_);
lean_dec_ref(v___x_137_);
v___x_140_ = l_Lean_Expr_isApp(v___x_139_);
if (v___x_140_ == 0)
{
lean_dec_ref(v___x_139_);
return v___x_130_;
}
else
{
lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_141_ = l_Lean_Expr_appFnCleanup___redArg(v___x_139_);
lean_dec_ref(v___x_139_);
v___x_142_ = l_Lean_Expr_isApp(v___x_141_);
if (v___x_142_ == 0)
{
lean_dec_ref(v___x_141_);
return v___x_130_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_143_ = l_Lean_Expr_appFnCleanup___redArg(v___x_141_);
lean_dec_ref(v___x_141_);
v___x_144_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__2));
v___x_145_ = l_Lean_Expr_isConstOf(v___x_143_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_146_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___closed__5));
v___x_147_ = l_Lean_Expr_isConstOf(v___x_143_, v___x_146_);
lean_dec_ref(v___x_143_);
if (v___x_147_ == 0)
{
return v___x_130_;
}
else
{
return v___x_142_;
}
}
else
{
lean_dec_ref(v___x_143_);
return v___x_142_;
}
}
}
}
}
}
}
}
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent___boxed(lean_object* v_parent_x3f_150_){
_start:
{
uint8_t v_res_151_; lean_object* v_r_152_; 
v_res_151_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent(v_parent_x3f_150_);
lean_dec(v_parent_x3f_150_);
v_r_152_ = lean_box(v_res_151_);
return v_r_152_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(lean_object* v_parent_x3f_163_){
_start:
{
if (lean_obj_tag(v_parent_x3f_163_) == 1)
{
lean_object* v_val_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v_val_164_ = lean_ctor_get(v_parent_x3f_163_, 0);
v___x_165_ = l_Lean_Expr_cleanupAnnotations(v_val_164_);
v___x_166_ = l_Lean_Expr_isApp(v___x_165_);
if (v___x_166_ == 0)
{
lean_dec_ref(v___x_165_);
return v___x_166_;
}
else
{
lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_167_ = l_Lean_Expr_appFnCleanup___redArg(v___x_165_);
lean_dec_ref(v___x_165_);
v___x_168_ = l_Lean_Expr_isApp(v___x_167_);
if (v___x_168_ == 0)
{
lean_dec_ref(v___x_167_);
return v___x_168_;
}
else
{
lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_169_ = l_Lean_Expr_appFnCleanup___redArg(v___x_167_);
lean_dec_ref(v___x_167_);
v___x_170_ = l_Lean_Expr_isApp(v___x_169_);
if (v___x_170_ == 0)
{
lean_dec_ref(v___x_169_);
return v___x_170_;
}
else
{
lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_171_ = l_Lean_Expr_appFnCleanup___redArg(v___x_169_);
lean_dec_ref(v___x_169_);
v___x_172_ = l_Lean_Expr_isApp(v___x_171_);
if (v___x_172_ == 0)
{
lean_dec_ref(v___x_171_);
return v___x_172_;
}
else
{
lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_173_ = l_Lean_Expr_appFnCleanup___redArg(v___x_171_);
lean_dec_ref(v___x_171_);
v___x_174_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2));
v___x_175_ = l_Lean_Expr_isConstOf(v___x_173_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5));
v___x_177_ = l_Lean_Expr_isConstOf(v___x_173_, v___x_176_);
lean_dec_ref(v___x_173_);
return v___x_177_;
}
else
{
lean_dec_ref(v___x_173_);
return v___x_175_;
}
}
}
}
}
}
else
{
uint8_t v___x_178_; 
v___x_178_ = 0;
return v___x_178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___boxed(lean_object* v_parent_x3f_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(v_parent_x3f_179_);
lean_dec(v_parent_x3f_179_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__1(lean_object* v_a_182_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = lean_nat_to_int(v_a_182_);
return v___x_183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msgData_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v___x_190_; lean_object* v_env_191_; uint8_t v___x_192_; lean_object* v_env_193_; lean_object* v___x_194_; lean_object* v_toCold_195_; lean_object* v_mctx_196_; lean_object* v_lctx_197_; lean_object* v_options_198_; lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v_tag_201_; 
v___x_190_ = lean_st_ref_get(v___y_188_);
v_env_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc_ref(v_env_191_);
lean_dec(v___x_190_);
v___x_192_ = 0;
v_env_193_ = l_Lean_Environment_setRecordingDeps(v_env_191_, v___x_192_);
v___x_194_ = lean_st_ref_get(v___y_186_);
v_toCold_195_ = lean_ctor_get(v___y_187_, 0);
v_mctx_196_ = lean_ctor_get(v___x_194_, 0);
lean_inc_ref(v_mctx_196_);
lean_dec(v___x_194_);
v_lctx_197_ = lean_ctor_get(v___y_185_, 2);
v_options_198_ = lean_ctor_get(v_toCold_195_, 2);
lean_inc_ref(v_options_198_);
lean_inc_ref(v_lctx_197_);
v___x_199_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_199_, 0, v_env_193_);
lean_ctor_set(v___x_199_, 1, v_mctx_196_);
lean_ctor_set(v___x_199_, 2, v_lctx_197_);
lean_ctor_set(v___x_199_, 3, v_options_198_);
v___x_200_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v_msgData_184_);
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_201_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msgData_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msgData_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
return v_res_208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_msg_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_ref_215_; lean_object* v___y_216_; uint8_t v___y_217_; lean_object* v___x_218_; uint8_t v_tag_219_; 
v_ref_215_ = lean_ctor_get(v___y_212_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
lean_inc(v_ref_215_);
v___x_218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_218_, 0, v_ref_215_);
lean_ctor_set(v___x_218_, 1, v___y_216_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___x_218_, v_tag_219_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msg_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
lean_object* v_res_226_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_msg_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_);
v_res_226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_226_, 0, _res.v0);
}
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
return v_res_226_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0));
v___x_229_ = l_Lean_stringToMessageData(v___x_228_);
return v___x_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_type_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v___y_243_; uint8_t v___y_244_; 
lean_inc_ref(v_type_230_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_230_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
if (v___y_244_ == 0)
{
if (lean_obj_tag(v___y_243_) == 1)
{
lean_object* v_val_245_; uint8_t v_tag_246_; 
lean_dec_ref(v_type_230_);
v_val_245_ = lean_ctor_get(v___y_243_, 0);
lean_inc(v_val_245_);
lean_dec_ref_known(v___y_243_, 1);
v_tag_246_ = 0;
struct lean_results_1 _res = {v_val_245_, v_tag_246_};
return _res;
}
else
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
lean_dec(v___y_243_);
v___x_247_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1);
v___x_248_ = l_Lean_indentExpr(v_type_230_);
v___x_249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_249_, 0, v___x_247_);
lean_ctor_set(v___x_249_, 1, v___x_248_);
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v___x_249_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
}
}
else
{
uint8_t v_tag_252_; 
lean_dec_ref(v_type_230_);
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_243_, v_tag_252_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_type_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v_type_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
lean_dec(v___y_256_);
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(lean_object* v_type_267_, lean_object* v_u_268_, lean_object* v_instDeclName_269_, lean_object* v_declName_270_, lean_object* v_expectedInst_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___y_288_; uint8_t v___y_289_; 
v___x_284_ = lean_box(0);
v___x_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_285_, 0, v_u_268_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
lean_inc_ref(v___x_285_);
v___x_286_ = l_Lean_mkConst(v_instDeclName_269_, v___x_285_);
lean_inc_ref(v_type_267_);
v___x_287_ = l_Lean_Expr_app___override(v___x_286_, v_type_267_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v___x_287_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_object* v___y_290_; uint8_t v___y_291_; 
lean_inc(v___y_288_);
lean_inc(v_declName_270_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_270_, v___y_288_, v_expectedInst_271_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v___y_290_ = _res.v0;
v___y_291_ = _res.v1;
}
if (v___y_291_ == 0)
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
lean_dec(v___y_290_);
v___x_292_ = l_Lean_mkConst(v_declName_270_, v___x_285_);
v___x_293_ = l_Lean_mkAppB(v___x_292_, v_type_267_, v___y_288_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_293_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_294_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
}
else
{
struct lean_results_1 _res = {v___y_294_, v___y_295_};
return _res;
}
}
else
{
uint8_t v_tag_298_; 
lean_dec(v___y_288_);
lean_dec_ref_known(v___x_285_, 2);
lean_dec(v_declName_270_);
lean_dec_ref(v_type_267_);
v_tag_298_ = 1;
struct lean_results_1 _res = {v___y_290_, v_tag_298_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_285_, 2);
lean_dec_ref(v_expectedInst_271_);
lean_dec(v_declName_270_);
lean_dec_ref(v_type_267_);
struct lean_results_1 _res = {v___y_288_, v___y_289_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_type_299_ = _args[0];
lean_object* v_u_300_ = _args[1];
lean_object* v_instDeclName_301_ = _args[2];
lean_object* v_declName_302_ = _args[3];
lean_object* v_expectedInst_303_ = _args[4];
lean_object* v___y_304_ = _args[5];
lean_object* v___y_305_ = _args[6];
lean_object* v___y_306_ = _args[7];
lean_object* v___y_307_ = _args[8];
lean_object* v___y_308_ = _args[9];
lean_object* v___y_309_ = _args[10];
lean_object* v___y_310_ = _args[11];
lean_object* v___y_311_ = _args[12];
lean_object* v___y_312_ = _args[13];
lean_object* v___y_313_ = _args[14];
lean_object* v___y_314_ = _args[15];
lean_object* v___y_315_ = _args[16];
_start:
{
lean_object* v_res_316_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_299_, v_u_300_, v_instDeclName_301_, v_declName_302_, v_expectedInst_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_);
v_res_316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_316_, 0, _res.v0);
}
lean_dec(v___y_314_);
lean_dec_ref(v___y_313_);
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0(lean_object* v_a_317_, lean_object* v_s_318_){
_start:
{
lean_object* v_toRing_319_; lean_object* v_invFn_x3f_320_; lean_object* v_divFn_x3f_321_; lean_object* v_zpowFn_x3f_322_; lean_object* v_semiringId_x3f_323_; lean_object* v_commSemiringInst_324_; lean_object* v_commRingInst_325_; lean_object* v_noZeroDivInst_x3f_326_; lean_object* v_fieldInst_x3f_327_; lean_object* v_powIdentityInst_x3f_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_360_; 
v_toRing_319_ = lean_ctor_get(v_s_318_, 0);
v_invFn_x3f_320_ = lean_ctor_get(v_s_318_, 1);
v_divFn_x3f_321_ = lean_ctor_get(v_s_318_, 2);
v_zpowFn_x3f_322_ = lean_ctor_get(v_s_318_, 3);
v_semiringId_x3f_323_ = lean_ctor_get(v_s_318_, 4);
v_commSemiringInst_324_ = lean_ctor_get(v_s_318_, 5);
v_commRingInst_325_ = lean_ctor_get(v_s_318_, 6);
v_noZeroDivInst_x3f_326_ = lean_ctor_get(v_s_318_, 7);
v_fieldInst_x3f_327_ = lean_ctor_get(v_s_318_, 8);
v_powIdentityInst_x3f_328_ = lean_ctor_get(v_s_318_, 9);
v_isSharedCheck_360_ = !lean_is_exclusive(v_s_318_);
if (v_isSharedCheck_360_ == 0)
{
v___x_330_ = v_s_318_;
v_isShared_331_ = v_isSharedCheck_360_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_powIdentityInst_x3f_328_);
lean_inc(v_fieldInst_x3f_327_);
lean_inc(v_noZeroDivInst_x3f_326_);
lean_inc(v_commRingInst_325_);
lean_inc(v_commSemiringInst_324_);
lean_inc(v_semiringId_x3f_323_);
lean_inc(v_zpowFn_x3f_322_);
lean_inc(v_divFn_x3f_321_);
lean_inc(v_invFn_x3f_320_);
lean_inc(v_toRing_319_);
lean_dec(v_s_318_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_360_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v_id_332_; lean_object* v_type_333_; lean_object* v_u_334_; lean_object* v_ringInst_335_; lean_object* v_semiringInst_336_; lean_object* v_charInst_x3f_337_; uint8_t v_symbolicChar_338_; lean_object* v_addFn_x3f_339_; lean_object* v_mulFn_x3f_340_; lean_object* v_subFn_x3f_341_; lean_object* v_powFn_x3f_342_; lean_object* v_intCastFn_x3f_343_; lean_object* v_natCastFn_x3f_344_; lean_object* v_natSMulFn_x3f_345_; lean_object* v_intSMulFn_x3f_346_; lean_object* v_one_x3f_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_358_; 
v_id_332_ = lean_ctor_get(v_toRing_319_, 0);
v_type_333_ = lean_ctor_get(v_toRing_319_, 1);
v_u_334_ = lean_ctor_get(v_toRing_319_, 2);
v_ringInst_335_ = lean_ctor_get(v_toRing_319_, 3);
v_semiringInst_336_ = lean_ctor_get(v_toRing_319_, 4);
v_charInst_x3f_337_ = lean_ctor_get(v_toRing_319_, 5);
v_symbolicChar_338_ = lean_ctor_get_uint8(v_toRing_319_, sizeof(void*)*16);
v_addFn_x3f_339_ = lean_ctor_get(v_toRing_319_, 6);
v_mulFn_x3f_340_ = lean_ctor_get(v_toRing_319_, 7);
v_subFn_x3f_341_ = lean_ctor_get(v_toRing_319_, 8);
v_powFn_x3f_342_ = lean_ctor_get(v_toRing_319_, 10);
v_intCastFn_x3f_343_ = lean_ctor_get(v_toRing_319_, 11);
v_natCastFn_x3f_344_ = lean_ctor_get(v_toRing_319_, 12);
v_natSMulFn_x3f_345_ = lean_ctor_get(v_toRing_319_, 13);
v_intSMulFn_x3f_346_ = lean_ctor_get(v_toRing_319_, 14);
v_one_x3f_347_ = lean_ctor_get(v_toRing_319_, 15);
v_isSharedCheck_358_ = !lean_is_exclusive(v_toRing_319_);
if (v_isSharedCheck_358_ == 0)
{
lean_object* v_unused_359_; 
v_unused_359_ = lean_ctor_get(v_toRing_319_, 9);
lean_dec(v_unused_359_);
v___x_349_ = v_toRing_319_;
v_isShared_350_ = v_isSharedCheck_358_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_one_x3f_347_);
lean_inc(v_intSMulFn_x3f_346_);
lean_inc(v_natSMulFn_x3f_345_);
lean_inc(v_natCastFn_x3f_344_);
lean_inc(v_intCastFn_x3f_343_);
lean_inc(v_powFn_x3f_342_);
lean_inc(v_subFn_x3f_341_);
lean_inc(v_mulFn_x3f_340_);
lean_inc(v_addFn_x3f_339_);
lean_inc(v_charInst_x3f_337_);
lean_inc(v_semiringInst_336_);
lean_inc(v_ringInst_335_);
lean_inc(v_u_334_);
lean_inc(v_type_333_);
lean_inc(v_id_332_);
lean_dec(v_toRing_319_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_358_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_351_, 0, v_a_317_);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 9, v___x_351_);
v___x_353_ = v___x_349_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_id_332_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_type_333_);
lean_ctor_set(v_reuseFailAlloc_357_, 2, v_u_334_);
lean_ctor_set(v_reuseFailAlloc_357_, 3, v_ringInst_335_);
lean_ctor_set(v_reuseFailAlloc_357_, 4, v_semiringInst_336_);
lean_ctor_set(v_reuseFailAlloc_357_, 5, v_charInst_x3f_337_);
lean_ctor_set(v_reuseFailAlloc_357_, 6, v_addFn_x3f_339_);
lean_ctor_set(v_reuseFailAlloc_357_, 7, v_mulFn_x3f_340_);
lean_ctor_set(v_reuseFailAlloc_357_, 8, v_subFn_x3f_341_);
lean_ctor_set(v_reuseFailAlloc_357_, 9, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_357_, 10, v_powFn_x3f_342_);
lean_ctor_set(v_reuseFailAlloc_357_, 11, v_intCastFn_x3f_343_);
lean_ctor_set(v_reuseFailAlloc_357_, 12, v_natCastFn_x3f_344_);
lean_ctor_set(v_reuseFailAlloc_357_, 13, v_natSMulFn_x3f_345_);
lean_ctor_set(v_reuseFailAlloc_357_, 14, v_intSMulFn_x3f_346_);
lean_ctor_set(v_reuseFailAlloc_357_, 15, v_one_x3f_347_);
lean_ctor_set_uint8(v_reuseFailAlloc_357_, sizeof(void*)*16, v_symbolicChar_338_);
v___x_353_ = v_reuseFailAlloc_357_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_355_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 0, v___x_353_);
v___x_355_ = v___x_330_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_invFn_x3f_320_);
lean_ctor_set(v_reuseFailAlloc_356_, 2, v_divFn_x3f_321_);
lean_ctor_set(v_reuseFailAlloc_356_, 3, v_zpowFn_x3f_322_);
lean_ctor_set(v_reuseFailAlloc_356_, 4, v_semiringId_x3f_323_);
lean_ctor_set(v_reuseFailAlloc_356_, 5, v_commSemiringInst_324_);
lean_ctor_set(v_reuseFailAlloc_356_, 6, v_commRingInst_325_);
lean_ctor_set(v_reuseFailAlloc_356_, 7, v_noZeroDivInst_x3f_326_);
lean_ctor_set(v_reuseFailAlloc_356_, 8, v_fieldInst_x3f_327_);
lean_ctor_set(v_reuseFailAlloc_356_, 9, v_powIdentityInst_x3f_328_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
return v___x_355_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___y_384_; uint8_t v___y_385_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v___y_384_ = _res.v0;
v___y_385_ = _res.v1;
}
if (v___y_385_ == 0)
{
lean_object* v_toRing_386_; lean_object* v_negFn_x3f_387_; 
v_toRing_386_ = lean_ctor_get(v___y_384_, 0);
lean_inc_ref(v_toRing_386_);
lean_dec(v___y_384_);
v_negFn_x3f_387_ = lean_ctor_get(v_toRing_386_, 9);
if (lean_obj_tag(v_negFn_x3f_387_) == 1)
{
lean_object* v_val_388_; uint8_t v_tag_389_; 
lean_inc_ref(v_negFn_x3f_387_);
lean_dec_ref(v_toRing_386_);
v_val_388_ = lean_ctor_get(v_negFn_x3f_387_, 0);
lean_inc(v_val_388_);
lean_dec_ref_known(v_negFn_x3f_387_, 1);
v_tag_389_ = 0;
struct lean_results_1 _res = {v_val_388_, v_tag_389_};
return _res;
}
else
{
lean_object* v_type_390_; lean_object* v_u_391_; lean_object* v_ringInst_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v_expectedInst_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___y_400_; uint8_t v___y_401_; 
v_type_390_ = lean_ctor_get(v_toRing_386_, 1);
lean_inc_ref_n(v_type_390_, 2);
v_u_391_ = lean_ctor_get(v_toRing_386_, 2);
lean_inc_n(v_u_391_, 2);
v_ringInst_392_ = lean_ctor_get(v_toRing_386_, 3);
lean_inc_ref(v_ringInst_392_);
lean_dec_ref(v_toRing_386_);
v___x_393_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4));
v___x_394_ = lean_box(0);
v___x_395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_395_, 0, v_u_391_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = l_Lean_mkConst(v___x_393_, v___x_395_);
v_expectedInst_397_ = l_Lean_mkAppB(v___x_396_, v_type_390_, v_ringInst_392_);
v___x_398_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__5));
v___x_399_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_390_, v_u_391_, v___x_398_, v___x_399_, v_expectedInst_397_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
lean_object* v___f_402_; lean_object* v___y_403_; uint8_t v___y_404_; 
lean_inc(v___y_400_);
v___f_402_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0), 2, 1);
lean_closure_set(v___f_402_, 0, v___y_400_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_402_, v___y_372_, v___y_378_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
uint8_t v_tag_405_; 
lean_dec(v___y_403_);
v_tag_405_ = 0;
struct lean_results_1 _res = {v___y_400_, v_tag_405_};
return _res;
}
else
{
uint8_t v_tag_406_; 
lean_dec(v___y_400_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_406_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_400_, v___y_401_};
return _res;
}
}
}
else
{
uint8_t v_tag_407_; 
v_tag_407_ = 1;
struct lean_results_1 _res = {v___y_384_, v_tag_407_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___boxed(lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
return v_res_420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(lean_object* v_inst_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_){
_start:
{
lean_object* v___y_434_; uint8_t v___y_435_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
if (v___y_435_ == 0)
{
lean_object* v___x_436_; size_t v___x_437_; size_t v___x_438_; uint8_t v___x_439_; uint8_t v_tag_440_; lean_object* v___x_441_; 
v___x_436_ = l_Lean_Expr_appArg_x21(v___y_434_);
lean_dec(v___y_434_);
v___x_437_ = lean_ptr_addr(v___x_436_);
lean_dec_ref(v___x_436_);
v___x_438_ = lean_ptr_addr(v_inst_421_);
v___x_439_ = lean_usize_dec_eq(v___x_437_, v___x_438_);
v_tag_440_ = 0;
v___x_441_ = lean_box(v___x_439_);
struct lean_results_1 _res = {v___x_441_, v_tag_440_};
return _res;
}
else
{
uint8_t v_tag_442_; 
v_tag_442_ = 1;
struct lean_results_1 _res = {v___y_434_, v_tag_442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0___boxed(lean_object* v_inst_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v_res_456_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(v_inst_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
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
lean_dec(v___y_446_);
lean_dec(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec_ref(v_inst_443_);
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(lean_object* v_e_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
lean_object* v___y_476_; uint8_t v___y_477_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_457_, v_a_466_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = l_Lean_Expr_cleanupAnnotations(v___y_476_);
lean_dec(v___y_476_);
v___x_479_ = l_Lean_Expr_isApp(v___x_478_);
if (v___x_479_ == 0)
{
lean_dec_ref(v___x_478_);
goto v___jp_470_;
}
else
{
lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_480_ = l_Lean_Expr_appFnCleanup___redArg(v___x_478_);
v___x_481_ = l_Lean_Expr_isApp(v___x_480_);
if (v___x_481_ == 0)
{
lean_dec_ref(v___x_480_);
lean_dec_ref(v___x_478_);
goto v___jp_470_;
}
else
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = l_Lean_Expr_appFnCleanup___redArg(v___x_480_);
v___x_483_ = l_Lean_Expr_isApp(v___x_482_);
if (v___x_483_ == 0)
{
lean_dec_ref(v___x_482_);
lean_dec_ref(v___x_480_);
lean_dec_ref(v___x_478_);
goto v___jp_470_;
}
else
{
lean_object* v_arg_484_; lean_object* v___x_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
v_arg_484_ = lean_ctor_get(v___x_480_, 1);
lean_inc_ref(v_arg_484_);
lean_dec_ref(v___x_480_);
v___x_485_ = l_Lean_Expr_appFnCleanup___redArg(v___x_482_);
lean_dec_ref(v___x_482_);
v___x_486_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_487_ = l_Lean_Expr_isConstOf(v___x_485_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; uint8_t v___x_489_; 
v___x_488_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
v___x_489_ = l_Lean_Expr_isConstOf(v___x_485_, v___x_488_);
lean_dec_ref(v___x_485_);
if (v___x_489_ == 0)
{
lean_dec_ref(v_arg_484_);
lean_dec_ref(v___x_478_);
goto v___jp_470_;
}
else
{
lean_object* v_arg_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v_arg_490_ = lean_ctor_get(v___x_478_, 1);
lean_inc_ref(v_arg_490_);
lean_dec_ref(v___x_478_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(v_arg_484_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
lean_dec_ref(v_arg_484_);
if (v___y_492_ == 0)
{
uint8_t v___x_493_; 
v___x_493_ = lean_unbox(v___y_491_);
lean_dec(v___y_491_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; uint8_t v_tag_495_; 
lean_dec_ref(v_arg_490_);
v___x_494_ = lean_box(0);
v_tag_495_ = 0;
struct lean_results_1 _res = {v___x_494_, v_tag_495_};
return _res;
}
else
{
lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_496_ = l_Lean_Expr_cleanupAnnotations(v_arg_490_);
lean_dec_ref(v_arg_490_);
v___x_497_ = l_Lean_Expr_isApp(v___x_496_);
if (v___x_497_ == 0)
{
lean_dec_ref(v___x_496_);
goto v___jp_473_;
}
else
{
lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_498_ = l_Lean_Expr_appFnCleanup___redArg(v___x_496_);
lean_dec_ref(v___x_496_);
v___x_499_ = l_Lean_Expr_isApp(v___x_498_);
if (v___x_499_ == 0)
{
lean_dec_ref(v___x_498_);
goto v___jp_473_;
}
else
{
lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_500_ = l_Lean_Expr_appFnCleanup___redArg(v___x_498_);
v___x_501_ = l_Lean_Expr_isApp(v___x_500_);
if (v___x_501_ == 0)
{
lean_dec_ref(v___x_500_);
lean_dec_ref(v___x_498_);
goto v___jp_473_;
}
else
{
lean_object* v___x_502_; uint8_t v___x_503_; 
v___x_502_ = l_Lean_Expr_appFnCleanup___redArg(v___x_500_);
lean_dec_ref(v___x_500_);
v___x_503_ = l_Lean_Expr_isConstOf(v___x_502_, v___x_486_);
lean_dec_ref(v___x_502_);
if (v___x_503_ == 0)
{
lean_dec_ref(v___x_498_);
goto v___jp_473_;
}
else
{
lean_object* v_arg_504_; lean_object* v___y_505_; uint8_t v___y_506_; 
v_arg_504_ = lean_ctor_get(v___x_498_, 1);
lean_inc_ref(v_arg_504_);
lean_dec_ref(v___x_498_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_504_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
lean_dec_ref(v_arg_504_);
if (v___y_506_ == 0)
{
if (lean_obj_tag(v___y_505_) == 1)
{
lean_object* v_val_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_521_; 
v_val_507_ = lean_ctor_get(v___y_505_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___y_505_);
if (v_isSharedCheck_521_ == 0)
{
v___x_509_ = v___y_505_;
v_isShared_510_ = v_isSharedCheck_521_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_val_507_);
lean_dec(v___y_505_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_521_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_511_; uint8_t v___x_512_; 
v___x_511_ = lean_unsigned_to_nat(0u);
v___x_512_ = lean_nat_dec_eq(v_val_507_, v___x_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_513_ = lean_nat_to_int(v_val_507_);
v___x_514_ = lean_int_neg(v___x_513_);
lean_dec(v___x_513_);
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 0, v___x_514_);
v___x_516_ = v___x_509_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_514_);
v___x_516_ = v_reuseFailAlloc_518_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
uint8_t v_tag_517_; 
v_tag_517_ = 0;
struct lean_results_1 _res = {v___x_516_, v_tag_517_};
return _res;
}
}
else
{
lean_object* v___x_519_; uint8_t v_tag_520_; 
lean_del_object(v___x_509_);
lean_dec(v_val_507_);
v___x_519_ = lean_box(0);
v_tag_520_ = 0;
struct lean_results_1 _res = {v___x_519_, v_tag_520_};
return _res;
}
}
}
else
{
lean_object* v___x_522_; uint8_t v_tag_523_; 
lean_dec(v___y_505_);
v___x_522_ = lean_box(0);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
}
else
{
uint8_t v_tag_524_; 
v_tag_524_ = 1;
struct lean_results_1 _res = {v___y_505_, v_tag_524_};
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
uint8_t v_tag_525_; 
lean_dec_ref(v_arg_490_);
v_tag_525_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_525_};
return _res;
}
}
}
else
{
lean_object* v___y_526_; uint8_t v___y_527_; 
lean_dec_ref(v___x_485_);
lean_dec_ref(v___x_478_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_484_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
v___y_526_ = _res.v0;
v___y_527_ = _res.v1;
}
lean_dec_ref(v_arg_484_);
if (v___y_527_ == 0)
{
if (lean_obj_tag(v___y_526_) == 1)
{
lean_object* v_val_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_537_; 
v_val_528_ = lean_ctor_get(v___y_526_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___y_526_);
if (v_isSharedCheck_537_ == 0)
{
v___x_530_ = v___y_526_;
v_isShared_531_ = v_isSharedCheck_537_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_val_528_);
lean_dec(v___y_526_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_537_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_532_; lean_object* v___x_534_; 
v___x_532_ = lean_nat_to_int(v_val_528_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 0, v___x_532_);
v___x_534_ = v___x_530_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_532_);
v___x_534_ = v_reuseFailAlloc_536_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
uint8_t v_tag_535_; 
v_tag_535_ = 0;
struct lean_results_1 _res = {v___x_534_, v_tag_535_};
return _res;
}
}
}
else
{
lean_object* v___x_538_; uint8_t v_tag_539_; 
lean_dec(v___y_526_);
v___x_538_ = lean_box(0);
v_tag_539_ = 0;
struct lean_results_1 _res = {v___x_538_, v_tag_539_};
return _res;
}
}
else
{
uint8_t v_tag_540_; 
v_tag_540_ = 1;
struct lean_results_1 _res = {v___y_526_, v_tag_540_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_541_; 
v_tag_541_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_541_};
return _res;
}
v___jp_470_:
{
lean_object* v___x_471_; uint8_t v_tag_472_; 
v___x_471_ = lean_box(0);
v_tag_472_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_472_};
return _res;
}
v___jp_473_:
{
lean_object* v___x_474_; uint8_t v_tag_475_; 
v___x_474_ = lean_box(0);
v_tag_475_ = 0;
struct lean_results_1 _res = {v___x_474_, v_tag_475_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f___boxed(lean_object* v_e_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(v_e_542_, v_a_543_, v_a_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_a_551_);
lean_dec_ref(v_a_550_);
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_a_546_);
lean_dec(v_a_545_);
lean_dec(v_a_544_);
lean_dec_ref(v_a_543_);
return v_res_555_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_556_, lean_object* v_msg_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_msg_557_, v___y_565_, v___y_566_, v___y_567_, v___y_568_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_572_, lean_object* v_msg_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_){
_start:
{
lean_object* v_res_586_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(v_00_u03b1_572_, v_msg_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_);
v_res_586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_586_, 0, _res.v0);
}
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0(lean_object* v_a_587_, lean_object* v_s_588_){
_start:
{
lean_object* v_toRing_589_; lean_object* v_divFn_x3f_590_; lean_object* v_zpowFn_x3f_591_; lean_object* v_semiringId_x3f_592_; lean_object* v_commSemiringInst_593_; lean_object* v_commRingInst_594_; lean_object* v_noZeroDivInst_x3f_595_; lean_object* v_fieldInst_x3f_596_; lean_object* v_powIdentityInst_x3f_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_605_; 
v_toRing_589_ = lean_ctor_get(v_s_588_, 0);
v_divFn_x3f_590_ = lean_ctor_get(v_s_588_, 2);
v_zpowFn_x3f_591_ = lean_ctor_get(v_s_588_, 3);
v_semiringId_x3f_592_ = lean_ctor_get(v_s_588_, 4);
v_commSemiringInst_593_ = lean_ctor_get(v_s_588_, 5);
v_commRingInst_594_ = lean_ctor_get(v_s_588_, 6);
v_noZeroDivInst_x3f_595_ = lean_ctor_get(v_s_588_, 7);
v_fieldInst_x3f_596_ = lean_ctor_get(v_s_588_, 8);
v_powIdentityInst_x3f_597_ = lean_ctor_get(v_s_588_, 9);
v_isSharedCheck_605_ = !lean_is_exclusive(v_s_588_);
if (v_isSharedCheck_605_ == 0)
{
lean_object* v_unused_606_; 
v_unused_606_ = lean_ctor_get(v_s_588_, 1);
lean_dec(v_unused_606_);
v___x_599_ = v_s_588_;
v_isShared_600_ = v_isSharedCheck_605_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_powIdentityInst_x3f_597_);
lean_inc(v_fieldInst_x3f_596_);
lean_inc(v_noZeroDivInst_x3f_595_);
lean_inc(v_commRingInst_594_);
lean_inc(v_commSemiringInst_593_);
lean_inc(v_semiringId_x3f_592_);
lean_inc(v_zpowFn_x3f_591_);
lean_inc(v_divFn_x3f_590_);
lean_inc(v_toRing_589_);
lean_dec(v_s_588_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_605_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; lean_object* v___x_603_; 
v___x_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_601_, 0, v_a_587_);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 1, v___x_601_);
v___x_603_ = v___x_599_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v_toRing_589_);
lean_ctor_set(v_reuseFailAlloc_604_, 1, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_604_, 2, v_divFn_x3f_590_);
lean_ctor_set(v_reuseFailAlloc_604_, 3, v_zpowFn_x3f_591_);
lean_ctor_set(v_reuseFailAlloc_604_, 4, v_semiringId_x3f_592_);
lean_ctor_set(v_reuseFailAlloc_604_, 5, v_commSemiringInst_593_);
lean_ctor_set(v_reuseFailAlloc_604_, 6, v_commRingInst_594_);
lean_ctor_set(v_reuseFailAlloc_604_, 7, v_noZeroDivInst_x3f_595_);
lean_ctor_set(v_reuseFailAlloc_604_, 8, v_fieldInst_x3f_596_);
lean_ctor_set(v_reuseFailAlloc_604_, 9, v_powIdentityInst_x3f_597_);
v___x_603_ = v_reuseFailAlloc_604_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
return v___x_603_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8(void){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_622_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__7));
v___x_623_ = l_Lean_stringToMessageData(v___x_622_);
return v___x_623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_){
_start:
{
lean_object* v___y_636_; uint8_t v___y_637_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
lean_object* v_fieldInst_x3f_638_; 
v_fieldInst_x3f_638_ = lean_ctor_get(v___y_636_, 8);
if (lean_obj_tag(v_fieldInst_x3f_638_) == 1)
{
lean_object* v_invFn_x3f_639_; 
lean_inc_ref(v_fieldInst_x3f_638_);
v_invFn_x3f_639_ = lean_ctor_get(v___y_636_, 1);
if (lean_obj_tag(v_invFn_x3f_639_) == 1)
{
lean_object* v_val_640_; uint8_t v_tag_641_; 
lean_inc_ref(v_invFn_x3f_639_);
lean_dec_ref_known(v_fieldInst_x3f_638_, 1);
lean_dec(v___y_636_);
v_val_640_ = lean_ctor_get(v_invFn_x3f_639_, 0);
lean_inc(v_val_640_);
lean_dec_ref_known(v_invFn_x3f_639_, 1);
v_tag_641_ = 0;
struct lean_results_1 _res = {v_val_640_, v_tag_641_};
return _res;
}
else
{
lean_object* v_toRing_642_; lean_object* v_val_643_; lean_object* v_type_644_; lean_object* v_u_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v_expectedInst_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
v_toRing_642_ = lean_ctor_get(v___y_636_, 0);
lean_inc_ref(v_toRing_642_);
lean_dec(v___y_636_);
v_val_643_ = lean_ctor_get(v_fieldInst_x3f_638_, 0);
lean_inc(v_val_643_);
lean_dec_ref_known(v_fieldInst_x3f_638_, 1);
v_type_644_ = lean_ctor_get(v_toRing_642_, 1);
lean_inc_ref_n(v_type_644_, 2);
v_u_645_ = lean_ctor_get(v_toRing_642_, 2);
lean_inc_n(v_u_645_, 2);
lean_dec_ref(v_toRing_642_);
v___x_646_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2));
v___x_647_ = lean_box(0);
v___x_648_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_648_, 0, v_u_645_);
lean_ctor_set(v___x_648_, 1, v___x_647_);
v___x_649_ = l_Lean_mkConst(v___x_646_, v___x_648_);
v_expectedInst_650_ = l_Lean_mkAppB(v___x_649_, v_type_644_, v_val_643_);
v___x_651_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__4));
v___x_652_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_644_, v_u_645_, v___x_651_, v___x_652_, v_expectedInst_650_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_object* v___f_655_; lean_object* v___y_656_; uint8_t v___y_657_; 
lean_inc(v___y_653_);
v___f_655_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0), 2, 1);
lean_closure_set(v___f_655_, 0, v___y_653_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_655_, v___y_624_, v___y_630_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
uint8_t v_tag_658_; 
lean_dec(v___y_656_);
v_tag_658_ = 0;
struct lean_results_1 _res = {v___y_653_, v_tag_658_};
return _res;
}
else
{
uint8_t v_tag_659_; 
lean_dec(v___y_653_);
v_tag_659_ = 1;
struct lean_results_1 _res = {v___y_656_, v_tag_659_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_653_, v___y_654_};
return _res;
}
}
}
else
{
lean_object* v_toRing_660_; lean_object* v_type_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v_toRing_660_ = lean_ctor_get(v___y_636_, 0);
lean_inc_ref(v_toRing_660_);
lean_dec(v___y_636_);
v_type_661_ = lean_ctor_get(v_toRing_660_, 1);
lean_inc_ref(v_type_661_);
lean_dec_ref(v_toRing_660_);
v___x_662_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8);
v___x_663_ = l_Lean_indentExpr(v_type_661_);
v___x_664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_662_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v___x_664_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
}
}
else
{
uint8_t v_tag_667_; 
v_tag_667_ = 1;
struct lean_results_1 _res = {v___y_636_, v_tag_667_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___boxed(lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
lean_object* v_res_680_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_);
v_res_680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_680_, 0, _res.v0);
}
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(lean_object* v_inst_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_){
_start:
{
lean_object* v___y_694_; uint8_t v___y_695_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
lean_object* v_fieldInst_x3f_696_; 
v_fieldInst_x3f_696_ = lean_ctor_get(v___y_694_, 8);
lean_inc(v_fieldInst_x3f_696_);
lean_dec(v___y_694_);
if (!lean_is_scalar(v_fieldInst_x3f_696_))
{
lean_object* v___y_700_; uint8_t v___y_701_; 
lean_dec_ref_known(v_fieldInst_x3f_696_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
lean_object* v___x_702_; size_t v___x_703_; size_t v___x_704_; uint8_t v___x_705_; uint8_t v_tag_706_; lean_object* v___x_707_; 
v___x_702_ = l_Lean_Expr_appArg_x21(v___y_700_);
lean_dec(v___y_700_);
v___x_703_ = lean_ptr_addr(v___x_702_);
lean_dec_ref(v___x_702_);
v___x_704_ = lean_ptr_addr(v_inst_681_);
v___x_705_ = lean_usize_dec_eq(v___x_703_, v___x_704_);
v_tag_706_ = 0;
v___x_707_ = lean_box(v___x_705_);
struct lean_results_1 _res = {v___x_707_, v_tag_706_};
return _res;
}
else
{
uint8_t v_tag_708_; 
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_700_, v_tag_708_};
return _res;
}
}
else
{
uint8_t v___x_697_; uint8_t v_tag_698_; lean_object* v___x_699_; 
v___x_697_ = 0;
v_tag_698_ = 0;
v___x_699_ = lean_box(v___x_697_);
struct lean_results_1 _res = {v___x_699_, v_tag_698_};
return _res;
}
}
else
{
uint8_t v_tag_709_; 
v_tag_709_ = 1;
struct lean_results_1 _res = {v___y_694_, v_tag_709_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst___boxed(lean_object* v_inst_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
lean_object* v_res_723_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(v_inst_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_);
v_res_723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_723_, 0, _res.v0);
}
lean_dec(v_a_721_);
lean_dec_ref(v_a_720_);
lean_dec(v_a_719_);
lean_dec_ref(v_a_718_);
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_a_713_);
lean_dec(v_a_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_inst_710_);
return v_res_723_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(lean_object* v_expected_724_, lean_object* v_proof_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___y_734_; uint8_t v___y_735_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_expected_724_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
lean_object* v___y_736_; uint8_t v___y_737_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_734_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v___x_738_; lean_object* v___x_739_; 
lean_inc(v___y_736_);
v___x_738_ = l_Lean_Meta_mkExpectedPropHint(v_proof_725_, v___y_736_);
v___x_739_ = lean_unsigned_to_nat(0u);
return l_Lean_Meta_Grind_pushNewFactCore___redArg(v___y_736_, v___x_738_, v___x_739_, v_a_726_);
}
else
{
uint8_t v_tag_742_; 
lean_dec_ref(v_proof_725_);
v_tag_742_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_742_};
return _res;
}
}
else
{
uint8_t v_tag_743_; 
lean_dec_ref(v_proof_725_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_734_, v_tag_743_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg___boxed(lean_object* v_expected_744_, lean_object* v_proof_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_expected_744_, v_proof_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(lean_object* v_expected_755_, lean_object* v_proof_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_expected_755_, v_proof_756_, v_a_758_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___boxed(lean_object* v_expected_771_, lean_object* v_proof_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_){
_start:
{
lean_object* v_res_785_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(v_expected_771_, v_proof_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_);
v_res_785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_785_, 0, _res.v0);
}
lean_dec(v_a_783_);
lean_dec_ref(v_a_782_);
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_786_, lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
lean_object* v_ks_790_; lean_object* v_vs_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_815_; 
v_ks_790_ = lean_ctor_get(v_x_786_, 0);
v_vs_791_ = lean_ctor_get(v_x_786_, 1);
v_isSharedCheck_815_ = !lean_is_exclusive(v_x_786_);
if (v_isSharedCheck_815_ == 0)
{
v___x_793_ = v_x_786_;
v_isShared_794_ = v_isSharedCheck_815_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_vs_791_);
lean_inc(v_ks_790_);
lean_dec(v_x_786_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_815_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_array_get_size(v_ks_790_);
v___x_796_ = lean_nat_dec_lt(v_x_787_, v___x_795_);
if (v___x_796_ == 0)
{
lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_800_; 
lean_dec(v_x_787_);
v___x_797_ = lean_array_push(v_ks_790_, v_x_788_);
v___x_798_ = lean_array_push(v_vs_791_, v_x_789_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 1, v___x_798_);
lean_ctor_set(v___x_793_, 0, v___x_797_);
v___x_800_ = v___x_793_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___x_798_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
else
{
lean_object* v_k_x27_802_; uint8_t v___x_803_; 
v_k_x27_802_ = lean_array_fget_borrowed(v_ks_790_, v_x_787_);
v___x_803_ = lean_expr_eqv(v_x_788_, v_k_x27_802_);
if (v___x_803_ == 0)
{
lean_object* v___x_805_; 
if (v_isShared_794_ == 0)
{
v___x_805_ = v___x_793_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_ks_790_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_vs_791_);
v___x_805_ = v_reuseFailAlloc_809_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = lean_unsigned_to_nat(1u);
v___x_807_ = lean_nat_add(v_x_787_, v___x_806_);
lean_dec(v_x_787_);
v_x_786_ = v___x_805_;
v_x_787_ = v___x_807_;
goto _start;
}
}
else
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_813_; 
v___x_810_ = lean_array_fset(v_ks_790_, v_x_787_, v_x_788_);
v___x_811_ = lean_array_fset(v_vs_791_, v_x_787_, v_x_789_);
lean_dec(v_x_787_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 1, v___x_811_);
lean_ctor_set(v___x_793_, 0, v___x_810_);
v___x_813_ = v___x_793_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v___x_810_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v___x_811_);
v___x_813_ = v_reuseFailAlloc_814_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
return v___x_813_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(lean_object* v_n_816_, lean_object* v_k_817_, lean_object* v_v_818_){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = lean_unsigned_to_nat(0u);
v___x_820_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(v_n_816_, v___x_819_, v_k_817_, v_v_818_);
return v___x_820_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(lean_object* v_x_822_, size_t v_x_823_, size_t v_x_824_, lean_object* v_x_825_, lean_object* v_x_826_){
_start:
{
if (lean_ptr_tag(v_x_822_) == 0)
{
lean_object* v_es_827_; size_t v___x_828_; size_t v___x_829_; lean_object* v_j_830_; lean_object* v___x_831_; uint8_t v___x_832_; 
v_es_827_ = lean_ctor_get(v_x_822_, 0);
v___x_828_ = ((size_t)31ULL);
v___x_829_ = lean_usize_land(v_x_823_, v___x_828_);
v_j_830_ = lean_usize_to_nat(v___x_829_);
v___x_831_ = lean_array_get_size(v_es_827_);
v___x_832_ = lean_nat_dec_lt(v_j_830_, v___x_831_);
if (v___x_832_ == 0)
{
lean_dec(v_j_830_);
lean_dec(v_x_826_);
lean_dec_ref(v_x_825_);
return v_x_822_;
}
else
{
lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_872_; 
lean_inc_ref(v_es_827_);
v_isSharedCheck_872_ = !lean_is_exclusive(v_x_822_);
if (v_isSharedCheck_872_ == 0)
{
lean_object* v_unused_873_; 
v_unused_873_ = lean_ctor_get(v_x_822_, 0);
lean_dec(v_unused_873_);
v___x_834_ = v_x_822_;
v_isShared_835_ = v_isSharedCheck_872_;
goto v_resetjp_833_;
}
else
{
lean_dec(v_x_822_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_872_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v_xs_836_; lean_object* v_v_837_; lean_object* v___x_838_; lean_object* v_xs_x27_839_; lean_object* v___y_841_; 
v_xs_836_ = lean_ensure_exclusive_array(v_es_827_);
v_v_837_ = lean_array_fget_borrowed(v_xs_836_, v_j_830_);
v___x_838_ = lean_box(0);
v_xs_x27_839_ = lean_array_fset_exclusive_no_dec(v_xs_836_, v_j_830_, v___x_838_);
switch(lean_obj_tag(v_v_837_))
{
case 0:
{
lean_object* v_key_846_; lean_object* v_val_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_857_; 
v_key_846_ = lean_ctor_get(v_v_837_, 0);
v_val_847_ = lean_ctor_get(v_v_837_, 1);
v_isSharedCheck_857_ = !lean_is_exclusive(v_v_837_);
if (v_isSharedCheck_857_ == 0)
{
v___x_849_ = v_v_837_;
v_isShared_850_ = v_isSharedCheck_857_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_val_847_);
lean_inc(v_key_846_);
lean_dec(v_v_837_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_857_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
uint8_t v___x_851_; 
v___x_851_ = lean_expr_eqv(v_x_825_, v_key_846_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; lean_object* v___x_853_; 
lean_del_object(v___x_849_);
v___x_852_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_846_, v_val_847_, v_x_825_, v_x_826_);
v___x_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
v___y_841_ = v___x_853_;
goto v___jp_840_;
}
else
{
lean_object* v___x_855_; 
lean_dec(v_val_847_);
lean_dec(v_key_846_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 1, v_x_826_);
lean_ctor_set(v___x_849_, 0, v_x_825_);
v___x_855_ = v___x_849_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_x_825_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_x_826_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
v___y_841_ = v___x_855_;
goto v___jp_840_;
}
}
}
}
case 1:
{
lean_object* v_node_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_870_; 
v_node_858_ = lean_ctor_get(v_v_837_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v_v_837_);
if (v_isSharedCheck_870_ == 0)
{
v___x_860_ = v_v_837_;
v_isShared_861_ = v_isSharedCheck_870_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_node_858_);
lean_dec(v_v_837_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_870_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
size_t v___x_862_; size_t v___x_863_; size_t v___x_864_; size_t v___x_865_; lean_object* v___x_866_; lean_object* v___x_868_; 
v___x_862_ = ((size_t)5ULL);
v___x_863_ = lean_usize_shift_right(v_x_823_, v___x_862_);
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_add(v_x_824_, v___x_864_);
v___x_866_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_node_858_, v___x_863_, v___x_865_, v_x_825_, v_x_826_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_866_);
v___x_868_ = v___x_860_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_866_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
v___y_841_ = v___x_868_;
goto v___jp_840_;
}
}
}
case 2:
{
lean_object* v___x_871_; 
v___x_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_871_, 0, v_x_825_);
lean_ctor_set(v___x_871_, 1, v_x_826_);
v___y_841_ = v___x_871_;
goto v___jp_840_;
}
default: LEAN_UNREACHABLE();
}
v___jp_840_:
{
lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_842_ = lean_array_fset(v_xs_x27_839_, v_j_830_, v___y_841_);
lean_dec(v_j_830_);
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 0, v___x_842_);
v___x_844_ = v___x_834_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_842_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
}
}
else
{
lean_object* v_ks_874_; lean_object* v_vs_875_; lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_893_; 
v_ks_874_ = lean_ctor_get(v_x_822_, 0);
v_vs_875_ = lean_ctor_get(v_x_822_, 1);
v_isSharedCheck_893_ = !lean_is_exclusive(v_x_822_);
if (v_isSharedCheck_893_ == 0)
{
v___x_877_ = v_x_822_;
v_isShared_878_ = v_isSharedCheck_893_;
goto v_resetjp_876_;
}
else
{
lean_inc(v_vs_875_);
lean_inc(v_ks_874_);
lean_dec(v_x_822_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_893_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_880_; 
if (v_isShared_878_ == 0)
{
v___x_880_ = v___x_877_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_ks_874_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_vs_875_);
v___x_880_ = v_reuseFailAlloc_892_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_object* v_newNode_881_; size_t v___x_882_; uint8_t v___x_883_; 
v_newNode_881_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(v___x_880_, v_x_825_, v_x_826_);
v___x_882_ = ((size_t)7ULL);
v___x_883_ = lean_usize_dec_le(v___x_882_, v_x_824_);
if (v___x_883_ == 0)
{
lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_884_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_881_);
v___x_885_ = lean_unsigned_to_nat(4u);
v___x_886_ = lean_nat_dec_lt(v___x_884_, v___x_885_);
lean_dec(v___x_884_);
if (v___x_886_ == 0)
{
lean_object* v_ks_887_; lean_object* v_vs_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v_ks_887_ = lean_ctor_get(v_newNode_881_, 0);
lean_inc_ref(v_ks_887_);
v_vs_888_ = lean_ctor_get(v_newNode_881_, 1);
lean_inc_ref(v_vs_888_);
lean_dec_ref(v_newNode_881_);
v___x_889_ = lean_unsigned_to_nat(0u);
v___x_890_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0);
v___x_891_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_x_824_, v_ks_887_, v_vs_888_, v___x_889_, v___x_890_);
lean_dec_ref(v_vs_888_);
lean_dec_ref(v_ks_887_);
return v___x_891_;
}
else
{
return v_newNode_881_;
}
}
else
{
return v_newNode_881_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(size_t v_depth_894_, lean_object* v_keys_895_, lean_object* v_vals_896_, lean_object* v_i_897_, lean_object* v_entries_898_){
_start:
{
lean_object* v___x_899_; uint8_t v___x_900_; 
v___x_899_ = lean_array_get_size(v_keys_895_);
v___x_900_ = lean_nat_dec_lt(v_i_897_, v___x_899_);
if (v___x_900_ == 0)
{
lean_dec(v_i_897_);
return v_entries_898_;
}
else
{
lean_object* v_k_901_; lean_object* v_v_902_; uint64_t v___x_903_; size_t v_h_904_; size_t v___x_905_; lean_object* v___x_906_; size_t v___x_907_; size_t v___x_908_; size_t v___x_909_; size_t v_h_910_; lean_object* v___x_911_; lean_object* v___x_912_; 
v_k_901_ = lean_array_fget_borrowed(v_keys_895_, v_i_897_);
v_v_902_ = lean_array_fget_borrowed(v_vals_896_, v_i_897_);
v___x_903_ = l_Lean_Expr_hash(v_k_901_);
v_h_904_ = lean_uint64_to_usize(v___x_903_);
v___x_905_ = ((size_t)5ULL);
v___x_906_ = lean_unsigned_to_nat(1u);
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_sub(v_depth_894_, v___x_907_);
v___x_909_ = lean_usize_mul(v___x_905_, v___x_908_);
v_h_910_ = lean_usize_shift_right(v_h_904_, v___x_909_);
v___x_911_ = lean_nat_add(v_i_897_, v___x_906_);
lean_dec(v_i_897_);
lean_inc(v_v_902_);
lean_inc(v_k_901_);
v___x_912_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_entries_898_, v_h_910_, v_depth_894_, v_k_901_, v_v_902_);
v_i_897_ = v___x_911_;
v_entries_898_ = v___x_912_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_914_, lean_object* v_keys_915_, lean_object* v_vals_916_, lean_object* v_i_917_, lean_object* v_entries_918_){
_start:
{
size_t v_depth_boxed_919_; lean_object* v_res_920_; 
v_depth_boxed_919_ = lean_unbox_usize(v_depth_914_);
lean_dec(v_depth_914_);
v_res_920_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_depth_boxed_919_, v_keys_915_, v_vals_916_, v_i_917_, v_entries_918_);
lean_dec_ref(v_vals_916_);
lean_dec_ref(v_keys_915_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___boxed(lean_object* v_x_921_, lean_object* v_x_922_, lean_object* v_x_923_, lean_object* v_x_924_, lean_object* v_x_925_){
_start:
{
size_t v_x_73465__boxed_926_; size_t v_x_73466__boxed_927_; lean_object* v_res_928_; 
v_x_73465__boxed_926_ = lean_unbox_usize(v_x_922_);
lean_dec(v_x_922_);
v_x_73466__boxed_927_ = lean_unbox_usize(v_x_923_);
lean_dec(v_x_923_);
v_res_928_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_921_, v_x_73465__boxed_926_, v_x_73466__boxed_927_, v_x_924_, v_x_925_);
return v_res_928_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(lean_object* v_x_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
uint64_t v___x_932_; size_t v___x_933_; size_t v___x_934_; lean_object* v___x_935_; 
v___x_932_ = l_Lean_Expr_hash(v_x_930_);
v___x_933_ = lean_uint64_to_usize(v___x_932_);
v___x_934_ = ((size_t)1ULL);
v___x_935_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_929_, v___x_933_, v___x_934_, v_x_930_, v_x_931_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___lam__0(lean_object* v_a_936_, lean_object* v_s_937_){
_start:
{
lean_object* v_toRingState_938_; lean_object* v_denoteEntries_939_; lean_object* v_nextId_940_; lean_object* v_steps_941_; lean_object* v_queue_942_; lean_object* v_basis_943_; lean_object* v_diseqs_944_; uint8_t v_recheck_945_; lean_object* v_invSet_946_; lean_object* v_powIdentityVarCount_947_; lean_object* v_numEq0_x3f_948_; uint8_t v_numEq0Updated_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_958_; 
v_toRingState_938_ = lean_ctor_get(v_s_937_, 0);
v_denoteEntries_939_ = lean_ctor_get(v_s_937_, 1);
v_nextId_940_ = lean_ctor_get(v_s_937_, 2);
v_steps_941_ = lean_ctor_get(v_s_937_, 3);
v_queue_942_ = lean_ctor_get(v_s_937_, 4);
v_basis_943_ = lean_ctor_get(v_s_937_, 5);
v_diseqs_944_ = lean_ctor_get(v_s_937_, 6);
v_recheck_945_ = lean_ctor_get_uint8(v_s_937_, sizeof(void*)*10);
v_invSet_946_ = lean_ctor_get(v_s_937_, 7);
v_powIdentityVarCount_947_ = lean_ctor_get(v_s_937_, 8);
v_numEq0_x3f_948_ = lean_ctor_get(v_s_937_, 9);
v_numEq0Updated_949_ = lean_ctor_get_uint8(v_s_937_, sizeof(void*)*10 + 1);
v_isSharedCheck_958_ = !lean_is_exclusive(v_s_937_);
if (v_isSharedCheck_958_ == 0)
{
v___x_951_ = v_s_937_;
v_isShared_952_ = v_isSharedCheck_958_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_numEq0_x3f_948_);
lean_inc(v_powIdentityVarCount_947_);
lean_inc(v_invSet_946_);
lean_inc(v_diseqs_944_);
lean_inc(v_basis_943_);
lean_inc(v_queue_942_);
lean_inc(v_steps_941_);
lean_inc(v_nextId_940_);
lean_inc(v_denoteEntries_939_);
lean_inc(v_toRingState_938_);
lean_dec(v_s_937_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_958_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_956_; 
v___x_953_ = lean_box(0);
v___x_954_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(v_invSet_946_, v_a_936_, v___x_953_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 7, v___x_954_);
v___x_956_ = v___x_951_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_toRingState_938_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v_denoteEntries_939_);
lean_ctor_set(v_reuseFailAlloc_957_, 2, v_nextId_940_);
lean_ctor_set(v_reuseFailAlloc_957_, 3, v_steps_941_);
lean_ctor_set(v_reuseFailAlloc_957_, 4, v_queue_942_);
lean_ctor_set(v_reuseFailAlloc_957_, 5, v_basis_943_);
lean_ctor_set(v_reuseFailAlloc_957_, 6, v_diseqs_944_);
lean_ctor_set(v_reuseFailAlloc_957_, 7, v___x_954_);
lean_ctor_set(v_reuseFailAlloc_957_, 8, v_powIdentityVarCount_947_);
lean_ctor_set(v_reuseFailAlloc_957_, 9, v_numEq0_x3f_948_);
lean_ctor_set_uint8(v_reuseFailAlloc_957_, sizeof(void*)*10, v_recheck_945_);
lean_ctor_set_uint8(v_reuseFailAlloc_957_, sizeof(void*)*10 + 1, v_numEq0Updated_949_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(lean_object* v_keys_959_, lean_object* v_k_960_, uint8_t v_miss_961_, size_t v_i_962_){
_start:
{
size_t v___x_963_; uint8_t v___x_964_; 
v___x_963_ = lean_array_size(v_keys_959_);
v___x_964_ = lean_usize_dec_lt(v_i_962_, v___x_963_);
if (v___x_964_ == 0)
{
return v_miss_961_;
}
else
{
lean_object* v_key_965_; uint8_t v___x_966_; 
v_key_965_ = lean_array_uget_borrowed(v_keys_959_, v_i_962_);
v___x_966_ = lean_expr_eqv(v_k_960_, v_key_965_);
if (v___x_966_ == 0)
{
size_t v___x_967_; size_t v___x_968_; 
v___x_967_ = ((size_t)1ULL);
v___x_968_ = lean_usize_add(v_i_962_, v___x_967_);
v_i_962_ = v___x_968_;
goto _start;
}
else
{
return v___x_966_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_keys_970_, lean_object* v_k_971_, lean_object* v_miss_972_, lean_object* v_i_973_){
_start:
{
uint8_t v_miss_boxed_974_; size_t v_i_boxed_975_; uint8_t v_res_976_; lean_object* v_r_977_; 
v_miss_boxed_974_ = lean_unbox(v_miss_972_);
v_i_boxed_975_ = lean_unbox_usize(v_i_973_);
lean_dec(v_i_973_);
v_res_976_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_keys_970_, v_k_971_, v_miss_boxed_974_, v_i_boxed_975_);
lean_dec_ref(v_k_971_);
lean_dec_ref(v_keys_970_);
v_r_977_ = lean_box(v_res_976_);
return v_r_977_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(lean_object* v_x_978_, size_t v_x_979_, lean_object* v_x_980_){
_start:
{
if (lean_ptr_tag(v_x_978_) == 0)
{
lean_object* v_es_981_; lean_object* v___x_982_; size_t v___x_983_; size_t v___x_984_; lean_object* v_j_985_; lean_object* v___x_986_; 
v_es_981_ = lean_ctor_get(v_x_978_, 0);
v___x_982_ = lean_box(2);
v___x_983_ = ((size_t)31ULL);
v___x_984_ = lean_usize_land(v_x_979_, v___x_983_);
v_j_985_ = lean_usize_to_nat(v___x_984_);
v___x_986_ = lean_array_get_borrowed(v___x_982_, v_es_981_, v_j_985_);
lean_dec(v_j_985_);
switch(lean_obj_tag(v___x_986_))
{
case 0:
{
lean_object* v_key_987_; uint8_t v___x_988_; 
v_key_987_ = lean_ctor_get(v___x_986_, 0);
v___x_988_ = lean_expr_eqv(v_x_980_, v_key_987_);
return v___x_988_;
}
case 1:
{
lean_object* v_node_989_; size_t v___x_990_; size_t v___x_991_; 
v_node_989_ = lean_ctor_get(v___x_986_, 0);
v___x_990_ = ((size_t)5ULL);
v___x_991_ = lean_usize_shift_right(v_x_979_, v___x_990_);
v_x_978_ = v_node_989_;
v_x_979_ = v___x_991_;
goto _start;
}
case 2:
{
uint8_t v___x_993_; 
v___x_993_ = 0;
return v___x_993_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_994_; uint8_t v___x_995_; size_t v_i_996_; uint8_t v___x_997_; 
v_ks_994_ = lean_ctor_get(v_x_978_, 0);
v___x_995_ = 0;
v_i_996_ = ((size_t)0ULL);
v___x_997_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_ks_994_, v_x_980_, v___x_995_, v_i_996_);
return v___x_997_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg___boxed(lean_object* v_x_998_, lean_object* v_x_999_, lean_object* v_x_1000_){
_start:
{
size_t v_x_73663__boxed_1001_; uint8_t v_res_1002_; lean_object* v_r_1003_; 
v_x_73663__boxed_1001_ = lean_unbox_usize(v_x_999_);
lean_dec(v_x_999_);
v_res_1002_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_998_, v_x_73663__boxed_1001_, v_x_1000_);
lean_dec_ref(v_x_1000_);
lean_dec_ref(v_x_998_);
v_r_1003_ = lean_box(v_res_1002_);
return v_r_1003_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(lean_object* v_x_1004_, lean_object* v_x_1005_){
_start:
{
uint64_t v___x_1006_; size_t v___x_1007_; uint8_t v___x_1008_; 
v___x_1006_ = l_Lean_Expr_hash(v_x_1005_);
v___x_1007_ = lean_uint64_to_usize(v___x_1006_);
v___x_1008_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1004_, v___x_1007_, v_x_1005_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg___boxed(lean_object* v_x_1009_, lean_object* v_x_1010_){
_start:
{
uint8_t v_res_1011_; lean_object* v_r_1012_; 
v_res_1011_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_x_1009_, v_x_1010_);
lean_dec_ref(v_x_1010_);
lean_dec_ref(v_x_1009_);
v_r_1012_ = lean_box(v_res_1011_);
return v_r_1012_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(lean_object* v_type_1013_, lean_object* v_u_1014_, lean_object* v_instDeclName_1015_, lean_object* v_declName_1016_, lean_object* v_expectedInst_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___y_1036_; uint8_t v___y_1037_; 
v___x_1030_ = lean_box(0);
lean_inc_n(v_u_1014_, 2);
v___x_1031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1031_, 0, v_u_1014_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
v___x_1032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1032_, 0, v_u_1014_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
v___x_1033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1033_, 0, v_u_1014_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
lean_inc_ref(v___x_1033_);
v___x_1034_ = l_Lean_mkConst(v_instDeclName_1015_, v___x_1033_);
lean_inc_ref_n(v_type_1013_, 3);
v___x_1035_ = l_Lean_mkApp3(v___x_1034_, v_type_1013_, v_type_1013_, v_type_1013_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v___x_1035_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
if (v___y_1037_ == 0)
{
lean_object* v___y_1038_; uint8_t v___y_1039_; 
lean_inc(v___y_1036_);
lean_inc(v_declName_1016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_1016_, v___y_1036_, v_expectedInst_1017_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; 
lean_dec(v___y_1038_);
v___x_1040_ = l_Lean_mkConst(v_declName_1016_, v___x_1033_);
lean_inc_ref_n(v_type_1013_, 2);
v___x_1041_ = l_Lean_mkApp4(v___x_1040_, v_type_1013_, v_type_1013_, v_type_1013_, v___y_1036_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_1041_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
if (v___y_1043_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_1042_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
}
else
{
struct lean_results_1 _res = {v___y_1042_, v___y_1043_};
return _res;
}
}
else
{
uint8_t v_tag_1046_; 
lean_dec(v___y_1036_);
lean_dec_ref_known(v___x_1033_, 2);
lean_dec(v_declName_1016_);
lean_dec_ref(v_type_1013_);
v_tag_1046_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1046_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1033_, 2);
lean_dec_ref(v_expectedInst_1017_);
lean_dec(v_declName_1016_);
lean_dec_ref(v_type_1013_);
struct lean_results_1 _res = {v___y_1036_, v___y_1037_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4___boxed(lean_object** _args){
lean_object* v_type_1047_ = _args[0];
lean_object* v_u_1048_ = _args[1];
lean_object* v_instDeclName_1049_ = _args[2];
lean_object* v_declName_1050_ = _args[3];
lean_object* v_expectedInst_1051_ = _args[4];
lean_object* v___y_1052_ = _args[5];
lean_object* v___y_1053_ = _args[6];
lean_object* v___y_1054_ = _args[7];
lean_object* v___y_1055_ = _args[8];
lean_object* v___y_1056_ = _args[9];
lean_object* v___y_1057_ = _args[10];
lean_object* v___y_1058_ = _args[11];
lean_object* v___y_1059_ = _args[12];
lean_object* v___y_1060_ = _args[13];
lean_object* v___y_1061_ = _args[14];
lean_object* v___y_1062_ = _args[15];
lean_object* v___y_1063_ = _args[16];
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(v_type_1047_, v_u_1048_, v_instDeclName_1049_, v_declName_1050_, v_expectedInst_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0(lean_object* v_a_1065_, lean_object* v_s_1066_){
_start:
{
lean_object* v_toRing_1067_; lean_object* v_invFn_x3f_1068_; lean_object* v_divFn_x3f_1069_; lean_object* v_zpowFn_x3f_1070_; lean_object* v_semiringId_x3f_1071_; lean_object* v_commSemiringInst_1072_; lean_object* v_commRingInst_1073_; lean_object* v_noZeroDivInst_x3f_1074_; lean_object* v_fieldInst_x3f_1075_; lean_object* v_powIdentityInst_x3f_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1108_; 
v_toRing_1067_ = lean_ctor_get(v_s_1066_, 0);
v_invFn_x3f_1068_ = lean_ctor_get(v_s_1066_, 1);
v_divFn_x3f_1069_ = lean_ctor_get(v_s_1066_, 2);
v_zpowFn_x3f_1070_ = lean_ctor_get(v_s_1066_, 3);
v_semiringId_x3f_1071_ = lean_ctor_get(v_s_1066_, 4);
v_commSemiringInst_1072_ = lean_ctor_get(v_s_1066_, 5);
v_commRingInst_1073_ = lean_ctor_get(v_s_1066_, 6);
v_noZeroDivInst_x3f_1074_ = lean_ctor_get(v_s_1066_, 7);
v_fieldInst_x3f_1075_ = lean_ctor_get(v_s_1066_, 8);
v_powIdentityInst_x3f_1076_ = lean_ctor_get(v_s_1066_, 9);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_s_1066_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1078_ = v_s_1066_;
v_isShared_1079_ = v_isSharedCheck_1108_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_powIdentityInst_x3f_1076_);
lean_inc(v_fieldInst_x3f_1075_);
lean_inc(v_noZeroDivInst_x3f_1074_);
lean_inc(v_commRingInst_1073_);
lean_inc(v_commSemiringInst_1072_);
lean_inc(v_semiringId_x3f_1071_);
lean_inc(v_zpowFn_x3f_1070_);
lean_inc(v_divFn_x3f_1069_);
lean_inc(v_invFn_x3f_1068_);
lean_inc(v_toRing_1067_);
lean_dec(v_s_1066_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1108_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v_id_1080_; lean_object* v_type_1081_; lean_object* v_u_1082_; lean_object* v_ringInst_1083_; lean_object* v_semiringInst_1084_; lean_object* v_charInst_x3f_1085_; uint8_t v_symbolicChar_1086_; lean_object* v_addFn_x3f_1087_; lean_object* v_subFn_x3f_1088_; lean_object* v_negFn_x3f_1089_; lean_object* v_powFn_x3f_1090_; lean_object* v_intCastFn_x3f_1091_; lean_object* v_natCastFn_x3f_1092_; lean_object* v_natSMulFn_x3f_1093_; lean_object* v_intSMulFn_x3f_1094_; lean_object* v_one_x3f_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1106_; 
v_id_1080_ = lean_ctor_get(v_toRing_1067_, 0);
v_type_1081_ = lean_ctor_get(v_toRing_1067_, 1);
v_u_1082_ = lean_ctor_get(v_toRing_1067_, 2);
v_ringInst_1083_ = lean_ctor_get(v_toRing_1067_, 3);
v_semiringInst_1084_ = lean_ctor_get(v_toRing_1067_, 4);
v_charInst_x3f_1085_ = lean_ctor_get(v_toRing_1067_, 5);
v_symbolicChar_1086_ = lean_ctor_get_uint8(v_toRing_1067_, sizeof(void*)*16);
v_addFn_x3f_1087_ = lean_ctor_get(v_toRing_1067_, 6);
v_subFn_x3f_1088_ = lean_ctor_get(v_toRing_1067_, 8);
v_negFn_x3f_1089_ = lean_ctor_get(v_toRing_1067_, 9);
v_powFn_x3f_1090_ = lean_ctor_get(v_toRing_1067_, 10);
v_intCastFn_x3f_1091_ = lean_ctor_get(v_toRing_1067_, 11);
v_natCastFn_x3f_1092_ = lean_ctor_get(v_toRing_1067_, 12);
v_natSMulFn_x3f_1093_ = lean_ctor_get(v_toRing_1067_, 13);
v_intSMulFn_x3f_1094_ = lean_ctor_get(v_toRing_1067_, 14);
v_one_x3f_1095_ = lean_ctor_get(v_toRing_1067_, 15);
v_isSharedCheck_1106_ = !lean_is_exclusive(v_toRing_1067_);
if (v_isSharedCheck_1106_ == 0)
{
lean_object* v_unused_1107_; 
v_unused_1107_ = lean_ctor_get(v_toRing_1067_, 7);
lean_dec(v_unused_1107_);
v___x_1097_ = v_toRing_1067_;
v_isShared_1098_ = v_isSharedCheck_1106_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_one_x3f_1095_);
lean_inc(v_intSMulFn_x3f_1094_);
lean_inc(v_natSMulFn_x3f_1093_);
lean_inc(v_natCastFn_x3f_1092_);
lean_inc(v_intCastFn_x3f_1091_);
lean_inc(v_powFn_x3f_1090_);
lean_inc(v_negFn_x3f_1089_);
lean_inc(v_subFn_x3f_1088_);
lean_inc(v_addFn_x3f_1087_);
lean_inc(v_charInst_x3f_1085_);
lean_inc(v_semiringInst_1084_);
lean_inc(v_ringInst_1083_);
lean_inc(v_u_1082_);
lean_inc(v_type_1081_);
lean_inc(v_id_1080_);
lean_dec(v_toRing_1067_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1106_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v_a_1065_);
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 7, v___x_1099_);
v___x_1101_ = v___x_1097_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_id_1080_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_type_1081_);
lean_ctor_set(v_reuseFailAlloc_1105_, 2, v_u_1082_);
lean_ctor_set(v_reuseFailAlloc_1105_, 3, v_ringInst_1083_);
lean_ctor_set(v_reuseFailAlloc_1105_, 4, v_semiringInst_1084_);
lean_ctor_set(v_reuseFailAlloc_1105_, 5, v_charInst_x3f_1085_);
lean_ctor_set(v_reuseFailAlloc_1105_, 6, v_addFn_x3f_1087_);
lean_ctor_set(v_reuseFailAlloc_1105_, 7, v___x_1099_);
lean_ctor_set(v_reuseFailAlloc_1105_, 8, v_subFn_x3f_1088_);
lean_ctor_set(v_reuseFailAlloc_1105_, 9, v_negFn_x3f_1089_);
lean_ctor_set(v_reuseFailAlloc_1105_, 10, v_powFn_x3f_1090_);
lean_ctor_set(v_reuseFailAlloc_1105_, 11, v_intCastFn_x3f_1091_);
lean_ctor_set(v_reuseFailAlloc_1105_, 12, v_natCastFn_x3f_1092_);
lean_ctor_set(v_reuseFailAlloc_1105_, 13, v_natSMulFn_x3f_1093_);
lean_ctor_set(v_reuseFailAlloc_1105_, 14, v_intSMulFn_x3f_1094_);
lean_ctor_set(v_reuseFailAlloc_1105_, 15, v_one_x3f_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1105_, sizeof(void*)*16, v_symbolicChar_1086_);
v___x_1101_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
lean_object* v___x_1103_; 
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 0, v___x_1101_);
v___x_1103_ = v___x_1078_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v___x_1101_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v_invFn_x3f_1068_);
lean_ctor_set(v_reuseFailAlloc_1104_, 2, v_divFn_x3f_1069_);
lean_ctor_set(v_reuseFailAlloc_1104_, 3, v_zpowFn_x3f_1070_);
lean_ctor_set(v_reuseFailAlloc_1104_, 4, v_semiringId_x3f_1071_);
lean_ctor_set(v_reuseFailAlloc_1104_, 5, v_commSemiringInst_1072_);
lean_ctor_set(v_reuseFailAlloc_1104_, 6, v_commRingInst_1073_);
lean_ctor_set(v_reuseFailAlloc_1104_, 7, v_noZeroDivInst_x3f_1074_);
lean_ctor_set(v_reuseFailAlloc_1104_, 8, v_fieldInst_x3f_1075_);
lean_ctor_set(v_reuseFailAlloc_1104_, 9, v_powIdentityInst_x3f_1076_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
lean_object* v___y_1133_; uint8_t v___y_1134_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v_toRing_1135_; lean_object* v_mulFn_x3f_1136_; 
v_toRing_1135_ = lean_ctor_get(v___y_1133_, 0);
lean_inc_ref(v_toRing_1135_);
lean_dec(v___y_1133_);
v_mulFn_x3f_1136_ = lean_ctor_get(v_toRing_1135_, 7);
if (lean_obj_tag(v_mulFn_x3f_1136_) == 1)
{
lean_object* v_val_1137_; uint8_t v_tag_1138_; 
lean_inc_ref(v_mulFn_x3f_1136_);
lean_dec_ref(v_toRing_1135_);
v_val_1137_ = lean_ctor_get(v_mulFn_x3f_1136_, 0);
lean_inc(v_val_1137_);
lean_dec_ref_known(v_mulFn_x3f_1136_, 1);
v_tag_1138_ = 0;
struct lean_results_1 _res = {v_val_1137_, v_tag_1138_};
return _res;
}
else
{
lean_object* v_type_1139_; lean_object* v_u_1140_; lean_object* v_semiringInst_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v_expectedInst_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___y_1152_; uint8_t v___y_1153_; 
v_type_1139_ = lean_ctor_get(v_toRing_1135_, 1);
lean_inc_ref_n(v_type_1139_, 3);
v_u_1140_ = lean_ctor_get(v_toRing_1135_, 2);
lean_inc_n(v_u_1140_, 2);
v_semiringInst_1141_ = lean_ctor_get(v_toRing_1135_, 4);
lean_inc_ref(v_semiringInst_1141_);
lean_dec_ref(v_toRing_1135_);
v___x_1142_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__1));
v___x_1143_ = lean_box(0);
v___x_1144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1144_, 0, v_u_1140_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
lean_inc_ref(v___x_1144_);
v___x_1145_ = l_Lean_mkConst(v___x_1142_, v___x_1144_);
v___x_1146_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4));
v___x_1147_ = l_Lean_mkConst(v___x_1146_, v___x_1144_);
v___x_1148_ = l_Lean_mkAppB(v___x_1147_, v_type_1139_, v_semiringInst_1141_);
v_expectedInst_1149_ = l_Lean_mkAppB(v___x_1145_, v_type_1139_, v___x_1148_);
v___x_1150_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__5));
v___x_1151_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(v_type_1139_, v_u_1140_, v___x_1150_, v___x_1151_, v_expectedInst_1149_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v___y_1152_ = _res.v0;
v___y_1153_ = _res.v1;
}
if (v___y_1153_ == 0)
{
lean_object* v___f_1154_; lean_object* v___y_1155_; uint8_t v___y_1156_; 
lean_inc(v___y_1152_);
v___f_1154_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0), 2, 1);
lean_closure_set(v___f_1154_, 0, v___y_1152_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_1154_, v___y_1121_, v___y_1127_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
uint8_t v_tag_1157_; 
lean_dec(v___y_1155_);
v_tag_1157_ = 0;
struct lean_results_1 _res = {v___y_1152_, v_tag_1157_};
return _res;
}
else
{
uint8_t v_tag_1158_; 
lean_dec(v___y_1152_);
v_tag_1158_ = 1;
struct lean_results_1 _res = {v___y_1155_, v_tag_1158_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1152_, v___y_1153_};
return _res;
}
}
}
else
{
uint8_t v_tag_1159_; 
v_tag_1159_ = 1;
struct lean_results_1 _res = {v___y_1133_, v_tag_1159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___boxed(lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
v_res_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1172_, 0, _res.v0);
}
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
return v_res_1172_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1175_ = lean_unsigned_to_nat(0u);
v___x_1176_ = lean_nat_to_int(v___x_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(lean_object* v_k_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v___y_1195_; uint8_t v___y_1196_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_object* v_toRing_1197_; lean_object* v_type_1198_; lean_object* v_u_1199_; lean_object* v_semiringInst_1200_; lean_object* v___x_1201_; lean_object* v_n_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v_ofNatInst_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___y_1231_; uint8_t v___y_1232_; 
v_toRing_1197_ = lean_ctor_get(v___y_1195_, 0);
lean_inc_ref(v_toRing_1197_);
lean_dec(v___y_1195_);
v_type_1198_ = lean_ctor_get(v_toRing_1197_, 1);
lean_inc_ref_n(v_type_1198_, 2);
v_u_1199_ = lean_ctor_get(v_toRing_1197_, 2);
lean_inc(v_u_1199_);
v_semiringInst_1200_ = lean_ctor_get(v_toRing_1197_, 4);
lean_inc_ref(v_semiringInst_1200_);
lean_dec_ref(v_toRing_1197_);
v___x_1201_ = lean_nat_abs(v_k_1182_);
v_n_1202_ = l_Lean_mkRawNatLit(v___x_1201_);
v___x_1203_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__0));
v___x_1204_ = lean_box(0);
v___x_1205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1205_, 0, v_u_1199_);
lean_ctor_set(v___x_1205_, 1, v___x_1204_);
lean_inc_ref(v___x_1205_);
v___x_1229_ = l_Lean_mkConst(v___x_1203_, v___x_1205_);
lean_inc_ref(v_n_1202_);
v___x_1230_ = l_Lean_mkAppB(v___x_1229_, v_type_1198_, v_n_1202_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1230_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v___y_1231_ = _res.v0;
v___y_1232_ = _res.v1;
}
if (v___y_1232_ == 0)
{
if (lean_obj_tag(v___y_1231_) == 1)
{
lean_object* v_val_1233_; 
lean_dec_ref(v_semiringInst_1200_);
v_val_1233_ = lean_ctor_get(v___y_1231_, 0);
lean_inc(v_val_1233_);
lean_dec_ref_known(v___y_1231_, 1);
v_ofNatInst_1207_ = v_val_1233_;
v___y_1208_ = v___y_1183_;
v___y_1209_ = v___y_1184_;
v___y_1210_ = v___y_1185_;
v___y_1211_ = v___y_1186_;
v___y_1212_ = v___y_1187_;
v___y_1213_ = v___y_1188_;
v___y_1214_ = v___y_1189_;
v___y_1215_ = v___y_1190_;
v___y_1216_ = v___y_1191_;
v___y_1217_ = v___y_1192_;
v___y_1218_ = v___y_1193_;
goto v___jp_1206_;
}
else
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
lean_dec(v___y_1231_);
v___x_1234_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2));
lean_inc_ref(v___x_1205_);
v___x_1235_ = l_Lean_mkConst(v___x_1234_, v___x_1205_);
lean_inc_ref(v_n_1202_);
lean_inc_ref(v_type_1198_);
v___x_1236_ = l_Lean_mkApp3(v___x_1235_, v_type_1198_, v_semiringInst_1200_, v_n_1202_);
v_ofNatInst_1207_ = v___x_1236_;
v___y_1208_ = v___y_1183_;
v___y_1209_ = v___y_1184_;
v___y_1210_ = v___y_1185_;
v___y_1211_ = v___y_1186_;
v___y_1212_ = v___y_1187_;
v___y_1213_ = v___y_1188_;
v___y_1214_ = v___y_1189_;
v___y_1215_ = v___y_1190_;
v___y_1216_ = v___y_1191_;
v___y_1217_ = v___y_1192_;
v___y_1218_ = v___y_1193_;
goto v___jp_1206_;
}
}
else
{
uint8_t v_tag_1237_; 
lean_dec_ref_known(v___x_1205_, 2);
lean_dec_ref(v_n_1202_);
lean_dec_ref(v_semiringInst_1200_);
lean_dec_ref(v_type_1198_);
v_tag_1237_ = 1;
struct lean_results_1 _res = {v___y_1231_, v_tag_1237_};
return _res;
}
v___jp_1206_:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v_e_1221_; lean_object* v___x_1222_; uint8_t v___x_1223_; 
v___x_1219_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_1220_ = l_Lean_mkConst(v___x_1219_, v___x_1205_);
v_e_1221_ = l_Lean_mkApp3(v___x_1220_, v_type_1198_, v_n_1202_, v_ofNatInst_1207_);
v___x_1222_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1);
v___x_1223_ = lean_int_dec_lt(v_k_1182_, v___x_1222_);
if (v___x_1223_ == 0)
{
uint8_t v_tag_1224_; 
v_tag_1224_ = 0;
struct lean_results_1 _res = {v_e_1221_, v_tag_1224_};
return _res;
}
else
{
lean_object* v___y_1225_; uint8_t v___y_1226_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
if (v___y_1226_ == 0)
{
lean_object* v___x_1227_; uint8_t v_tag_1228_; 
v___x_1227_ = l_Lean_Expr_app___override(v___y_1225_, v_e_1221_);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1227_, v_tag_1228_};
return _res;
}
else
{
lean_dec_ref(v_e_1221_);
struct lean_results_1 _res = {v___y_1225_, v___y_1226_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1238_; 
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1195_, v_tag_1238_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___boxed(lean_object* v_k_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v_res_1252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v_k_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_);
v_res_1252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1252_, 0, _res.v0);
}
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v_k_1239_);
return v_res_1252_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
v___x_1260_ = lean_unsigned_to_nat(1u);
v___x_1261_ = lean_nat_to_int(v___x_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(lean_object* v_e_1286_, lean_object* v_inst_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v___f_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
lean_inc_ref(v_a_1288_);
v___f_1304_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___lam__0), 2, 1);
lean_closure_set(v___f_1304_, 0, v_a_1288_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(v_inst_1287_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
if (v___y_1306_ == 0)
{
uint8_t v___x_1307_; 
v___x_1307_ = lean_unbox(v___y_1305_);
lean_dec(v___y_1305_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; uint8_t v_tag_1309_; 
lean_dec_ref(v___f_1304_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v___x_1308_ = lean_box(0);
v_tag_1309_ = 0;
struct lean_results_1 _res = {v___x_1308_, v_tag_1309_};
return _res;
}
else
{
lean_object* v___y_1310_; uint8_t v___y_1311_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v_fieldInst_x3f_1312_; 
v_fieldInst_x3f_1312_ = lean_ctor_get(v___y_1310_, 8);
lean_inc(v_fieldInst_x3f_1312_);
if (lean_obj_tag(v_fieldInst_x3f_1312_) == 1)
{
lean_object* v_toRing_1313_; lean_object* v_val_1314_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1336_; uint8_t v___y_1337_; 
v_toRing_1313_ = lean_ctor_get(v___y_1310_, 0);
lean_inc_ref(v_toRing_1313_);
lean_dec(v___y_1310_);
v_val_1314_ = lean_ctor_get(v_fieldInst_x3f_1312_, 0);
lean_inc(v_val_1314_);
lean_dec_ref_known(v_fieldInst_x3f_1312_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1289_, v_a_1290_, v_a_1298_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v_invSet_1338_; uint8_t v___x_1339_; 
v_invSet_1338_ = lean_ctor_get(v___y_1336_, 7);
lean_inc_ref(v_invSet_1338_);
lean_dec(v___y_1336_);
v___x_1339_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_invSet_1338_, v_a_1288_);
lean_dec_ref(v_invSet_1338_);
if (v___x_1339_ == 0)
{
lean_object* v___y_1340_; uint8_t v___y_1341_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_1304_, v_a_1289_, v_a_1290_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
if (v___y_1341_ == 0)
{
lean_object* v___y_1342_; uint8_t v___y_1343_; 
lean_dec(v___y_1340_);
lean_inc_ref(v_a_1288_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1342_ = _res.v0;
v___y_1343_ = _res.v1;
}
if (v___y_1343_ == 0)
{
if (lean_obj_tag(v___y_1342_) == 1)
{
lean_object* v_val_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; uint8_t v___x_1347_; 
v_val_1344_ = lean_ctor_get(v___y_1342_, 0);
lean_inc(v_val_1344_);
lean_dec_ref_known(v___y_1342_, 1);
v___x_1345_ = lean_unsigned_to_nat(0u);
v___x_1346_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1);
v___x_1347_ = lean_int_dec_eq(v_val_1344_, v___x_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___y_1348_; uint8_t v___y_1349_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
uint8_t v___x_1350_; 
v___x_1350_ = lean_unbox(v___y_1348_);
lean_dec(v___y_1348_);
if (v___x_1350_ == 0)
{
lean_dec(v_val_1344_);
lean_dec_ref(v_e_1286_);
v___y_1316_ = v_a_1290_;
v___y_1317_ = v_a_1291_;
v___y_1318_ = v_a_1292_;
v___y_1319_ = v_a_1293_;
v___y_1320_ = v_a_1294_;
v___y_1321_ = v_a_1295_;
v___y_1322_ = v_a_1296_;
v___y_1323_ = v_a_1297_;
v___y_1324_ = v_a_1298_;
v___y_1325_ = v_a_1299_;
goto v___jp_1315_;
}
else
{
lean_object* v___y_1351_; uint8_t v___y_1352_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
if (v___y_1352_ == 0)
{
lean_object* v_fst_1353_; lean_object* v_snd_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1431_; 
v_fst_1353_ = lean_ctor_get(v___y_1351_, 0);
v_snd_1354_ = lean_ctor_get(v___y_1351_, 1);
v_isSharedCheck_1431_ = !lean_is_exclusive(v___y_1351_);
if (v_isSharedCheck_1431_ == 0)
{
v___x_1356_ = v___y_1351_;
v_isShared_1357_ = v_isSharedCheck_1431_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_snd_1354_);
lean_inc(v_fst_1353_);
lean_dec(v___y_1351_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1431_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
uint8_t v___x_1358_; 
v___x_1358_ = lean_nat_dec_eq(v_snd_1354_, v___x_1345_);
if (v___x_1358_ == 0)
{
lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; 
lean_inc(v_snd_1354_);
v___x_1359_ = lean_nat_to_int(v_snd_1354_);
v___x_1360_ = lean_int_emod(v_val_1344_, v___x_1359_);
lean_dec(v___x_1359_);
v___x_1361_ = lean_int_dec_eq(v___x_1360_, v___x_1346_);
lean_dec(v___x_1360_);
if (v___x_1361_ == 0)
{
lean_object* v___y_1362_; uint8_t v___y_1363_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1362_ = _res.v0;
v___y_1363_ = _res.v1;
}
if (v___y_1363_ == 0)
{
lean_object* v___x_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; 
v___x_1364_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1364_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_object* v___x_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; 
v___x_1367_ = l_Lean_mkAppB(v___y_1362_, v_a_1288_, v_e_1286_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1367_, v___y_1365_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
if (v___y_1369_ == 0)
{
lean_object* v_type_1370_; lean_object* v_u_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1375_; 
v_type_1370_ = lean_ctor_get(v_toRing_1313_, 1);
lean_inc_ref(v_type_1370_);
v_u_1371_ = lean_ctor_get(v_toRing_1313_, 2);
lean_inc(v_u_1371_);
lean_dec_ref(v_toRing_1313_);
v___x_1372_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5));
v___x_1373_ = lean_box(0);
if (v_isShared_1357_ == 0)
{
lean_ctor_set_tag(v___x_1356_, 1);
lean_ctor_set(v___x_1356_, 1, v___x_1373_);
lean_ctor_set(v___x_1356_, 0, v_u_1371_);
v___x_1375_ = v___x_1356_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_u_1371_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v___x_1373_);
v___x_1375_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___y_1381_; uint8_t v___y_1382_; 
v___x_1376_ = l_Lean_mkConst(v___x_1372_, v___x_1375_);
v___x_1377_ = l_Lean_mkNatLit(v_snd_1354_);
v___x_1378_ = l_Lean_mkIntLit(v_val_1344_);
lean_dec(v_val_1344_);
v___x_1379_ = l_Lean_eagerReflBoolTrue;
v___x_1380_ = l_Lean_mkApp6(v___x_1376_, v_type_1370_, v___x_1377_, v_val_1314_, v_fst_1353_, v___x_1378_, v___x_1379_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v___y_1368_, v___x_1380_, v_a_1290_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1381_ = _res.v0;
v___y_1382_ = _res.v1;
}
if (v___y_1382_ == 0)
{
lean_dec(v___y_1381_);
goto v___jp_1301_;
}
else
{
struct lean_results_1 _res = {v___y_1381_, v___y_1382_};
return _res;
}
}
}
else
{
uint8_t v_tag_1384_; 
lean_del_object(v___x_1356_);
lean_dec(v_snd_1354_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
v_tag_1384_ = 1;
struct lean_results_1 _res = {v___y_1368_, v_tag_1384_};
return _res;
}
}
else
{
uint8_t v_tag_1385_; 
lean_dec(v___y_1362_);
lean_del_object(v___x_1356_);
lean_dec(v_snd_1354_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1385_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1385_};
return _res;
}
}
else
{
uint8_t v_tag_1386_; 
lean_del_object(v___x_1356_);
lean_dec(v_snd_1354_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1386_ = 1;
struct lean_results_1 _res = {v___y_1362_, v_tag_1386_};
return _res;
}
}
else
{
lean_object* v___y_1387_; uint8_t v___y_1388_; 
lean_dec_ref(v_a_1288_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1346_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
if (v___y_1388_ == 0)
{
lean_object* v___y_1389_; uint8_t v___y_1390_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_e_1286_, v___y_1387_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1389_ = _res.v0;
v___y_1390_ = _res.v1;
}
if (v___y_1390_ == 0)
{
lean_object* v_type_1391_; lean_object* v_u_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1396_; 
v_type_1391_ = lean_ctor_get(v_toRing_1313_, 1);
lean_inc_ref(v_type_1391_);
v_u_1392_ = lean_ctor_get(v_toRing_1313_, 2);
lean_inc(v_u_1392_);
lean_dec_ref(v_toRing_1313_);
v___x_1393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7));
v___x_1394_ = lean_box(0);
if (v_isShared_1357_ == 0)
{
lean_ctor_set_tag(v___x_1356_, 1);
lean_ctor_set(v___x_1356_, 1, v___x_1394_);
lean_ctor_set(v___x_1356_, 0, v_u_1392_);
v___x_1396_ = v___x_1356_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_u_1392_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v___x_1394_);
v___x_1396_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___y_1402_; uint8_t v___y_1403_; 
v___x_1397_ = l_Lean_mkConst(v___x_1393_, v___x_1396_);
v___x_1398_ = l_Lean_mkNatLit(v_snd_1354_);
v___x_1399_ = l_Lean_mkIntLit(v_val_1344_);
lean_dec(v_val_1344_);
v___x_1400_ = l_Lean_eagerReflBoolTrue;
v___x_1401_ = l_Lean_mkApp6(v___x_1397_, v_type_1391_, v___x_1398_, v_val_1314_, v_fst_1353_, v___x_1399_, v___x_1400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v___y_1389_, v___x_1401_, v_a_1290_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1402_ = _res.v0;
v___y_1403_ = _res.v1;
}
if (v___y_1403_ == 0)
{
lean_dec(v___y_1402_);
goto v___jp_1301_;
}
else
{
struct lean_results_1 _res = {v___y_1402_, v___y_1403_};
return _res;
}
}
}
else
{
uint8_t v_tag_1405_; 
lean_del_object(v___x_1356_);
lean_dec(v_snd_1354_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
v_tag_1405_ = 1;
struct lean_results_1 _res = {v___y_1389_, v_tag_1405_};
return _res;
}
}
else
{
uint8_t v_tag_1406_; 
lean_del_object(v___x_1356_);
lean_dec(v_snd_1354_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_e_1286_);
v_tag_1406_ = 1;
struct lean_results_1 _res = {v___y_1387_, v_tag_1406_};
return _res;
}
}
}
else
{
lean_object* v___y_1407_; uint8_t v___y_1408_; 
lean_dec(v_snd_1354_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1407_ = _res.v0;
v___y_1408_ = _res.v1;
}
if (v___y_1408_ == 0)
{
lean_object* v___x_1409_; lean_object* v___y_1410_; uint8_t v___y_1411_; 
v___x_1409_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1409_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
if (v___y_1411_ == 0)
{
lean_object* v___x_1412_; lean_object* v___y_1413_; uint8_t v___y_1414_; 
v___x_1412_ = l_Lean_mkAppB(v___y_1407_, v_a_1288_, v_e_1286_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1412_, v___y_1410_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
lean_object* v_type_1415_; lean_object* v_u_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1420_; 
v_type_1415_ = lean_ctor_get(v_toRing_1313_, 1);
lean_inc_ref(v_type_1415_);
v_u_1416_ = lean_ctor_get(v_toRing_1313_, 2);
lean_inc(v_u_1416_);
lean_dec_ref(v_toRing_1313_);
v___x_1417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9));
v___x_1418_ = lean_box(0);
if (v_isShared_1357_ == 0)
{
lean_ctor_set_tag(v___x_1356_, 1);
lean_ctor_set(v___x_1356_, 1, v___x_1418_);
lean_ctor_set(v___x_1356_, 0, v_u_1416_);
v___x_1420_ = v___x_1356_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v_u_1416_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v___x_1418_);
v___x_1420_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___y_1425_; uint8_t v___y_1426_; 
v___x_1421_ = l_Lean_mkConst(v___x_1417_, v___x_1420_);
v___x_1422_ = l_Lean_mkIntLit(v_val_1344_);
lean_dec(v_val_1344_);
v___x_1423_ = l_Lean_eagerReflBoolTrue;
v___x_1424_ = l_Lean_mkApp5(v___x_1421_, v_type_1415_, v_val_1314_, v_fst_1353_, v___x_1422_, v___x_1423_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v___y_1413_, v___x_1424_, v_a_1290_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1425_ = _res.v0;
v___y_1426_ = _res.v1;
}
if (v___y_1426_ == 0)
{
lean_dec(v___y_1425_);
goto v___jp_1301_;
}
else
{
struct lean_results_1 _res = {v___y_1425_, v___y_1426_};
return _res;
}
}
}
else
{
uint8_t v_tag_1428_; 
lean_del_object(v___x_1356_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
v_tag_1428_ = 1;
struct lean_results_1 _res = {v___y_1413_, v_tag_1428_};
return _res;
}
}
else
{
uint8_t v_tag_1429_; 
lean_dec(v___y_1407_);
lean_del_object(v___x_1356_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1429_ = 1;
struct lean_results_1 _res = {v___y_1410_, v_tag_1429_};
return _res;
}
}
else
{
uint8_t v_tag_1430_; 
lean_del_object(v___x_1356_);
lean_dec(v_fst_1353_);
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1430_ = 1;
struct lean_results_1 _res = {v___y_1407_, v_tag_1430_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1432_; 
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1432_ = 1;
struct lean_results_1 _res = {v___y_1351_, v_tag_1432_};
return _res;
}
}
}
else
{
uint8_t v_tag_1433_; 
lean_dec(v_val_1344_);
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1433_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1433_};
return _res;
}
}
else
{
lean_object* v_type_1434_; lean_object* v_u_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
lean_dec(v_val_1344_);
v_type_1434_ = lean_ctor_get(v_toRing_1313_, 1);
lean_inc_ref(v_type_1434_);
v_u_1435_ = lean_ctor_get(v_toRing_1313_, 2);
lean_inc(v_u_1435_);
lean_dec_ref(v_toRing_1313_);
v___x_1436_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11));
v___x_1437_ = lean_box(0);
v___x_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1438_, 0, v_u_1435_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
v___x_1439_ = l_Lean_mkConst(v___x_1436_, v___x_1438_);
v___x_1440_ = l_Lean_mkAppB(v___x_1439_, v_type_1434_, v_val_1314_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_1286_, v_a_1288_, v___x_1440_, v___x_1339_, v_a_1290_, v_a_1292_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
lean_object* v___x_1443_; uint8_t v_tag_1444_; 
lean_dec(v___y_1441_);
v___x_1443_ = lean_box(0);
v_tag_1444_ = 0;
struct lean_results_1 _res = {v___x_1443_, v_tag_1444_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1441_, v___y_1442_};
return _res;
}
}
}
else
{
lean_dec(v___y_1342_);
lean_dec_ref(v_e_1286_);
v___y_1316_ = v_a_1290_;
v___y_1317_ = v_a_1291_;
v___y_1318_ = v_a_1292_;
v___y_1319_ = v_a_1293_;
v___y_1320_ = v_a_1294_;
v___y_1321_ = v_a_1295_;
v___y_1322_ = v_a_1296_;
v___y_1323_ = v_a_1297_;
v___y_1324_ = v_a_1298_;
v___y_1325_ = v_a_1299_;
goto v___jp_1315_;
}
}
else
{
uint8_t v_tag_1445_; 
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1445_ = 1;
struct lean_results_1 _res = {v___y_1342_, v_tag_1445_};
return _res;
}
}
else
{
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
struct lean_results_1 _res = {v___y_1340_, v___y_1341_};
return _res;
}
}
else
{
lean_object* v___x_1446_; uint8_t v_tag_1447_; 
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v___f_1304_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v___x_1446_ = lean_box(0);
v_tag_1447_ = 0;
struct lean_results_1 _res = {v___x_1446_, v_tag_1447_};
return _res;
}
}
else
{
uint8_t v_tag_1448_; 
lean_dec(v_val_1314_);
lean_dec_ref(v_toRing_1313_);
lean_dec_ref(v___f_1304_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1448_ = 1;
struct lean_results_1 _res = {v___y_1336_, v_tag_1448_};
return _res;
}
v___jp_1315_:
{
lean_object* v_type_1326_; lean_object* v_u_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v_type_1326_ = lean_ctor_get(v_toRing_1313_, 1);
lean_inc_ref(v_type_1326_);
v_u_1327_ = lean_ctor_get(v_toRing_1313_, 2);
lean_inc(v_u_1327_);
lean_dec_ref(v_toRing_1313_);
v___x_1328_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2));
v___x_1329_ = lean_box(0);
v___x_1330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1330_, 0, v_u_1327_);
lean_ctor_set(v___x_1330_, 1, v___x_1329_);
v___x_1331_ = l_Lean_mkConst(v___x_1328_, v___x_1330_);
v___x_1332_ = l_Lean_mkApp3(v___x_1331_, v_type_1326_, v_val_1314_, v_a_1288_);
v___x_1333_ = lean_unsigned_to_nat(0u);
return l_Lean_Meta_Grind_pushNewFact(v___x_1332_, v___x_1333_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
else
{
lean_object* v___x_1449_; uint8_t v_tag_1450_; 
lean_dec(v_fieldInst_x3f_1312_);
lean_dec(v___y_1310_);
lean_dec_ref(v___f_1304_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v___x_1449_ = lean_box(0);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
}
else
{
uint8_t v_tag_1451_; 
lean_dec_ref(v___f_1304_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1310_, v_tag_1451_};
return _res;
}
}
}
else
{
uint8_t v_tag_1452_; 
lean_dec_ref(v___f_1304_);
lean_dec_ref(v_a_1288_);
lean_dec_ref(v_e_1286_);
v_tag_1452_ = 1;
struct lean_results_1 _res = {v___y_1305_, v_tag_1452_};
return _res;
}
v___jp_1301_:
{
lean_object* v___x_1302_; uint8_t v_tag_1303_; 
v___x_1302_ = lean_box(0);
v_tag_1303_ = 0;
struct lean_results_1 _res = {v___x_1302_, v_tag_1303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___boxed(lean_object* v_e_1453_, lean_object* v_inst_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v_res_1468_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(v_e_1453_, v_inst_1454_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_);
v_res_1468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1468_, 0, _res.v0);
}
lean_dec(v_a_1466_);
lean_dec_ref(v_a_1465_);
lean_dec(v_a_1464_);
lean_dec_ref(v_a_1463_);
lean_dec(v_a_1462_);
lean_dec_ref(v_a_1461_);
lean_dec(v_a_1460_);
lean_dec_ref(v_a_1459_);
lean_dec(v_a_1458_);
lean_dec(v_a_1457_);
lean_dec_ref(v_a_1456_);
lean_dec_ref(v_inst_1454_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0(lean_object* v_00_u03b2_1469_, lean_object* v_x_1470_, lean_object* v_x_1471_, lean_object* v_x_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(v_x_1470_, v_x_1471_, v_x_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(lean_object* v_00_u03b2_1474_, lean_object* v_x_1475_, lean_object* v_x_1476_){
_start:
{
uint8_t v___x_1477_; 
v___x_1477_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_x_1475_, v_x_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___boxed(lean_object* v_00_u03b2_1478_, lean_object* v_x_1479_, lean_object* v_x_1480_){
_start:
{
uint8_t v_res_1481_; lean_object* v_r_1482_; 
v_res_1481_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(v_00_u03b2_1478_, v_x_1479_, v_x_1480_);
lean_dec_ref(v_x_1480_);
lean_dec_ref(v_x_1479_);
v_r_1482_ = lean_box(v_res_1481_);
return v_r_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(lean_object* v_00_u03b2_1483_, lean_object* v_x_1484_, size_t v_x_1485_, size_t v_x_1486_, lean_object* v_x_1487_, lean_object* v_x_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_1484_, v_x_1485_, v_x_1486_, v_x_1487_, v_x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1490_, lean_object* v_x_1491_, lean_object* v_x_1492_, lean_object* v_x_1493_, lean_object* v_x_1494_, lean_object* v_x_1495_){
_start:
{
size_t v_x_74589__boxed_1496_; size_t v_x_74590__boxed_1497_; lean_object* v_res_1498_; 
v_x_74589__boxed_1496_ = lean_unbox_usize(v_x_1492_);
lean_dec(v_x_1492_);
v_x_74590__boxed_1497_ = lean_unbox_usize(v_x_1493_);
lean_dec(v_x_1493_);
v_res_1498_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(v_00_u03b2_1490_, v_x_1491_, v_x_74589__boxed_1496_, v_x_74590__boxed_1497_, v_x_1494_, v_x_1495_);
return v_res_1498_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(lean_object* v_00_u03b2_1499_, lean_object* v_x_1500_, size_t v_x_1501_, lean_object* v_x_1502_){
_start:
{
uint8_t v___x_1503_; 
v___x_1503_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1500_, v_x_1501_, v_x_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1504_, lean_object* v_x_1505_, lean_object* v_x_1506_, lean_object* v_x_1507_){
_start:
{
size_t v_x_74606__boxed_1508_; uint8_t v_res_1509_; lean_object* v_r_1510_; 
v_x_74606__boxed_1508_ = lean_unbox_usize(v_x_1506_);
lean_dec(v_x_1506_);
v_res_1509_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(v_00_u03b2_1504_, v_x_1505_, v_x_74606__boxed_1508_, v_x_1507_);
lean_dec_ref(v_x_1507_);
lean_dec_ref(v_x_1505_);
v_r_1510_ = lean_box(v_res_1509_);
return v_r_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1511_, lean_object* v_n_1512_, lean_object* v_k_1513_, lean_object* v_v_1514_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(v_n_1512_, v_k_1513_, v_v_1514_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1516_, size_t v_depth_1517_, lean_object* v_keys_1518_, lean_object* v_vals_1519_, lean_object* v_heq_1520_, lean_object* v_i_1521_, lean_object* v_entries_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_depth_1517_, v_keys_1518_, v_vals_1519_, v_i_1521_, v_entries_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1524_, lean_object* v_depth_1525_, lean_object* v_keys_1526_, lean_object* v_vals_1527_, lean_object* v_heq_1528_, lean_object* v_i_1529_, lean_object* v_entries_1530_){
_start:
{
size_t v_depth_boxed_1531_; lean_object* v_res_1532_; 
v_depth_boxed_1531_ = lean_unbox_usize(v_depth_1525_);
lean_dec(v_depth_1525_);
v_res_1532_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(v_00_u03b2_1524_, v_depth_boxed_1531_, v_keys_1526_, v_vals_1527_, v_heq_1528_, v_i_1529_, v_entries_1530_);
lean_dec_ref(v_vals_1527_);
lean_dec_ref(v_keys_1526_);
return v_res_1532_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1533_, lean_object* v_keys_1534_, lean_object* v_vals_1535_, lean_object* v_heq_1536_, lean_object* v_k_1537_, uint8_t v_miss_1538_, size_t v_i_1539_){
_start:
{
uint8_t v___x_1540_; 
v___x_1540_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_keys_1534_, v_k_1537_, v_miss_1538_, v_i_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1541_, lean_object* v_keys_1542_, lean_object* v_vals_1543_, lean_object* v_heq_1544_, lean_object* v_k_1545_, lean_object* v_miss_1546_, lean_object* v_i_1547_){
_start:
{
uint8_t v_miss_boxed_1548_; size_t v_i_boxed_1549_; uint8_t v_res_1550_; lean_object* v_r_1551_; 
v_miss_boxed_1548_ = lean_unbox(v_miss_1546_);
v_i_boxed_1549_ = lean_unbox_usize(v_i_1547_);
lean_dec(v_i_1547_);
v_res_1550_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(v_00_u03b2_1541_, v_keys_1542_, v_vals_1543_, v_heq_1544_, v_k_1545_, v_miss_boxed_1548_, v_i_boxed_1549_);
lean_dec_ref(v_k_1545_);
lean_dec_ref(v_vals_1543_);
lean_dec_ref(v_keys_1542_);
v_r_1551_ = lean_box(v_res_1550_);
return v_r_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_1552_, lean_object* v_x_1553_, lean_object* v_x_1554_, lean_object* v_x_1555_, lean_object* v_x_1556_){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(v_x_1553_, v_x_1554_, v_x_1555_, v_x_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0(lean_object* v_size_1558_, lean_object* v_s_1559_){
_start:
{
lean_object* v_toRingState_1560_; lean_object* v_denoteEntries_1561_; lean_object* v_nextId_1562_; lean_object* v_steps_1563_; lean_object* v_queue_1564_; lean_object* v_basis_1565_; lean_object* v_diseqs_1566_; uint8_t v_recheck_1567_; lean_object* v_invSet_1568_; lean_object* v_numEq0_x3f_1569_; uint8_t v_numEq0Updated_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1577_; 
v_toRingState_1560_ = lean_ctor_get(v_s_1559_, 0);
v_denoteEntries_1561_ = lean_ctor_get(v_s_1559_, 1);
v_nextId_1562_ = lean_ctor_get(v_s_1559_, 2);
v_steps_1563_ = lean_ctor_get(v_s_1559_, 3);
v_queue_1564_ = lean_ctor_get(v_s_1559_, 4);
v_basis_1565_ = lean_ctor_get(v_s_1559_, 5);
v_diseqs_1566_ = lean_ctor_get(v_s_1559_, 6);
v_recheck_1567_ = lean_ctor_get_uint8(v_s_1559_, sizeof(void*)*10);
v_invSet_1568_ = lean_ctor_get(v_s_1559_, 7);
v_numEq0_x3f_1569_ = lean_ctor_get(v_s_1559_, 9);
v_numEq0Updated_1570_ = lean_ctor_get_uint8(v_s_1559_, sizeof(void*)*10 + 1);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_s_1559_);
if (v_isSharedCheck_1577_ == 0)
{
lean_object* v_unused_1578_; 
v_unused_1578_ = lean_ctor_get(v_s_1559_, 8);
lean_dec(v_unused_1578_);
v___x_1572_ = v_s_1559_;
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_numEq0_x3f_1569_);
lean_inc(v_invSet_1568_);
lean_inc(v_diseqs_1566_);
lean_inc(v_basis_1565_);
lean_inc(v_queue_1564_);
lean_inc(v_steps_1563_);
lean_inc(v_nextId_1562_);
lean_inc(v_denoteEntries_1561_);
lean_inc(v_toRingState_1560_);
lean_dec(v_s_1559_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 8, v_size_1558_);
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_toRingState_1560_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_denoteEntries_1561_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v_nextId_1562_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v_steps_1563_);
lean_ctor_set(v_reuseFailAlloc_1576_, 4, v_queue_1564_);
lean_ctor_set(v_reuseFailAlloc_1576_, 5, v_basis_1565_);
lean_ctor_set(v_reuseFailAlloc_1576_, 6, v_diseqs_1566_);
lean_ctor_set(v_reuseFailAlloc_1576_, 7, v_invSet_1568_);
lean_ctor_set(v_reuseFailAlloc_1576_, 8, v_size_1558_);
lean_ctor_set(v_reuseFailAlloc_1576_, 9, v_numEq0_x3f_1569_);
lean_ctor_set_uint8(v_reuseFailAlloc_1576_, sizeof(void*)*10, v_recheck_1567_);
lean_ctor_set_uint8(v_reuseFailAlloc_1576_, sizeof(void*)*10 + 1, v_numEq0Updated_1570_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(lean_object* v_cls_1582_, lean_object* v_msg_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_ref_1589_; lean_object* v___y_1590_; uint8_t v___y_1591_; lean_object* v___x_1592_; lean_object* v_traceState_1593_; lean_object* v_env_1594_; lean_object* v_nextMacroScope_1595_; lean_object* v_ngen_1596_; lean_object* v_auxDeclNGen_1597_; lean_object* v_cache_1598_; lean_object* v_recordedDeps_1599_; lean_object* v_messages_1600_; lean_object* v_infoState_1601_; lean_object* v_snapshotTasks_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1630_; 
v_ref_1589_ = lean_ctor_get(v___y_1586_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
v___y_1590_ = _res.v0;
v___y_1591_ = _res.v1;
}
v___x_1592_ = lean_st_ref_take(v___y_1587_);
v_traceState_1593_ = lean_ctor_get(v___x_1592_, 4);
v_env_1594_ = lean_ctor_get(v___x_1592_, 0);
v_nextMacroScope_1595_ = lean_ctor_get(v___x_1592_, 1);
v_ngen_1596_ = lean_ctor_get(v___x_1592_, 2);
v_auxDeclNGen_1597_ = lean_ctor_get(v___x_1592_, 3);
v_cache_1598_ = lean_ctor_get(v___x_1592_, 5);
v_recordedDeps_1599_ = lean_ctor_get(v___x_1592_, 6);
v_messages_1600_ = lean_ctor_get(v___x_1592_, 7);
v_infoState_1601_ = lean_ctor_get(v___x_1592_, 8);
v_snapshotTasks_1602_ = lean_ctor_get(v___x_1592_, 9);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1592_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1604_ = v___x_1592_;
v_isShared_1605_ = v_isSharedCheck_1630_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_snapshotTasks_1602_);
lean_inc(v_infoState_1601_);
lean_inc(v_messages_1600_);
lean_inc(v_recordedDeps_1599_);
lean_inc(v_cache_1598_);
lean_inc(v_traceState_1593_);
lean_inc(v_auxDeclNGen_1597_);
lean_inc(v_ngen_1596_);
lean_inc(v_nextMacroScope_1595_);
lean_inc(v_env_1594_);
lean_dec(v___x_1592_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1630_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
uint64_t v_tid_1606_; lean_object* v_traces_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1629_; 
v_tid_1606_ = lean_ctor_get_uint64(v_traceState_1593_, sizeof(void*)*1);
v_traces_1607_ = lean_ctor_get(v_traceState_1593_, 0);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_traceState_1593_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1609_ = v_traceState_1593_;
v_isShared_1610_ = v_isSharedCheck_1629_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_traces_1607_);
lean_dec(v_traceState_1593_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1629_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; double v___x_1613_; uint8_t v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1622_; 
v___x_1611_ = lean_box(0);
v___x_1612_ = lean_box(0);
v___x_1613_ = lean_float_of_bits(0ULL);
v___x_1614_ = 0;
v___x_1615_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_1616_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1616_, 0, v_cls_1582_);
lean_ctor_set(v___x_1616_, 1, v___x_1612_);
lean_ctor_set(v___x_1616_, 2, v___x_1615_);
lean_ctor_set_float(v___x_1616_, sizeof(void*)*3, v___x_1613_);
lean_ctor_set_float(v___x_1616_, sizeof(void*)*3 + 8, v___x_1613_);
lean_ctor_set_uint8(v___x_1616_, sizeof(void*)*3 + 16, v___x_1614_);
v___x_1617_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_1618_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1616_);
lean_ctor_set(v___x_1618_, 1, v___y_1590_);
lean_ctor_set(v___x_1618_, 2, v___x_1617_);
lean_inc(v_ref_1589_);
v___x_1619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1619_, 0, v_ref_1589_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
v___x_1620_ = l_Lean_PersistentArray_push___redArg(v_traces_1607_, v___x_1619_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 0, v___x_1620_);
v___x_1622_ = v___x_1609_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1620_);
lean_ctor_set_uint64(v_reuseFailAlloc_1628_, sizeof(void*)*1, v_tid_1606_);
v___x_1622_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1624_; 
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 4, v___x_1622_);
v___x_1624_ = v___x_1604_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_env_1594_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_nextMacroScope_1595_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_ngen_1596_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v_auxDeclNGen_1597_);
lean_ctor_set(v_reuseFailAlloc_1627_, 4, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1627_, 5, v_cache_1598_);
lean_ctor_set(v_reuseFailAlloc_1627_, 6, v_recordedDeps_1599_);
lean_ctor_set(v_reuseFailAlloc_1627_, 7, v_messages_1600_);
lean_ctor_set(v_reuseFailAlloc_1627_, 8, v_infoState_1601_);
lean_ctor_set(v_reuseFailAlloc_1627_, 9, v_snapshotTasks_1602_);
v___x_1624_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1625_; uint8_t v_tag_1626_; 
v___x_1625_ = lean_st_ref_put(v___y_1587_, v___x_1624_);
v_tag_1626_ = 0;
struct lean_results_1 _res = {v___x_1611_, v_tag_1626_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___boxed(lean_object* v_cls_1631_, lean_object* v_msg_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v_res_1638_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v_cls_1631_, v_msg_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_);
v_res_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1638_, 0, _res.v0);
}
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
return v_res_1638_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8(void){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1654_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5));
v___x_1655_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7));
v___x_1656_ = l_Lean_Name_append(v___x_1655_, v___x_1654_);
return v___x_1656_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1658_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__9));
v___x_1659_ = l_Lean_stringToMessageData(v___x_1658_);
return v___x_1659_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12(void){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__11));
v___x_1662_ = l_Lean_stringToMessageData(v___x_1661_);
return v___x_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(lean_object* v_a_1663_, lean_object* v_snd_1664_, lean_object* v_fst_1665_, lean_object* v_fst_1666_, lean_object* v___x_1667_, lean_object* v_range_1668_, lean_object* v_b_1669_, lean_object* v_i_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v_stop_1683_; lean_object* v_step_1684_; uint8_t v___x_1685_; 
v_stop_1683_ = lean_ctor_get(v_range_1668_, 1);
v_step_1684_ = lean_ctor_get(v_range_1668_, 2);
v___x_1685_ = lean_nat_dec_lt(v_i_1670_, v_stop_1683_);
if (v___x_1685_ == 0)
{
uint8_t v_tag_1686_; 
lean_dec(v_i_1670_);
lean_dec_ref(v_fst_1666_);
lean_dec_ref(v_fst_1665_);
lean_dec(v_snd_1664_);
lean_dec_ref(v_a_1663_);
v_tag_1686_ = 0;
struct lean_results_1 _res = {v_b_1669_, v_tag_1686_};
return _res;
}
else
{
lean_object* v_size_1687_; lean_object* v___x_1688_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v___y_1697_; lean_object* v___y_1698_; lean_object* v___y_1699_; lean_object* v___y_1700_; lean_object* v___y_1717_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v_size_1687_ = lean_ctor_get(v___x_1667_, 2);
v___x_1688_ = lean_box(0);
v___x_1738_ = l_Lean_instInhabitedExpr;
v___x_1739_ = lean_nat_dec_lt(v_i_1670_, v_size_1687_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1740_; 
v___x_1740_ = l_outOfBounds___redArg(v___x_1738_);
v___y_1717_ = v___x_1740_;
goto v___jp_1716_;
}
else
{
lean_object* v___x_1741_; 
v___x_1741_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1738_, v___x_1667_, v_i_1670_);
v___y_1717_ = v___x_1741_;
goto v___jp_1716_;
}
v___jp_1689_:
{
lean_object* v_toRing_1701_; lean_object* v_type_1702_; lean_object* v_u_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___y_1711_; uint8_t v___y_1712_; 
v_toRing_1701_ = lean_ctor_get(v_a_1663_, 0);
v_type_1702_ = lean_ctor_get(v_toRing_1701_, 1);
v_u_1703_ = lean_ctor_get(v_toRing_1701_, 2);
v___x_1704_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2));
v___x_1705_ = lean_box(0);
lean_inc(v_u_1703_);
v___x_1706_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1706_, 0, v_u_1703_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = l_Lean_mkConst(v___x_1704_, v___x_1706_);
lean_inc(v_snd_1664_);
v___x_1708_ = l_Lean_mkNatLit(v_snd_1664_);
lean_inc_ref(v_fst_1666_);
lean_inc_ref(v_fst_1665_);
lean_inc_ref(v_type_1702_);
v___x_1709_ = l_Lean_mkApp5(v___x_1707_, v_type_1702_, v_fst_1665_, v___x_1708_, v_fst_1666_, v___y_1690_);
v___x_1710_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushNewFact(v___x_1709_, v___x_1710_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
v___y_1711_ = _res.v0;
v___y_1712_ = _res.v1;
}
if (v___y_1712_ == 0)
{
lean_object* v___x_1713_; 
lean_dec(v___y_1711_);
v___x_1713_ = lean_nat_add(v_i_1670_, v_step_1684_);
lean_dec(v_i_1670_);
v_b_1669_ = v___x_1688_;
v_i_1670_ = v___x_1713_;
goto _start;
}
else
{
lean_dec(v_i_1670_);
lean_dec_ref(v_fst_1666_);
lean_dec_ref(v_fst_1665_);
lean_dec(v_snd_1664_);
lean_dec_ref(v_a_1663_);
struct lean_results_1 _res = {v___y_1711_, v___y_1712_};
return _res;
}
}
v___jp_1716_:
{
lean_object* v_toCold_1718_; lean_object* v_options_1719_; uint8_t v_hasTrace_1720_; 
v_toCold_1718_ = lean_ctor_get(v___y_1680_, 0);
v_options_1719_ = lean_ctor_get(v_toCold_1718_, 2);
v_hasTrace_1720_ = lean_ctor_get_uint8(v_options_1719_, sizeof(void*)*1);
if (v_hasTrace_1720_ == 0)
{
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1672_;
v___y_1692_ = v___y_1673_;
v___y_1693_ = v___y_1674_;
v___y_1694_ = v___y_1675_;
v___y_1695_ = v___y_1676_;
v___y_1696_ = v___y_1677_;
v___y_1697_ = v___y_1678_;
v___y_1698_ = v___y_1679_;
v___y_1699_ = v___y_1680_;
v___y_1700_ = v___y_1681_;
goto v___jp_1689_;
}
else
{
lean_object* v_inheritedTraceOptions_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
v_inheritedTraceOptions_1721_ = lean_ctor_get(v_toCold_1718_, 11);
v___x_1722_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5));
v___x_1723_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8);
v___x_1724_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1721_, v_options_1719_, v___x_1723_);
if (v___x_1724_ == 0)
{
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1672_;
v___y_1692_ = v___y_1673_;
v___y_1693_ = v___y_1674_;
v___y_1694_ = v___y_1675_;
v___y_1695_ = v___y_1676_;
v___y_1696_ = v___y_1677_;
v___y_1697_ = v___y_1678_;
v___y_1698_ = v___y_1679_;
v___y_1699_ = v___y_1680_;
v___y_1700_ = v___y_1681_;
goto v___jp_1689_;
}
else
{
lean_object* v___y_1725_; uint8_t v___y_1726_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___y_1736_; uint8_t v___y_1737_; 
lean_dec(v___y_1725_);
v___x_1727_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10);
v___x_1728_ = l_Nat_reprFast(v_snd_1664_);
v___x_1729_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
v___x_1731_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1727_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12);
v___x_1733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1731_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
lean_inc_ref(v___y_1717_);
v___x_1734_ = l_Lean_MessageData_ofExpr(v___y_1717_);
v___x_1735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1733_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v___x_1722_, v___x_1735_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1736_ = _res.v0;
v___y_1737_ = _res.v1;
}
if (v___y_1737_ == 0)
{
lean_dec(v___y_1736_);
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1672_;
v___y_1692_ = v___y_1673_;
v___y_1693_ = v___y_1674_;
v___y_1694_ = v___y_1675_;
v___y_1695_ = v___y_1676_;
v___y_1696_ = v___y_1677_;
v___y_1697_ = v___y_1678_;
v___y_1698_ = v___y_1679_;
v___y_1699_ = v___y_1680_;
v___y_1700_ = v___y_1681_;
goto v___jp_1689_;
}
else
{
lean_dec_ref(v___y_1717_);
lean_dec(v_i_1670_);
lean_dec_ref(v_fst_1666_);
lean_dec_ref(v_fst_1665_);
lean_dec(v_snd_1664_);
lean_dec_ref(v_a_1663_);
struct lean_results_1 _res = {v___y_1736_, v___y_1737_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1717_);
lean_dec(v_i_1670_);
lean_dec_ref(v_fst_1666_);
lean_dec_ref(v_fst_1665_);
lean_dec(v_snd_1664_);
lean_dec_ref(v_a_1663_);
struct lean_results_1 _res = {v___y_1725_, v___y_1726_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_a_1742_ = _args[0];
lean_object* v_snd_1743_ = _args[1];
lean_object* v_fst_1744_ = _args[2];
lean_object* v_fst_1745_ = _args[3];
lean_object* v___x_1746_ = _args[4];
lean_object* v_range_1747_ = _args[5];
lean_object* v_b_1748_ = _args[6];
lean_object* v_i_1749_ = _args[7];
lean_object* v___y_1750_ = _args[8];
lean_object* v___y_1751_ = _args[9];
lean_object* v___y_1752_ = _args[10];
lean_object* v___y_1753_ = _args[11];
lean_object* v___y_1754_ = _args[12];
lean_object* v___y_1755_ = _args[13];
lean_object* v___y_1756_ = _args[14];
lean_object* v___y_1757_ = _args[15];
lean_object* v___y_1758_ = _args[16];
lean_object* v___y_1759_ = _args[17];
lean_object* v___y_1760_ = _args[18];
lean_object* v___y_1761_ = _args[19];
_start:
{
lean_object* v_res_1762_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_1742_, v_snd_1743_, v_fst_1744_, v_fst_1745_, v___x_1746_, v_range_1747_, v_b_1748_, v_i_1749_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
v_res_1762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1762_, 0, _res.v0);
}
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1754_);
lean_dec_ref(v___y_1753_);
lean_dec(v___y_1752_);
lean_dec(v___y_1751_);
lean_dec_ref(v___y_1750_);
lean_dec_ref(v_range_1747_);
lean_dec_ref(v___x_1746_);
return v_res_1762_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_){
_start:
{
lean_object* v___y_1775_; uint8_t v___y_1776_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_, v_a_1773_);
v___y_1775_ = _res.v0;
v___y_1776_ = _res.v1;
}
if (v___y_1776_ == 0)
{
lean_object* v_powIdentityInst_x3f_1777_; 
v_powIdentityInst_x3f_1777_ = lean_ctor_get(v___y_1775_, 9);
if (lean_obj_tag(v_powIdentityInst_x3f_1777_) == 1)
{
lean_object* v_val_1778_; lean_object* v_snd_1779_; lean_object* v_fst_1780_; lean_object* v_fst_1781_; lean_object* v_snd_1782_; lean_object* v___y_1783_; uint8_t v___y_1784_; 
v_val_1778_ = lean_ctor_get(v_powIdentityInst_x3f_1777_, 0);
v_snd_1779_ = lean_ctor_get(v_val_1778_, 1);
v_fst_1780_ = lean_ctor_get(v_val_1778_, 0);
lean_inc(v_fst_1780_);
v_fst_1781_ = lean_ctor_get(v_snd_1779_, 0);
lean_inc(v_fst_1781_);
v_snd_1782_ = lean_ctor_get(v_snd_1779_, 1);
lean_inc(v_snd_1782_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1763_, v_a_1764_, v_a_1772_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
if (v___y_1784_ == 0)
{
lean_object* v_powIdentityVarCount_1785_; lean_object* v___y_1786_; uint8_t v___y_1787_; 
v_powIdentityVarCount_1785_ = lean_ctor_get(v___y_1783_, 8);
lean_inc(v_powIdentityVarCount_1785_);
lean_dec(v___y_1783_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1763_, v_a_1764_, v_a_1772_);
v___y_1786_ = _res.v0;
v___y_1787_ = _res.v1;
}
if (v___y_1787_ == 0)
{
lean_object* v_toRingState_1788_; lean_object* v_vars_1789_; lean_object* v_size_1790_; uint8_t v___x_1791_; 
v_toRingState_1788_ = lean_ctor_get(v___y_1786_, 0);
lean_inc_ref(v_toRingState_1788_);
lean_dec(v___y_1786_);
v_vars_1789_ = lean_ctor_get(v_toRingState_1788_, 0);
lean_inc_ref(v_vars_1789_);
lean_dec_ref(v_toRingState_1788_);
v_size_1790_ = lean_ctor_get(v_vars_1789_, 2);
v___x_1791_ = lean_nat_dec_le(v_size_1790_, v_powIdentityVarCount_1785_);
if (v___x_1791_ == 0)
{
lean_object* v___f_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___y_1796_; uint8_t v___y_1797_; 
lean_inc_n(v_size_1790_, 2);
v___f_1792_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0), 2, 1);
lean_closure_set(v___f_1792_, 0, v_size_1790_);
v___x_1793_ = lean_unsigned_to_nat(1u);
lean_inc(v_powIdentityVarCount_1785_);
v___x_1794_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1794_, 0, v_powIdentityVarCount_1785_);
lean_ctor_set(v___x_1794_, 1, v_size_1790_);
lean_ctor_set(v___x_1794_, 2, v___x_1793_);
v___x_1795_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v___y_1775_, v_snd_1782_, v_fst_1781_, v_fst_1780_, v_vars_1789_, v___x_1794_, v___x_1795_, v_powIdentityVarCount_1785_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_, v_a_1773_);
v___y_1796_ = _res.v0;
v___y_1797_ = _res.v1;
}
lean_dec_ref_known(v___x_1794_, 3);
lean_dec_ref(v_vars_1789_);
if (v___y_1797_ == 0)
{
lean_dec(v___y_1796_);
return l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_1792_, v_a_1763_, v_a_1764_);
}
else
{
lean_dec_ref(v___f_1792_);
struct lean_results_1 _res = {v___y_1796_, v___y_1797_};
return _res;
}
}
else
{
lean_object* v___x_1800_; uint8_t v_tag_1801_; 
lean_dec_ref(v_vars_1789_);
lean_dec(v_powIdentityVarCount_1785_);
lean_dec(v_snd_1782_);
lean_dec(v_fst_1781_);
lean_dec(v_fst_1780_);
lean_dec(v___y_1775_);
v___x_1800_ = lean_box(0);
v_tag_1801_ = 0;
struct lean_results_1 _res = {v___x_1800_, v_tag_1801_};
return _res;
}
}
else
{
uint8_t v_tag_1802_; 
lean_dec(v_powIdentityVarCount_1785_);
lean_dec(v_snd_1782_);
lean_dec(v_fst_1781_);
lean_dec(v_fst_1780_);
lean_dec(v___y_1775_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v___y_1786_, v_tag_1802_};
return _res;
}
}
else
{
uint8_t v_tag_1803_; 
lean_dec(v_snd_1782_);
lean_dec(v_fst_1781_);
lean_dec(v_fst_1780_);
lean_dec(v___y_1775_);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v___y_1783_, v_tag_1803_};
return _res;
}
}
else
{
lean_object* v___x_1804_; uint8_t v_tag_1805_; 
lean_dec(v___y_1775_);
v___x_1804_ = lean_box(0);
v_tag_1805_ = 0;
struct lean_results_1 _res = {v___x_1804_, v_tag_1805_};
return _res;
}
}
else
{
uint8_t v_tag_1806_; 
v_tag_1806_ = 1;
struct lean_results_1 _res = {v___y_1775_, v_tag_1806_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___boxed(lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_res_1819_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_);
v_res_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1819_, 0, _res.v0);
}
lean_dec(v_a_1817_);
lean_dec_ref(v_a_1816_);
lean_dec(v_a_1815_);
lean_dec_ref(v_a_1814_);
lean_dec(v_a_1813_);
lean_dec_ref(v_a_1812_);
lean_dec(v_a_1811_);
lean_dec_ref(v_a_1810_);
lean_dec(v_a_1809_);
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
return v_res_1819_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(lean_object* v_cls_1820_, lean_object* v_msg_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v_cls_1820_, v_msg_1821_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___boxed(lean_object* v_cls_1836_, lean_object* v_msg_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_){
_start:
{
lean_object* v_res_1850_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(v_cls_1836_, v_msg_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_);
v_res_1850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1850_, 0, _res.v0);
}
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec(v___y_1842_);
lean_dec_ref(v___y_1841_);
lean_dec(v___y_1840_);
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
return v_res_1850_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(lean_object* v_a_1851_, lean_object* v_snd_1852_, lean_object* v_fst_1853_, lean_object* v_fst_1854_, lean_object* v___x_1855_, lean_object* v_range_1856_, lean_object* v_b_1857_, lean_object* v_i_1858_, lean_object* v_hs_1859_, lean_object* v_hl_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_1851_, v_snd_1852_, v_fst_1853_, v_fst_1854_, v___x_1855_, v_range_1856_, v_b_1857_, v_i_1858_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___boxed(lean_object** _args){
lean_object* v_a_1875_ = _args[0];
lean_object* v_snd_1876_ = _args[1];
lean_object* v_fst_1877_ = _args[2];
lean_object* v_fst_1878_ = _args[3];
lean_object* v___x_1879_ = _args[4];
lean_object* v_range_1880_ = _args[5];
lean_object* v_b_1881_ = _args[6];
lean_object* v_i_1882_ = _args[7];
lean_object* v_hs_1883_ = _args[8];
lean_object* v_hl_1884_ = _args[9];
lean_object* v___y_1885_ = _args[10];
lean_object* v___y_1886_ = _args[11];
lean_object* v___y_1887_ = _args[12];
lean_object* v___y_1888_ = _args[13];
lean_object* v___y_1889_ = _args[14];
lean_object* v___y_1890_ = _args[15];
lean_object* v___y_1891_ = _args[16];
lean_object* v___y_1892_ = _args[17];
lean_object* v___y_1893_ = _args[18];
lean_object* v___y_1894_ = _args[19];
lean_object* v___y_1895_ = _args[20];
lean_object* v___y_1896_ = _args[21];
_start:
{
lean_object* v_res_1897_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(v_a_1875_, v_snd_1876_, v_fst_1877_, v_fst_1878_, v___x_1879_, v_range_1880_, v_b_1881_, v_i_1882_, v_hs_1883_, v_hl_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_);
v_res_1897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1897_, 0, _res.v0);
}
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec(v___y_1893_);
lean_dec_ref(v___y_1892_);
lean_dec(v___y_1891_);
lean_dec_ref(v___y_1890_);
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec_ref(v_range_1880_);
lean_dec_ref(v___x_1879_);
return v_res_1897_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0(void){
_start:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; 
v___x_1898_ = lean_unsigned_to_nat(0u);
v___x_1899_ = l_Lean_Level_ofNat(v___x_1898_);
return v___x_1899_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1(void){
_start:
{
lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1900_ = lean_box(0);
v___x_1901_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0);
v___x_1902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
lean_ctor_set(v___x_1902_, 1, v___x_1900_);
return v___x_1902_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; 
v___x_1903_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1);
v___x_1904_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_1905_ = l_Lean_mkConst(v___x_1904_, v___x_1903_);
return v___x_1905_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5(void){
_start:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1909_ = lean_box(0);
v___x_1910_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__4));
v___x_1911_ = l_Lean_mkConst(v___x_1910_, v___x_1909_);
return v___x_1911_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(lean_object* v_ring_1918_, lean_object* v_intCastFn_1919_, lean_object* v_e_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v___x_1932_; uint8_t v___x_1933_; 
v___x_1932_ = l_Lean_Expr_cleanupAnnotations(v_e_1920_);
v___x_1933_ = l_Lean_Expr_isApp(v___x_1932_);
if (v___x_1933_ == 0)
{
lean_dec_ref(v___x_1932_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_intCastFn_1919_);
lean_dec_ref(v_ring_1918_);
goto v___jp_1929_;
}
else
{
lean_object* v___x_1934_; uint8_t v___x_1935_; 
v___x_1934_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1932_);
v___x_1935_ = l_Lean_Expr_isApp(v___x_1934_);
if (v___x_1935_ == 0)
{
lean_dec_ref(v___x_1934_);
lean_dec_ref(v___x_1932_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_intCastFn_1919_);
lean_dec_ref(v_ring_1918_);
goto v___jp_1929_;
}
else
{
lean_object* v___x_1936_; uint8_t v___x_1937_; 
v___x_1936_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1934_);
lean_dec_ref(v___x_1934_);
v___x_1937_ = l_Lean_Expr_isApp(v___x_1936_);
if (v___x_1937_ == 0)
{
lean_dec_ref(v___x_1936_);
lean_dec_ref(v___x_1932_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_intCastFn_1919_);
lean_dec_ref(v_ring_1918_);
goto v___jp_1929_;
}
else
{
lean_object* v___x_1938_; lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1938_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1936_);
lean_dec_ref(v___x_1936_);
v___x_1939_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_1940_ = l_Lean_Expr_isConstOf(v___x_1938_, v___x_1939_);
lean_dec_ref(v___x_1938_);
if (v___x_1940_ == 0)
{
lean_dec_ref(v___x_1932_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_intCastFn_1919_);
lean_dec_ref(v_ring_1918_);
goto v___jp_1929_;
}
else
{
lean_object* v_arg_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v_natCastInt_1946_; lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
v_arg_1941_ = lean_ctor_get(v___x_1932_, 1);
lean_inc_ref_n(v_arg_1941_, 2);
lean_dec_ref(v___x_1932_);
v___x_1942_ = lean_box(0);
v___x_1943_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2);
v___x_1944_ = l_Lean_Int_mkType;
v___x_1945_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5);
v_natCastInt_1946_ = l_Lean_mkApp3(v___x_1943_, v___x_1944_, v___x_1945_, v_arg_1941_);
v___x_1947_ = l_Lean_Expr_app___override(v_intCastFn_1919_, v_natCastInt_1946_);
lean_inc_ref(v_e_1920_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1947_, v_e_1920_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
lean_object* v___y_1950_; uint8_t v___y_1951_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___y_1948_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_);
v___y_1950_ = _res.v0;
v___y_1951_ = _res.v1;
}
if (v___y_1951_ == 0)
{
lean_object* v___y_1952_; uint8_t v___y_1953_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_1950_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_);
v___y_1952_ = _res.v0;
v___y_1953_ = _res.v1;
}
if (v___y_1953_ == 0)
{
lean_object* v_type_1954_; lean_object* v_u_1955_; lean_object* v_ringInst_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___y_1961_; uint8_t v___y_1962_; 
v_type_1954_ = lean_ctor_get(v_ring_1918_, 1);
lean_inc_ref(v_type_1954_);
v_u_1955_ = lean_ctor_get(v_ring_1918_, 2);
lean_inc(v_u_1955_);
v_ringInst_1956_ = lean_ctor_get(v_ring_1918_, 3);
lean_inc_ref(v_ringInst_1956_);
lean_dec_ref(v_ring_1918_);
v___x_1957_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7));
v___x_1958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1958_, 0, v_u_1955_);
lean_ctor_set(v___x_1958_, 1, v___x_1942_);
v___x_1959_ = l_Lean_mkConst(v___x_1957_, v___x_1958_);
v___x_1960_ = l_Lean_mkApp3(v___x_1959_, v_type_1954_, v_ringInst_1956_, v_arg_1941_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_1920_, v_a_1921_);
v___y_1961_ = _res.v0;
v___y_1962_ = _res.v1;
}
lean_dec_ref(v_e_1920_);
if (v___y_1962_ == 0)
{
lean_object* v___x_1963_; 
lean_inc(v___y_1952_);
v___x_1963_ = l_Lean_Meta_mkExpectedPropHint(v___x_1960_, v___y_1952_);
return l_Lean_Meta_Grind_pushNewFactCore___redArg(v___y_1952_, v___x_1963_, v___y_1961_, v_a_1921_);
}
else
{
uint8_t v_tag_1966_; 
lean_dec_ref(v___x_1960_);
lean_dec(v___y_1952_);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1961_, v_tag_1966_};
return _res;
}
}
else
{
uint8_t v_tag_1967_; 
lean_dec_ref(v_arg_1941_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_ring_1918_);
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1952_, v_tag_1967_};
return _res;
}
}
else
{
uint8_t v_tag_1968_; 
lean_dec_ref(v_arg_1941_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_ring_1918_);
v_tag_1968_ = 1;
struct lean_results_1 _res = {v___y_1950_, v_tag_1968_};
return _res;
}
}
else
{
uint8_t v_tag_1969_; 
lean_dec_ref(v_arg_1941_);
lean_dec_ref(v_e_1920_);
lean_dec_ref(v_ring_1918_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___y_1948_, v_tag_1969_};
return _res;
}
}
}
}
}
v___jp_1929_:
{
lean_object* v___x_1930_; uint8_t v_tag_1931_; 
v___x_1930_ = lean_box(0);
v_tag_1931_ = 0;
struct lean_results_1 _res = {v___x_1930_, v_tag_1931_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___boxed(lean_object* v_ring_1970_, lean_object* v_intCastFn_1971_, lean_object* v_e_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v_res_1981_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_ring_1970_, v_intCastFn_1971_, v_e_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
v_res_1981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1981_, 0, _res.v0);
}
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
lean_dec(v_a_1977_);
lean_dec_ref(v_a_1976_);
lean_dec(v_a_1975_);
lean_dec_ref(v_a_1974_);
lean_dec(v_a_1973_);
return v_res_1981_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(lean_object* v_ring_1982_, lean_object* v_intCastFn_1983_, lean_object* v_e_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_ring_1982_, v_intCastFn_1983_, v_e_1984_, v_a_1985_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed(lean_object* v_ring_1998_, lean_object* v_intCastFn_1999_, lean_object* v_e_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v_res_2012_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(v_ring_1998_, v_intCastFn_1999_, v_e_2000_, v_a_2001_, v_a_2002_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_);
v_res_2012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2012_, 0, _res.v0);
}
lean_dec(v_a_2010_);
lean_dec_ref(v_a_2009_);
lean_dec(v_a_2008_);
lean_dec_ref(v_a_2007_);
lean_dec(v_a_2006_);
lean_dec_ref(v_a_2005_);
lean_dec(v_a_2004_);
lean_dec_ref(v_a_2003_);
lean_dec(v_a_2002_);
lean_dec(v_a_2001_);
return v_res_2012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0(lean_object* v_e_2013_, lean_object* v_s_2014_){
_start:
{
lean_object* v_vars_2015_; lean_object* v_varMap_2016_; lean_object* v_denote_2017_; lean_object* v_natCastSet_2018_; lean_object* v_natCasts_2019_; uint8_t v_hasIntCast_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2028_; 
v_vars_2015_ = lean_ctor_get(v_s_2014_, 0);
v_varMap_2016_ = lean_ctor_get(v_s_2014_, 1);
v_denote_2017_ = lean_ctor_get(v_s_2014_, 2);
v_natCastSet_2018_ = lean_ctor_get(v_s_2014_, 3);
v_natCasts_2019_ = lean_ctor_get(v_s_2014_, 4);
v_hasIntCast_2020_ = lean_ctor_get_uint8(v_s_2014_, sizeof(void*)*5);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_s_2014_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_2022_ = v_s_2014_;
v_isShared_2023_ = v_isSharedCheck_2028_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_natCasts_2019_);
lean_inc(v_natCastSet_2018_);
lean_inc(v_denote_2017_);
lean_inc(v_varMap_2016_);
lean_inc(v_vars_2015_);
lean_dec(v_s_2014_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2028_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2024_; lean_object* v___x_2026_; 
v___x_2024_ = l_Lean_PersistentArray_push___redArg(v_natCasts_2019_, v_e_2013_);
if (v_isShared_2023_ == 0)
{
lean_ctor_set(v___x_2022_, 4, v___x_2024_);
v___x_2026_ = v___x_2022_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_vars_2015_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v_varMap_2016_);
lean_ctor_set(v_reuseFailAlloc_2027_, 2, v_denote_2017_);
lean_ctor_set(v_reuseFailAlloc_2027_, 3, v_natCastSet_2018_);
lean_ctor_set(v_reuseFailAlloc_2027_, 4, v___x_2024_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*5, v_hasIntCast_2020_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1(lean_object* v___f_2029_, lean_object* v___f_2030_, lean_object* v_e_2031_, lean_object* v_s_2032_){
_start:
{
lean_object* v_vars_2033_; lean_object* v_varMap_2034_; lean_object* v_denote_2035_; lean_object* v_natCastSet_2036_; lean_object* v_natCasts_2037_; uint8_t v_hasIntCast_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2047_; 
v_vars_2033_ = lean_ctor_get(v_s_2032_, 0);
v_varMap_2034_ = lean_ctor_get(v_s_2032_, 1);
v_denote_2035_ = lean_ctor_get(v_s_2032_, 2);
v_natCastSet_2036_ = lean_ctor_get(v_s_2032_, 3);
v_natCasts_2037_ = lean_ctor_get(v_s_2032_, 4);
v_hasIntCast_2038_ = lean_ctor_get_uint8(v_s_2032_, sizeof(void*)*5);
v_isSharedCheck_2047_ = !lean_is_exclusive(v_s_2032_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2040_ = v_s_2032_;
v_isShared_2041_ = v_isSharedCheck_2047_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_natCasts_2037_);
lean_inc(v_natCastSet_2036_);
lean_inc(v_denote_2035_);
lean_inc(v_varMap_2034_);
lean_inc(v_vars_2033_);
lean_dec(v_s_2032_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2047_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2045_; 
v___x_2042_ = lean_box(0);
v___x_2043_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2029_, v___f_2030_, v_natCastSet_2036_, v_e_2031_, v___x_2042_);
if (v_isShared_2041_ == 0)
{
lean_ctor_set(v___x_2040_, 3, v___x_2043_);
v___x_2045_ = v___x_2040_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_vars_2033_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v_varMap_2034_);
lean_ctor_set(v_reuseFailAlloc_2046_, 2, v_denote_2035_);
lean_ctor_set(v_reuseFailAlloc_2046_, 3, v___x_2043_);
lean_ctor_set(v_reuseFailAlloc_2046_, 4, v_natCasts_2037_);
lean_ctor_set_uint8(v_reuseFailAlloc_2046_, sizeof(void*)*5, v_hasIntCast_2038_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2(lean_object* v_____do__lift_2048_, lean_object* v_e_2049_, lean_object* v_inst_2050_, lean_object* v_____do__lift_2051_){
_start:
{
lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2052_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed), 14, 3);
lean_closure_set(v___x_2052_, 0, v_____do__lift_2048_);
lean_closure_set(v___x_2052_, 1, v_____do__lift_2051_);
lean_closure_set(v___x_2052_, 2, v_e_2049_);
v___x_2053_ = lean_apply_2(v_inst_2050_, lean_box(0), v___x_2052_);
return v___x_2053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3(lean_object* v_e_2054_, lean_object* v_inst_2055_, lean_object* v_inst_2056_, lean_object* v_inst_2057_, lean_object* v_inst_2058_, lean_object* v_inst_2059_, lean_object* v_toBind_2060_, lean_object* v_____do__lift_2061_){
_start:
{
lean_object* v___f_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___f_2062_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2062_, 0, v_____do__lift_2061_);
lean_closure_set(v___f_2062_, 1, v_e_2054_);
lean_closure_set(v___f_2062_, 2, v_inst_2055_);
v___x_2063_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2056_, v_inst_2057_, v_inst_2058_, v_inst_2059_);
v___x_2064_ = lean_apply_4(v_toBind_2060_, lean_box(0), lean_box(0), v___x_2063_, v___f_2062_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(lean_object* v_modifyRingState_2065_, lean_object* v___f_2066_, lean_object* v_inst_2067_, lean_object* v_toBind_2068_, lean_object* v___f_2069_, lean_object* v_____do__lift_2070_){
_start:
{
uint8_t v_hasIntCast_2071_; 
v_hasIntCast_2071_ = lean_ctor_get_uint8(v_____do__lift_2070_, sizeof(void*)*5);
if (v_hasIntCast_2071_ == 0)
{
lean_object* v___x_2072_; 
lean_dec(v___f_2069_);
lean_dec(v_toBind_2068_);
lean_dec_ref(v_inst_2067_);
v___x_2072_ = lean_apply_1(v_modifyRingState_2065_, v___f_2066_);
return v___x_2072_;
}
else
{
lean_object* v_getRing_2073_; lean_object* v___x_2074_; 
lean_dec_ref(v___f_2066_);
lean_dec(v_modifyRingState_2065_);
v_getRing_2073_ = lean_ctor_get(v_inst_2067_, 0);
lean_inc(v_getRing_2073_);
lean_dec_ref(v_inst_2067_);
v___x_2074_ = lean_apply_4(v_toBind_2068_, lean_box(0), lean_box(0), v_getRing_2073_, v___f_2069_);
return v___x_2074_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed(lean_object* v_modifyRingState_2075_, lean_object* v___f_2076_, lean_object* v_inst_2077_, lean_object* v_toBind_2078_, lean_object* v___f_2079_, lean_object* v_____do__lift_2080_){
_start:
{
lean_object* v_res_2081_; 
v_res_2081_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(v_modifyRingState_2075_, v___f_2076_, v_inst_2077_, v_toBind_2078_, v___f_2079_, v_____do__lift_2080_);
lean_dec_ref(v_____do__lift_2080_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5(lean_object* v_toBind_2082_, lean_object* v_getRingState_2083_, lean_object* v___f_2084_, lean_object* v_____r_2085_){
_start:
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_apply_4(v_toBind_2082_, lean_box(0), lean_box(0), v_getRingState_2083_, v___f_2084_);
return v___x_2086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(lean_object* v_arg_2087_, lean_object* v_toPure_2088_, lean_object* v_modifyRingState_2089_, lean_object* v___f_2090_, lean_object* v_toBind_2091_, lean_object* v___f_2092_, lean_object* v_____do__lift_2093_){
_start:
{
lean_object* v___x_2094_; size_t v___x_2095_; size_t v___x_2096_; uint8_t v___x_2097_; 
v___x_2094_ = l_Lean_Expr_appArg_x21(v_____do__lift_2093_);
v___x_2095_ = lean_ptr_addr(v___x_2094_);
lean_dec_ref(v___x_2094_);
v___x_2096_ = lean_ptr_addr(v_arg_2087_);
v___x_2097_ = lean_usize_dec_eq(v___x_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
lean_dec(v___f_2092_);
lean_dec(v_toBind_2091_);
lean_dec_ref(v___f_2090_);
lean_dec(v_modifyRingState_2089_);
v___x_2098_ = lean_box(0);
v___x_2099_ = lean_apply_2(v_toPure_2088_, lean_box(0), v___x_2098_);
return v___x_2099_;
}
else
{
lean_object* v___x_2100_; lean_object* v___x_2101_; 
lean_dec(v_toPure_2088_);
v___x_2100_ = lean_apply_1(v_modifyRingState_2089_, v___f_2090_);
v___x_2101_ = lean_apply_4(v_toBind_2091_, lean_box(0), lean_box(0), v___x_2100_, v___f_2092_);
return v___x_2101_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed(lean_object* v_arg_2102_, lean_object* v_toPure_2103_, lean_object* v_modifyRingState_2104_, lean_object* v___f_2105_, lean_object* v_toBind_2106_, lean_object* v___f_2107_, lean_object* v_____do__lift_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(v_arg_2102_, v_toPure_2103_, v_modifyRingState_2104_, v___f_2105_, v_toBind_2106_, v___f_2107_, v_____do__lift_2108_);
lean_dec_ref(v_____do__lift_2108_);
lean_dec_ref(v_arg_2102_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7(lean_object* v___f_2110_, lean_object* v___f_2111_, lean_object* v_e_2112_, lean_object* v_inst_2113_, lean_object* v_inst_2114_, lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v_toBind_2117_, lean_object* v___f_2118_, lean_object* v_toPure_2119_, lean_object* v_____do__lift_2120_){
_start:
{
lean_object* v_natCastSet_2121_; uint8_t v___x_2122_; 
v_natCastSet_2121_ = lean_ctor_get(v_____do__lift_2120_, 3);
lean_inc_ref(v_natCastSet_2121_);
lean_dec_ref(v_____do__lift_2120_);
v___x_2122_ = l_Lean_PersistentHashMap_contains___redArg(v___f_2110_, v___f_2111_, v_natCastSet_2121_, v_e_2112_);
if (v___x_2122_ == 0)
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
lean_dec(v_toPure_2119_);
v___x_2123_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2113_, v_inst_2114_, v_inst_2115_, v_inst_2116_);
v___x_2124_ = lean_apply_4(v_toBind_2117_, lean_box(0), lean_box(0), v___x_2123_, v___f_2118_);
return v___x_2124_;
}
else
{
lean_object* v___x_2125_; lean_object* v___x_2126_; 
lean_dec(v___f_2118_);
lean_dec(v_toBind_2117_);
lean_dec_ref(v_inst_2116_);
lean_dec_ref(v_inst_2115_);
lean_dec_ref(v_inst_2114_);
lean_dec(v_inst_2113_);
v___x_2125_ = lean_box(0);
v___x_2126_ = lean_apply_2(v_toPure_2119_, lean_box(0), v___x_2125_);
return v___x_2126_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0(void){
_start:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2127_ = lean_unsigned_to_nat(32u);
v___x_2128_ = lean_mk_empty_array_with_capacity(v___x_2127_);
v___x_2129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
return v___x_2129_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1(void){
_start:
{
size_t v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2130_ = ((size_t)5ULL);
v___x_2131_ = lean_unsigned_to_nat(0u);
v___x_2132_ = lean_unsigned_to_nat(32u);
v___x_2133_ = lean_mk_empty_array_with_capacity(v___x_2132_);
v___x_2134_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0);
v___x_2135_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2135_, 0, v___x_2134_);
lean_ctor_set(v___x_2135_, 1, v___x_2133_);
lean_ctor_set(v___x_2135_, 2, v___x_2131_);
lean_ctor_set(v___x_2135_, 3, v___x_2131_);
lean_ctor_set_usize(v___x_2135_, 4, v___x_2130_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(uint8_t v___x_2136_, lean_object* v_s_2137_){
_start:
{
lean_object* v_vars_2138_; lean_object* v_varMap_2139_; lean_object* v_denote_2140_; lean_object* v_natCastSet_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2149_; 
v_vars_2138_ = lean_ctor_get(v_s_2137_, 0);
v_varMap_2139_ = lean_ctor_get(v_s_2137_, 1);
v_denote_2140_ = lean_ctor_get(v_s_2137_, 2);
v_natCastSet_2141_ = lean_ctor_get(v_s_2137_, 3);
v_isSharedCheck_2149_ = !lean_is_exclusive(v_s_2137_);
if (v_isSharedCheck_2149_ == 0)
{
lean_object* v_unused_2150_; 
v_unused_2150_ = lean_ctor_get(v_s_2137_, 4);
lean_dec(v_unused_2150_);
v___x_2143_ = v_s_2137_;
v_isShared_2144_ = v_isSharedCheck_2149_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_natCastSet_2141_);
lean_inc(v_denote_2140_);
lean_inc(v_varMap_2139_);
lean_inc(v_vars_2138_);
lean_dec(v_s_2137_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2149_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2145_; lean_object* v___x_2147_; 
v___x_2145_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 4, v___x_2145_);
v___x_2147_ = v___x_2143_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v_vars_2138_);
lean_ctor_set(v_reuseFailAlloc_2148_, 1, v_varMap_2139_);
lean_ctor_set(v_reuseFailAlloc_2148_, 2, v_denote_2140_);
lean_ctor_set(v_reuseFailAlloc_2148_, 3, v_natCastSet_2141_);
lean_ctor_set(v_reuseFailAlloc_2148_, 4, v___x_2145_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
lean_ctor_set_uint8(v___x_2147_, sizeof(void*)*5, v___x_2136_);
return v___x_2147_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed(lean_object* v___x_2151_, lean_object* v_s_2152_){
_start:
{
uint8_t v___x_1155__boxed_2153_; lean_object* v_res_2154_; 
v___x_1155__boxed_2153_ = lean_unbox(v___x_2151_);
v_res_2154_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(v___x_1155__boxed_2153_, v_s_2152_);
return v_res_2154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9(lean_object* v_ring_2155_, lean_object* v_intCastFn_2156_, lean_object* v_inst_2157_, lean_object* v_e_2158_){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed), 14, 3);
lean_closure_set(v___x_2159_, 0, v_ring_2155_);
lean_closure_set(v___x_2159_, 1, v_intCastFn_2156_);
lean_closure_set(v___x_2159_, 2, v_e_2158_);
v___x_2160_ = lean_apply_2(v_inst_2157_, lean_box(0), v___x_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10(lean_object* v_ring_2161_, lean_object* v_inst_2162_, lean_object* v_inst_2163_, lean_object* v_natCasts_2164_, lean_object* v_intCastFn_2165_){
_start:
{
lean_object* v___f_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___f_2166_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9), 4, 3);
lean_closure_set(v___f_2166_, 0, v_ring_2161_);
lean_closure_set(v___f_2166_, 1, v_intCastFn_2165_);
lean_closure_set(v___f_2166_, 2, v_inst_2162_);
v___x_2167_ = lean_unsigned_to_nat(0u);
v___x_2168_ = l_Lean_PersistentArray_forM___redArg(v_inst_2163_, v_natCasts_2164_, v___f_2166_, v___x_2167_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11(lean_object* v_inst_2169_, lean_object* v_inst_2170_, lean_object* v_natCasts_2171_, lean_object* v_toBind_2172_, lean_object* v___x_2173_, lean_object* v_ring_2174_){
_start:
{
lean_object* v___f_2175_; lean_object* v___x_2176_; 
v___f_2175_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10), 5, 4);
lean_closure_set(v___f_2175_, 0, v_ring_2174_);
lean_closure_set(v___f_2175_, 1, v_inst_2169_);
lean_closure_set(v___f_2175_, 2, v_inst_2170_);
lean_closure_set(v___f_2175_, 3, v_natCasts_2171_);
v___x_2176_ = lean_apply_4(v_toBind_2172_, lean_box(0), lean_box(0), v___x_2173_, v___f_2175_);
return v___x_2176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12(lean_object* v_inst_2177_, lean_object* v_toBind_2178_, lean_object* v___f_2179_, lean_object* v_____r_2180_){
_start:
{
lean_object* v_getRing_2181_; lean_object* v___x_2182_; 
v_getRing_2181_ = lean_ctor_get(v_inst_2177_, 0);
lean_inc(v_getRing_2181_);
lean_dec_ref(v_inst_2177_);
v___x_2182_ = lean_apply_4(v_toBind_2178_, lean_box(0), lean_box(0), v_getRing_2181_, v___f_2179_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13(lean_object* v_inst_2183_, lean_object* v_inst_2184_, lean_object* v_toBind_2185_, lean_object* v___x_2186_, lean_object* v_inst_2187_, lean_object* v_modifyRingState_2188_, lean_object* v___f_2189_, lean_object* v_____do__lift_2190_){
_start:
{
lean_object* v_natCasts_2191_; lean_object* v___f_2192_; lean_object* v___f_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v_natCasts_2191_ = lean_ctor_get(v_____do__lift_2190_, 4);
lean_inc_ref(v_natCasts_2191_);
lean_dec_ref(v_____do__lift_2190_);
lean_inc_n(v_toBind_2185_, 2);
v___f_2192_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11), 6, 5);
lean_closure_set(v___f_2192_, 0, v_inst_2183_);
lean_closure_set(v___f_2192_, 1, v_inst_2184_);
lean_closure_set(v___f_2192_, 2, v_natCasts_2191_);
lean_closure_set(v___f_2192_, 3, v_toBind_2185_);
lean_closure_set(v___f_2192_, 4, v___x_2186_);
v___f_2193_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12), 4, 3);
lean_closure_set(v___f_2193_, 0, v_inst_2187_);
lean_closure_set(v___f_2193_, 1, v_toBind_2185_);
lean_closure_set(v___f_2193_, 2, v___f_2192_);
v___x_2194_ = lean_apply_1(v_modifyRingState_2188_, v___f_2189_);
v___x_2195_ = lean_apply_4(v_toBind_2185_, lean_box(0), lean_box(0), v___x_2194_, v___f_2193_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(lean_object* v_arg_2196_, lean_object* v_toPure_2197_, lean_object* v_toBind_2198_, lean_object* v_getRingState_2199_, lean_object* v___f_2200_, lean_object* v_____do__lift_2201_){
_start:
{
lean_object* v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; uint8_t v___x_2205_; 
v___x_2202_ = l_Lean_Expr_appArg_x21(v_____do__lift_2201_);
v___x_2203_ = lean_ptr_addr(v___x_2202_);
lean_dec_ref(v___x_2202_);
v___x_2204_ = lean_ptr_addr(v_arg_2196_);
v___x_2205_ = lean_usize_dec_eq(v___x_2203_, v___x_2204_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; lean_object* v___x_2207_; 
lean_dec(v___f_2200_);
lean_dec(v_getRingState_2199_);
lean_dec(v_toBind_2198_);
v___x_2206_ = lean_box(0);
v___x_2207_ = lean_apply_2(v_toPure_2197_, lean_box(0), v___x_2206_);
return v___x_2207_;
}
else
{
lean_object* v___x_2208_; 
lean_dec(v_toPure_2197_);
v___x_2208_ = lean_apply_4(v_toBind_2198_, lean_box(0), lean_box(0), v_getRingState_2199_, v___f_2200_);
return v___x_2208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed(lean_object* v_arg_2209_, lean_object* v_toPure_2210_, lean_object* v_toBind_2211_, lean_object* v_getRingState_2212_, lean_object* v___f_2213_, lean_object* v_____do__lift_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(v_arg_2209_, v_toPure_2210_, v_toBind_2211_, v_getRingState_2212_, v___f_2213_, v_____do__lift_2214_);
lean_dec_ref(v_____do__lift_2214_);
lean_dec_ref(v_arg_2209_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(lean_object* v_arg_2216_, lean_object* v_inst_2217_, lean_object* v_inst_2218_, lean_object* v_inst_2219_, lean_object* v_inst_2220_, lean_object* v_inst_2221_, lean_object* v_toBind_2222_, lean_object* v_modifyRingState_2223_, lean_object* v___f_2224_, lean_object* v_arg_2225_, lean_object* v_toPure_2226_, lean_object* v_getRingState_2227_, lean_object* v_____do__lift_2228_){
_start:
{
uint8_t v_hasIntCast_2229_; 
v_hasIntCast_2229_ = lean_ctor_get_uint8(v_____do__lift_2228_, sizeof(void*)*5);
if (v_hasIntCast_2229_ == 0)
{
lean_object* v___x_2230_; 
v___x_2230_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_2216_);
if (!lean_is_scalar(v___x_2230_))
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_dec_ref_known(v___x_2230_, 1);
lean_dec(v_getRingState_2227_);
lean_dec_ref(v_arg_2225_);
lean_dec_ref(v___f_2224_);
lean_dec(v_modifyRingState_2223_);
lean_dec(v_toBind_2222_);
lean_dec(v_inst_2221_);
lean_dec_ref(v_inst_2220_);
lean_dec_ref(v_inst_2219_);
lean_dec_ref(v_inst_2218_);
lean_dec(v_inst_2217_);
v___x_2235_ = lean_box(0);
v___x_2236_ = lean_apply_2(v_toPure_2226_, lean_box(0), v___x_2235_);
return v___x_2236_;
}
else
{
lean_object* v___x_2231_; lean_object* v___f_2232_; lean_object* v___f_2233_; lean_object* v___x_2234_; 
lean_inc_ref(v_inst_2220_);
lean_inc_ref(v_inst_2218_);
v___x_2231_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2217_, v_inst_2218_, v_inst_2219_, v_inst_2220_);
lean_inc(v___x_2231_);
lean_inc_n(v_toBind_2222_, 2);
v___f_2232_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13), 8, 7);
lean_closure_set(v___f_2232_, 0, v_inst_2221_);
lean_closure_set(v___f_2232_, 1, v_inst_2218_);
lean_closure_set(v___f_2232_, 2, v_toBind_2222_);
lean_closure_set(v___f_2232_, 3, v___x_2231_);
lean_closure_set(v___f_2232_, 4, v_inst_2220_);
lean_closure_set(v___f_2232_, 5, v_modifyRingState_2223_);
lean_closure_set(v___f_2232_, 6, v___f_2224_);
v___f_2233_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed), 6, 5);
lean_closure_set(v___f_2233_, 0, v_arg_2225_);
lean_closure_set(v___f_2233_, 1, v_toPure_2226_);
lean_closure_set(v___f_2233_, 2, v_toBind_2222_);
lean_closure_set(v___f_2233_, 3, v_getRingState_2227_);
lean_closure_set(v___f_2233_, 4, v___f_2232_);
v___x_2234_ = lean_apply_4(v_toBind_2222_, lean_box(0), lean_box(0), v___x_2231_, v___f_2233_);
return v___x_2234_;
}
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
lean_dec(v_getRingState_2227_);
lean_dec_ref(v_arg_2225_);
lean_dec_ref(v___f_2224_);
lean_dec(v_modifyRingState_2223_);
lean_dec(v_toBind_2222_);
lean_dec(v_inst_2221_);
lean_dec_ref(v_inst_2220_);
lean_dec_ref(v_inst_2219_);
lean_dec_ref(v_inst_2218_);
lean_dec(v_inst_2217_);
v___x_2237_ = lean_box(0);
v___x_2238_ = lean_apply_2(v_toPure_2226_, lean_box(0), v___x_2237_);
return v___x_2238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed(lean_object* v_arg_2239_, lean_object* v_inst_2240_, lean_object* v_inst_2241_, lean_object* v_inst_2242_, lean_object* v_inst_2243_, lean_object* v_inst_2244_, lean_object* v_toBind_2245_, lean_object* v_modifyRingState_2246_, lean_object* v___f_2247_, lean_object* v_arg_2248_, lean_object* v_toPure_2249_, lean_object* v_getRingState_2250_, lean_object* v_____do__lift_2251_){
_start:
{
lean_object* v_res_2252_; 
v_res_2252_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(v_arg_2239_, v_inst_2240_, v_inst_2241_, v_inst_2242_, v_inst_2243_, v_inst_2244_, v_toBind_2245_, v_modifyRingState_2246_, v___f_2247_, v_arg_2248_, v_toPure_2249_, v_getRingState_2250_, v_____do__lift_2251_);
lean_dec_ref(v_____do__lift_2251_);
lean_dec_ref(v_arg_2239_);
return v_res_2252_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(lean_object* v_toPure_2253_, lean_object* v_inst_2254_, lean_object* v___f_2255_, lean_object* v_inst_2256_, lean_object* v_toBind_2257_, lean_object* v___f_2258_, lean_object* v___f_2259_, lean_object* v___f_2260_, lean_object* v___f_2261_, lean_object* v_e_2262_, lean_object* v_inst_2263_, lean_object* v_inst_2264_, lean_object* v_inst_2265_, lean_object* v_inst_2266_, lean_object* v_____x_2267_){
_start:
{
lean_object* v___x_2271_; uint8_t v___x_2272_; 
v___x_2271_ = l_Lean_Expr_cleanupAnnotations(v_____x_2267_);
v___x_2272_ = l_Lean_Expr_isApp(v___x_2271_);
if (v___x_2272_ == 0)
{
lean_dec_ref(v___x_2271_);
lean_dec(v_inst_2266_);
lean_dec_ref(v_inst_2265_);
lean_dec_ref(v_inst_2264_);
lean_dec(v_inst_2263_);
lean_dec_ref(v_e_2262_);
lean_dec_ref(v___f_2261_);
lean_dec_ref(v___f_2260_);
lean_dec_ref(v___f_2259_);
lean_dec(v___f_2258_);
lean_dec(v_toBind_2257_);
lean_dec_ref(v_inst_2256_);
lean_dec_ref(v___f_2255_);
lean_dec_ref(v_inst_2254_);
goto v___jp_2268_;
}
else
{
lean_object* v___x_2273_; uint8_t v___x_2274_; 
v___x_2273_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2271_);
v___x_2274_ = l_Lean_Expr_isApp(v___x_2273_);
if (v___x_2274_ == 0)
{
lean_dec_ref(v___x_2273_);
lean_dec_ref(v___x_2271_);
lean_dec(v_inst_2266_);
lean_dec_ref(v_inst_2265_);
lean_dec_ref(v_inst_2264_);
lean_dec(v_inst_2263_);
lean_dec_ref(v_e_2262_);
lean_dec_ref(v___f_2261_);
lean_dec_ref(v___f_2260_);
lean_dec_ref(v___f_2259_);
lean_dec(v___f_2258_);
lean_dec(v_toBind_2257_);
lean_dec_ref(v_inst_2256_);
lean_dec_ref(v___f_2255_);
lean_dec_ref(v_inst_2254_);
goto v___jp_2268_;
}
else
{
lean_object* v___x_2275_; uint8_t v___x_2276_; 
v___x_2275_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2273_);
v___x_2276_ = l_Lean_Expr_isApp(v___x_2275_);
if (v___x_2276_ == 0)
{
lean_dec_ref(v___x_2275_);
lean_dec_ref(v___x_2273_);
lean_dec_ref(v___x_2271_);
lean_dec(v_inst_2266_);
lean_dec_ref(v_inst_2265_);
lean_dec_ref(v_inst_2264_);
lean_dec(v_inst_2263_);
lean_dec_ref(v_e_2262_);
lean_dec_ref(v___f_2261_);
lean_dec_ref(v___f_2260_);
lean_dec_ref(v___f_2259_);
lean_dec(v___f_2258_);
lean_dec(v_toBind_2257_);
lean_dec_ref(v_inst_2256_);
lean_dec_ref(v___f_2255_);
lean_dec_ref(v_inst_2254_);
goto v___jp_2268_;
}
else
{
lean_object* v_arg_2277_; lean_object* v_arg_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; uint8_t v___x_2281_; 
v_arg_2277_ = lean_ctor_get(v___x_2271_, 1);
lean_inc_ref(v_arg_2277_);
lean_dec_ref(v___x_2271_);
v_arg_2278_ = lean_ctor_get(v___x_2273_, 1);
lean_inc_ref(v_arg_2278_);
lean_dec_ref(v___x_2273_);
v___x_2279_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2275_);
lean_dec_ref(v___x_2275_);
v___x_2280_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_2281_ = l_Lean_Expr_isConstOf(v___x_2279_, v___x_2280_);
if (v___x_2281_ == 0)
{
lean_object* v___x_2282_; uint8_t v___x_2283_; 
lean_dec(v_inst_2266_);
v___x_2282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2283_ = l_Lean_Expr_isConstOf(v___x_2279_, v___x_2282_);
lean_dec_ref(v___x_2279_);
if (v___x_2283_ == 0)
{
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_arg_2277_);
lean_dec_ref(v_inst_2265_);
lean_dec_ref(v_inst_2264_);
lean_dec(v_inst_2263_);
lean_dec_ref(v_e_2262_);
lean_dec_ref(v___f_2261_);
lean_dec_ref(v___f_2260_);
lean_dec_ref(v___f_2259_);
lean_dec(v___f_2258_);
lean_dec(v_toBind_2257_);
lean_dec_ref(v_inst_2256_);
lean_dec_ref(v___f_2255_);
lean_dec_ref(v_inst_2254_);
goto v___jp_2268_;
}
else
{
uint8_t v___x_2284_; 
v___x_2284_ = l_Lean_Meta_Sym_isNatValue(v_arg_2277_);
lean_dec_ref(v_arg_2277_);
if (v___x_2284_ == 0)
{
lean_object* v_getRingState_2285_; lean_object* v_modifyRingState_2286_; lean_object* v___f_2287_; lean_object* v___f_2288_; lean_object* v___f_2289_; lean_object* v___f_2290_; lean_object* v___x_2291_; 
v_getRingState_2285_ = lean_ctor_get(v_inst_2254_, 0);
lean_inc_n(v_getRingState_2285_, 2);
v_modifyRingState_2286_ = lean_ctor_get(v_inst_2254_, 1);
lean_inc_n(v_modifyRingState_2286_, 2);
lean_dec_ref(v_inst_2254_);
lean_inc_n(v_toBind_2257_, 4);
lean_inc_ref(v_inst_2256_);
v___f_2287_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2287_, 0, v_modifyRingState_2286_);
lean_closure_set(v___f_2287_, 1, v___f_2255_);
lean_closure_set(v___f_2287_, 2, v_inst_2256_);
lean_closure_set(v___f_2287_, 3, v_toBind_2257_);
lean_closure_set(v___f_2287_, 4, v___f_2258_);
v___f_2288_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5), 4, 3);
lean_closure_set(v___f_2288_, 0, v_toBind_2257_);
lean_closure_set(v___f_2288_, 1, v_getRingState_2285_);
lean_closure_set(v___f_2288_, 2, v___f_2287_);
lean_inc(v_toPure_2253_);
v___f_2289_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed), 7, 6);
lean_closure_set(v___f_2289_, 0, v_arg_2278_);
lean_closure_set(v___f_2289_, 1, v_toPure_2253_);
lean_closure_set(v___f_2289_, 2, v_modifyRingState_2286_);
lean_closure_set(v___f_2289_, 3, v___f_2259_);
lean_closure_set(v___f_2289_, 4, v_toBind_2257_);
lean_closure_set(v___f_2289_, 5, v___f_2288_);
v___f_2290_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7), 11, 10);
lean_closure_set(v___f_2290_, 0, v___f_2260_);
lean_closure_set(v___f_2290_, 1, v___f_2261_);
lean_closure_set(v___f_2290_, 2, v_e_2262_);
lean_closure_set(v___f_2290_, 3, v_inst_2263_);
lean_closure_set(v___f_2290_, 4, v_inst_2264_);
lean_closure_set(v___f_2290_, 5, v_inst_2265_);
lean_closure_set(v___f_2290_, 6, v_inst_2256_);
lean_closure_set(v___f_2290_, 7, v_toBind_2257_);
lean_closure_set(v___f_2290_, 8, v___f_2289_);
lean_closure_set(v___f_2290_, 9, v_toPure_2253_);
v___x_2291_ = lean_apply_4(v_toBind_2257_, lean_box(0), lean_box(0), v_getRingState_2285_, v___f_2290_);
return v___x_2291_;
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2293_; 
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_inst_2265_);
lean_dec_ref(v_inst_2264_);
lean_dec(v_inst_2263_);
lean_dec_ref(v_e_2262_);
lean_dec_ref(v___f_2261_);
lean_dec_ref(v___f_2260_);
lean_dec_ref(v___f_2259_);
lean_dec(v___f_2258_);
lean_dec(v_toBind_2257_);
lean_dec_ref(v_inst_2256_);
lean_dec_ref(v___f_2255_);
lean_dec_ref(v_inst_2254_);
v___x_2292_ = lean_box(0);
v___x_2293_ = lean_apply_2(v_toPure_2253_, lean_box(0), v___x_2292_);
return v___x_2293_;
}
}
}
else
{
lean_object* v_getRingState_2294_; lean_object* v_modifyRingState_2295_; lean_object* v___x_2296_; lean_object* v___f_2297_; lean_object* v___f_2298_; lean_object* v___x_2299_; 
lean_dec_ref(v___x_2279_);
lean_dec_ref(v_e_2262_);
lean_dec_ref(v___f_2261_);
lean_dec_ref(v___f_2260_);
lean_dec_ref(v___f_2259_);
lean_dec(v___f_2258_);
lean_dec_ref(v___f_2255_);
v_getRingState_2294_ = lean_ctor_get(v_inst_2254_, 0);
lean_inc_n(v_getRingState_2294_, 2);
v_modifyRingState_2295_ = lean_ctor_get(v_inst_2254_, 1);
lean_inc(v_modifyRingState_2295_);
lean_dec_ref(v_inst_2254_);
v___x_2296_ = lean_box(v___x_2281_);
v___f_2297_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_2297_, 0, v___x_2296_);
lean_inc(v_toBind_2257_);
v___f_2298_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed), 13, 12);
lean_closure_set(v___f_2298_, 0, v_arg_2277_);
lean_closure_set(v___f_2298_, 1, v_inst_2263_);
lean_closure_set(v___f_2298_, 2, v_inst_2264_);
lean_closure_set(v___f_2298_, 3, v_inst_2265_);
lean_closure_set(v___f_2298_, 4, v_inst_2256_);
lean_closure_set(v___f_2298_, 5, v_inst_2266_);
lean_closure_set(v___f_2298_, 6, v_toBind_2257_);
lean_closure_set(v___f_2298_, 7, v_modifyRingState_2295_);
lean_closure_set(v___f_2298_, 8, v___f_2297_);
lean_closure_set(v___f_2298_, 9, v_arg_2278_);
lean_closure_set(v___f_2298_, 10, v_toPure_2253_);
lean_closure_set(v___f_2298_, 11, v_getRingState_2294_);
v___x_2299_ = lean_apply_4(v_toBind_2257_, lean_box(0), lean_box(0), v_getRingState_2294_, v___f_2298_);
return v___x_2299_;
}
}
}
}
v___jp_2268_:
{
lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2269_ = lean_box(0);
v___x_2270_ = lean_apply_2(v_toPure_2253_, lean_box(0), v___x_2269_);
return v___x_2270_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed(lean_object* v_toPure_2300_, lean_object* v_inst_2301_, lean_object* v___f_2302_, lean_object* v_inst_2303_, lean_object* v_toBind_2304_, lean_object* v___f_2305_, lean_object* v___f_2306_, lean_object* v___f_2307_, lean_object* v___f_2308_, lean_object* v_e_2309_, lean_object* v_inst_2310_, lean_object* v_inst_2311_, lean_object* v_inst_2312_, lean_object* v_inst_2313_, lean_object* v_____x_2314_){
_start:
{
lean_object* v_res_2315_; 
v_res_2315_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(v_toPure_2300_, v_inst_2301_, v___f_2302_, v_inst_2303_, v_toBind_2304_, v___f_2305_, v___f_2306_, v___f_2307_, v___f_2308_, v_e_2309_, v_inst_2310_, v_inst_2311_, v_inst_2312_, v_inst_2313_, v_____x_2314_);
lean_dec_ref(v_____x_2314_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(lean_object* v_inst_2318_, lean_object* v_inst_2319_, lean_object* v_inst_2320_, lean_object* v_inst_2321_, lean_object* v_inst_2322_, lean_object* v_inst_2323_, lean_object* v_e_2324_){
_start:
{
lean_object* v_toApplicative_2325_; lean_object* v_toBind_2326_; lean_object* v_toPure_2327_; lean_object* v___f_2328_; lean_object* v___f_2329_; lean_object* v___f_2330_; lean_object* v___f_2331_; lean_object* v___f_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___f_2335_; lean_object* v___x_2336_; 
v_toApplicative_2325_ = lean_ctor_get(v_inst_2320_, 0);
v_toBind_2326_ = lean_ctor_get(v_inst_2320_, 1);
lean_inc_n(v_toBind_2326_, 3);
v_toPure_2327_ = lean_ctor_get(v_toApplicative_2325_, 1);
lean_inc(v_toPure_2327_);
lean_inc_ref_n(v_e_2324_, 4);
v___f_2328_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2328_, 0, v_e_2324_);
v___f_2329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__0));
v___f_2330_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__1));
v___f_2331_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2331_, 0, v___f_2329_);
lean_closure_set(v___f_2331_, 1, v___f_2330_);
lean_closure_set(v___f_2331_, 2, v_e_2324_);
lean_inc_ref(v_inst_2322_);
lean_inc_ref(v_inst_2321_);
lean_inc_ref(v_inst_2320_);
lean_inc_n(v_inst_2319_, 2);
lean_inc(v_inst_2318_);
v___f_2332_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2332_, 0, v_e_2324_);
lean_closure_set(v___f_2332_, 1, v_inst_2318_);
lean_closure_set(v___f_2332_, 2, v_inst_2319_);
lean_closure_set(v___f_2332_, 3, v_inst_2320_);
lean_closure_set(v___f_2332_, 4, v_inst_2321_);
lean_closure_set(v___f_2332_, 5, v_inst_2322_);
lean_closure_set(v___f_2332_, 6, v_toBind_2326_);
v___x_2333_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_2333_, 0, v_e_2324_);
v___x_2334_ = lean_apply_2(v_inst_2319_, lean_box(0), v___x_2333_);
v___f_2335_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed), 15, 14);
lean_closure_set(v___f_2335_, 0, v_toPure_2327_);
lean_closure_set(v___f_2335_, 1, v_inst_2323_);
lean_closure_set(v___f_2335_, 2, v___f_2328_);
lean_closure_set(v___f_2335_, 3, v_inst_2322_);
lean_closure_set(v___f_2335_, 4, v_toBind_2326_);
lean_closure_set(v___f_2335_, 5, v___f_2332_);
lean_closure_set(v___f_2335_, 6, v___f_2331_);
lean_closure_set(v___f_2335_, 7, v___f_2329_);
lean_closure_set(v___f_2335_, 8, v___f_2330_);
lean_closure_set(v___f_2335_, 9, v_e_2324_);
lean_closure_set(v___f_2335_, 10, v_inst_2319_);
lean_closure_set(v___f_2335_, 11, v_inst_2320_);
lean_closure_set(v___f_2335_, 12, v_inst_2321_);
lean_closure_set(v___f_2335_, 13, v_inst_2318_);
v___x_2336_ = lean_apply_4(v_toBind_2326_, lean_box(0), lean_box(0), v___x_2334_, v___f_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(lean_object* v_m_2337_, lean_object* v_inst_2338_, lean_object* v_inst_2339_, lean_object* v_inst_2340_, lean_object* v_inst_2341_, lean_object* v_inst_2342_, lean_object* v_inst_2343_, lean_object* v_inst_2344_, lean_object* v_e_2345_){
_start:
{
lean_object* v___x_2346_; 
v___x_2346_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(v_inst_2338_, v_inst_2339_, v_inst_2341_, v_inst_2342_, v_inst_2343_, v_inst_2344_, v_e_2345_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___boxed(lean_object* v_m_2347_, lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_inst_2351_, lean_object* v_inst_2352_, lean_object* v_inst_2353_, lean_object* v_inst_2354_, lean_object* v_e_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(v_m_2347_, v_inst_2348_, v_inst_2349_, v_inst_2350_, v_inst_2351_, v_inst_2352_, v_inst_2353_, v_inst_2354_, v_e_2355_);
lean_dec_ref(v_inst_2350_);
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_as_2359_, size_t v_i_2360_, size_t v_stop_2361_, lean_object* v_b_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
uint8_t v___x_2371_; 
v___x_2371_ = lean_usize_dec_eq(v_i_2360_, v_stop_2361_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; lean_object* v___y_2373_; uint8_t v___y_2374_; 
v___x_2372_ = lean_array_uget_borrowed(v_as_2359_, v_i_2360_);
lean_inc(v___x_2372_);
lean_inc_ref(v_a_2358_);
lean_inc_ref(v_a_2357_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_a_2357_, v_a_2358_, v___x_2372_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_);
v___y_2373_ = _res.v0;
v___y_2374_ = _res.v1;
}
if (v___y_2374_ == 0)
{
size_t v___x_2375_; size_t v___x_2376_; 
v___x_2375_ = ((size_t)1ULL);
v___x_2376_ = lean_usize_add(v_i_2360_, v___x_2375_);
v_i_2360_ = v___x_2376_;
v_b_2362_ = v___y_2373_;
goto _start;
}
else
{
lean_dec_ref(v_a_2358_);
lean_dec_ref(v_a_2357_);
struct lean_results_1 _res = {v___y_2373_, v___y_2374_};
return _res;
}
}
else
{
uint8_t v_tag_2379_; 
lean_dec_ref(v_a_2358_);
lean_dec_ref(v_a_2357_);
v_tag_2379_ = 0;
struct lean_results_1 _res = {v_b_2362_, v_tag_2379_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg___boxed(lean_object* v_a_2380_, lean_object* v_a_2381_, lean_object* v_as_2382_, lean_object* v_i_2383_, lean_object* v_stop_2384_, lean_object* v_b_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
size_t v_i_boxed_2394_; size_t v_stop_boxed_2395_; lean_object* v_res_2396_; 
v_i_boxed_2394_ = lean_unbox_usize(v_i_2383_);
lean_dec(v_i_2383_);
v_stop_boxed_2395_ = lean_unbox_usize(v_stop_2384_);
lean_dec(v_stop_2384_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2380_, v_a_2381_, v_as_2382_, v_i_boxed_2394_, v_stop_boxed_2395_, v_b_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v_res_2396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2396_, 0, _res.v0);
}
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v___y_2390_);
lean_dec_ref(v___y_2389_);
lean_dec(v___y_2388_);
lean_dec_ref(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec_ref(v_as_2382_);
return v_res_2396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_x_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
if (lean_ptr_tag(v_x_2399_) == 0)
{
lean_object* v_cs_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; uint8_t v___x_2416_; 
v_cs_2412_ = lean_ctor_get(v_x_2399_, 0);
v___x_2413_ = lean_unsigned_to_nat(0u);
v___x_2414_ = lean_array_get_size(v_cs_2412_);
v___x_2415_ = lean_box(0);
v___x_2416_ = lean_nat_dec_lt(v___x_2413_, v___x_2414_);
if (v___x_2416_ == 0)
{
uint8_t v_tag_2417_; 
lean_dec_ref(v_a_2398_);
lean_dec_ref(v_a_2397_);
v_tag_2417_ = 0;
struct lean_results_1 _res = {v___x_2415_, v_tag_2417_};
return _res;
}
else
{
size_t v___x_2418_; size_t v___x_2419_; 
v___x_2418_ = ((size_t)0ULL);
v___x_2419_ = lean_usize_of_nat(v___x_2414_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2397_, v_a_2398_, v_cs_2412_, v___x_2418_, v___x_2419_, v___x_2415_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_);
}
}
else
{
lean_object* v_vs_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; uint8_t v___x_2426_; 
v_vs_2422_ = lean_ctor_get(v_x_2399_, 0);
v___x_2423_ = lean_unsigned_to_nat(0u);
v___x_2424_ = lean_array_get_size(v_vs_2422_);
v___x_2425_ = lean_box(0);
v___x_2426_ = lean_nat_dec_lt(v___x_2423_, v___x_2424_);
if (v___x_2426_ == 0)
{
uint8_t v_tag_2427_; 
lean_dec_ref(v_a_2398_);
lean_dec_ref(v_a_2397_);
v_tag_2427_ = 0;
struct lean_results_1 _res = {v___x_2425_, v_tag_2427_};
return _res;
}
else
{
size_t v___x_2428_; size_t v___x_2429_; 
v___x_2428_ = ((size_t)0ULL);
v___x_2429_ = lean_usize_of_nat(v___x_2424_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2397_, v_a_2398_, v_vs_2422_, v___x_2428_, v___x_2429_, v___x_2425_, v___y_2401_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_as_2434_, size_t v_i_2435_, size_t v_stop_2436_, lean_object* v_b_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_){
_start:
{
uint8_t v___x_2450_; 
v___x_2450_ = lean_usize_dec_eq(v_i_2435_, v_stop_2436_);
if (v___x_2450_ == 0)
{
lean_object* v___x_2451_; lean_object* v___y_2452_; uint8_t v___y_2453_; 
v___x_2451_ = lean_array_uget_borrowed(v_as_2434_, v_i_2435_);
lean_inc_ref(v_a_2433_);
lean_inc_ref(v_a_2432_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2432_, v_a_2433_, v___x_2451_, v___y_2438_, v___y_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_);
v___y_2452_ = _res.v0;
v___y_2453_ = _res.v1;
}
if (v___y_2453_ == 0)
{
size_t v___x_2454_; size_t v___x_2455_; 
v___x_2454_ = ((size_t)1ULL);
v___x_2455_ = lean_usize_add(v_i_2435_, v___x_2454_);
v_i_2435_ = v___x_2455_;
v_b_2437_ = v___y_2452_;
goto _start;
}
else
{
lean_dec_ref(v_a_2433_);
lean_dec_ref(v_a_2432_);
struct lean_results_1 _res = {v___y_2452_, v___y_2453_};
return _res;
}
}
else
{
uint8_t v_tag_2458_; 
lean_dec_ref(v_a_2433_);
lean_dec_ref(v_a_2432_);
v_tag_2458_ = 0;
struct lean_results_1 _res = {v_b_2437_, v_tag_2458_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23___boxed(lean_object** _args){
lean_object* v_a_2459_ = _args[0];
lean_object* v_a_2460_ = _args[1];
lean_object* v_as_2461_ = _args[2];
lean_object* v_i_2462_ = _args[3];
lean_object* v_stop_2463_ = _args[4];
lean_object* v_b_2464_ = _args[5];
lean_object* v___y_2465_ = _args[6];
lean_object* v___y_2466_ = _args[7];
lean_object* v___y_2467_ = _args[8];
lean_object* v___y_2468_ = _args[9];
lean_object* v___y_2469_ = _args[10];
lean_object* v___y_2470_ = _args[11];
lean_object* v___y_2471_ = _args[12];
lean_object* v___y_2472_ = _args[13];
lean_object* v___y_2473_ = _args[14];
lean_object* v___y_2474_ = _args[15];
lean_object* v___y_2475_ = _args[16];
lean_object* v___y_2476_ = _args[17];
_start:
{
size_t v_i_boxed_2477_; size_t v_stop_boxed_2478_; lean_object* v_res_2479_; 
v_i_boxed_2477_ = lean_unbox_usize(v_i_2462_);
lean_dec(v_i_2462_);
v_stop_boxed_2478_ = lean_unbox_usize(v_stop_2463_);
lean_dec(v_stop_2463_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2459_, v_a_2460_, v_as_2461_, v_i_boxed_2477_, v_stop_boxed_2478_, v_b_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_);
v_res_2479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2479_, 0, _res.v0);
}
lean_dec(v___y_2475_);
lean_dec_ref(v___y_2474_);
lean_dec(v___y_2473_);
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec(v___y_2466_);
lean_dec(v___y_2465_);
lean_dec_ref(v_as_2461_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22___boxed(lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_x_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_){
_start:
{
lean_object* v_res_2495_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2480_, v_a_2481_, v_x_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_);
v_res_2495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2495_, 0, _res.v0);
}
lean_dec(v___y_2493_);
lean_dec_ref(v___y_2492_);
lean_dec(v___y_2491_);
lean_dec_ref(v___y_2490_);
lean_dec(v___y_2489_);
lean_dec_ref(v___y_2488_);
lean_dec(v___y_2487_);
lean_dec_ref(v___y_2486_);
lean_dec(v___y_2485_);
lean_dec(v___y_2484_);
lean_dec(v___y_2483_);
lean_dec_ref(v_x_2482_);
return v_res_2495_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0(void){
_start:
{
lean_object* v___x_2496_; 
v___x_2496_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(lean_object* v_a_2497_, lean_object* v_a_2498_, lean_object* v_x_2499_, size_t v_x_2500_, size_t v_x_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_){
_start:
{
if (lean_ptr_tag(v_x_2499_) == 0)
{
lean_object* v_cs_2514_; lean_object* v___x_2515_; size_t v___x_2516_; lean_object* v_j_2517_; lean_object* v___x_2518_; size_t v___x_2519_; size_t v___x_2520_; size_t v___x_2521_; size_t v___x_2522_; size_t v___x_2523_; size_t v___x_2524_; lean_object* v___y_2525_; uint8_t v___y_2526_; 
v_cs_2514_ = lean_ctor_get(v_x_2499_, 0);
v___x_2515_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0);
v___x_2516_ = lean_usize_shift_right(v_x_2500_, v_x_2501_);
v_j_2517_ = lean_usize_to_nat(v___x_2516_);
v___x_2518_ = lean_array_get_borrowed(v___x_2515_, v_cs_2514_, v_j_2517_);
v___x_2519_ = ((size_t)1ULL);
v___x_2520_ = lean_usize_shift_left(v___x_2519_, v_x_2501_);
v___x_2521_ = lean_usize_sub(v___x_2520_, v___x_2519_);
v___x_2522_ = lean_usize_land(v_x_2500_, v___x_2521_);
v___x_2523_ = ((size_t)5ULL);
v___x_2524_ = lean_usize_sub(v_x_2501_, v___x_2523_);
lean_inc_ref(v_a_2498_);
lean_inc_ref(v_a_2497_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2497_, v_a_2498_, v___x_2518_, v___x_2522_, v___x_2524_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_);
v___y_2525_ = _res.v0;
v___y_2526_ = _res.v1;
}
if (v___y_2526_ == 0)
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; uint8_t v___x_2531_; 
lean_dec(v___y_2525_);
v___x_2527_ = lean_unsigned_to_nat(1u);
v___x_2528_ = lean_nat_add(v_j_2517_, v___x_2527_);
lean_dec(v_j_2517_);
v___x_2529_ = lean_array_get_size(v_cs_2514_);
v___x_2530_ = lean_box(0);
v___x_2531_ = lean_nat_dec_lt(v___x_2528_, v___x_2529_);
if (v___x_2531_ == 0)
{
uint8_t v_tag_2532_; 
lean_dec(v___x_2528_);
lean_dec_ref(v_a_2498_);
lean_dec_ref(v_a_2497_);
v_tag_2532_ = 0;
struct lean_results_1 _res = {v___x_2530_, v_tag_2532_};
return _res;
}
else
{
size_t v___x_2533_; size_t v___x_2534_; 
v___x_2533_ = lean_usize_of_nat(v___x_2528_);
lean_dec(v___x_2528_);
v___x_2534_ = lean_usize_of_nat(v___x_2529_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2497_, v_a_2498_, v_cs_2514_, v___x_2533_, v___x_2534_, v___x_2530_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_);
}
}
else
{
lean_dec(v_j_2517_);
lean_dec_ref(v_a_2498_);
lean_dec_ref(v_a_2497_);
struct lean_results_1 _res = {v___y_2525_, v___y_2526_};
return _res;
}
}
else
{
lean_object* v_vs_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; 
v_vs_2537_ = lean_ctor_get(v_x_2499_, 0);
v___x_2538_ = lean_usize_to_nat(v_x_2500_);
v___x_2539_ = lean_array_get_size(v_vs_2537_);
v___x_2540_ = lean_box(0);
v___x_2541_ = lean_nat_dec_lt(v___x_2538_, v___x_2539_);
if (v___x_2541_ == 0)
{
uint8_t v_tag_2542_; 
lean_dec(v___x_2538_);
lean_dec_ref(v_a_2498_);
lean_dec_ref(v_a_2497_);
v_tag_2542_ = 0;
struct lean_results_1 _res = {v___x_2540_, v_tag_2542_};
return _res;
}
else
{
size_t v___x_2543_; size_t v___x_2544_; 
v___x_2543_ = lean_usize_of_nat(v___x_2538_);
lean_dec(v___x_2538_);
v___x_2544_ = lean_usize_of_nat(v___x_2539_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2497_, v_a_2498_, v_vs_2537_, v___x_2543_, v___x_2544_, v___x_2540_, v___y_2503_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___boxed(lean_object** _args){
lean_object* v_a_2547_ = _args[0];
lean_object* v_a_2548_ = _args[1];
lean_object* v_x_2549_ = _args[2];
lean_object* v_x_2550_ = _args[3];
lean_object* v_x_2551_ = _args[4];
lean_object* v___y_2552_ = _args[5];
lean_object* v___y_2553_ = _args[6];
lean_object* v___y_2554_ = _args[7];
lean_object* v___y_2555_ = _args[8];
lean_object* v___y_2556_ = _args[9];
lean_object* v___y_2557_ = _args[10];
lean_object* v___y_2558_ = _args[11];
lean_object* v___y_2559_ = _args[12];
lean_object* v___y_2560_ = _args[13];
lean_object* v___y_2561_ = _args[14];
lean_object* v___y_2562_ = _args[15];
lean_object* v___y_2563_ = _args[16];
_start:
{
size_t v_x_111713__boxed_2564_; size_t v_x_111714__boxed_2565_; lean_object* v_res_2566_; 
v_x_111713__boxed_2564_ = lean_unbox_usize(v_x_2550_);
lean_dec(v_x_2550_);
v_x_111714__boxed_2565_ = lean_unbox_usize(v_x_2551_);
lean_dec(v_x_2551_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2547_, v_a_2548_, v_x_2549_, v_x_111713__boxed_2564_, v_x_111714__boxed_2565_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_);
v_res_2566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2566_, 0, _res.v0);
}
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2561_);
lean_dec(v___y_2560_);
lean_dec_ref(v___y_2559_);
lean_dec(v___y_2558_);
lean_dec_ref(v___y_2557_);
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec(v___y_2553_);
lean_dec(v___y_2552_);
lean_dec_ref(v_x_2549_);
return v_res_2566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_t_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_){
_start:
{
lean_object* v_root_2582_; lean_object* v_tail_2583_; lean_object* v___y_2584_; uint8_t v___y_2585_; 
v_root_2582_ = lean_ctor_get(v_t_2569_, 0);
v_tail_2583_ = lean_ctor_get(v_t_2569_, 1);
lean_inc_ref(v_a_2568_);
lean_inc_ref(v_a_2567_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2567_, v_a_2568_, v_root_2582_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_, v___y_2579_, v___y_2580_);
v___y_2584_ = _res.v0;
v___y_2585_ = _res.v1;
}
if (v___y_2585_ == 0)
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; 
lean_dec(v___y_2584_);
v___x_2586_ = lean_unsigned_to_nat(0u);
v___x_2587_ = lean_array_get_size(v_tail_2583_);
v___x_2588_ = lean_box(0);
v___x_2589_ = lean_nat_dec_lt(v___x_2586_, v___x_2587_);
if (v___x_2589_ == 0)
{
uint8_t v_tag_2590_; 
lean_dec_ref(v_a_2568_);
lean_dec_ref(v_a_2567_);
v_tag_2590_ = 0;
struct lean_results_1 _res = {v___x_2588_, v_tag_2590_};
return _res;
}
else
{
size_t v___x_2591_; size_t v___x_2592_; 
v___x_2591_ = ((size_t)0ULL);
v___x_2592_ = lean_usize_of_nat(v___x_2587_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2567_, v_a_2568_, v_tail_2583_, v___x_2591_, v___x_2592_, v___x_2588_, v___y_2571_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_, v___y_2579_, v___y_2580_);
}
}
else
{
lean_dec_ref(v_a_2568_);
lean_dec_ref(v_a_2567_);
struct lean_results_1 _res = {v___y_2584_, v___y_2585_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18___boxed(lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_t_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_){
_start:
{
lean_object* v_res_2610_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(v_a_2595_, v_a_2596_, v_t_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_, v___y_2607_, v___y_2608_);
v_res_2610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2610_, 0, _res.v0);
}
lean_dec(v___y_2608_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec_ref(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
lean_dec(v___y_2602_);
lean_dec_ref(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec(v___y_2599_);
lean_dec(v___y_2598_);
lean_dec_ref(v_t_2597_);
return v_res_2610_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_t_2613_, lean_object* v_start_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2627_ = lean_unsigned_to_nat(0u);
v___x_2628_ = lean_nat_dec_eq(v_start_2614_, v___x_2627_);
if (v___x_2628_ == 0)
{
lean_object* v_root_2629_; lean_object* v_tail_2630_; size_t v_shift_2631_; lean_object* v_tailOff_2632_; uint8_t v___x_2633_; 
v_root_2629_ = lean_ctor_get(v_t_2613_, 0);
v_tail_2630_ = lean_ctor_get(v_t_2613_, 1);
v_shift_2631_ = lean_ctor_get_usize(v_t_2613_, 4);
v_tailOff_2632_ = lean_ctor_get(v_t_2613_, 3);
v___x_2633_ = lean_nat_dec_le(v_tailOff_2632_, v_start_2614_);
if (v___x_2633_ == 0)
{
size_t v___x_2634_; lean_object* v___y_2635_; uint8_t v___y_2636_; 
v___x_2634_ = lean_usize_of_nat(v_start_2614_);
lean_inc_ref(v_a_2612_);
lean_inc_ref(v_a_2611_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2611_, v_a_2612_, v_root_2629_, v___x_2634_, v_shift_2631_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_);
v___y_2635_ = _res.v0;
v___y_2636_ = _res.v1;
}
if (v___y_2636_ == 0)
{
lean_object* v___x_2637_; lean_object* v___x_2638_; uint8_t v___x_2639_; 
lean_dec(v___y_2635_);
v___x_2637_ = lean_array_get_size(v_tail_2630_);
v___x_2638_ = lean_box(0);
v___x_2639_ = lean_nat_dec_lt(v___x_2627_, v___x_2637_);
if (v___x_2639_ == 0)
{
uint8_t v_tag_2640_; 
lean_dec_ref(v_a_2612_);
lean_dec_ref(v_a_2611_);
v_tag_2640_ = 0;
struct lean_results_1 _res = {v___x_2638_, v_tag_2640_};
return _res;
}
else
{
size_t v___x_2641_; size_t v___x_2642_; 
v___x_2641_ = ((size_t)0ULL);
v___x_2642_ = lean_usize_of_nat(v___x_2637_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2611_, v_a_2612_, v_tail_2630_, v___x_2641_, v___x_2642_, v___x_2638_, v___y_2616_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_);
}
}
else
{
lean_dec_ref(v_a_2612_);
lean_dec_ref(v_a_2611_);
struct lean_results_1 _res = {v___y_2635_, v___y_2636_};
return _res;
}
}
else
{
lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v___x_2648_; 
v___x_2645_ = lean_nat_sub(v_start_2614_, v_tailOff_2632_);
v___x_2646_ = lean_array_get_size(v_tail_2630_);
v___x_2647_ = lean_box(0);
v___x_2648_ = lean_nat_dec_lt(v___x_2645_, v___x_2646_);
if (v___x_2648_ == 0)
{
uint8_t v_tag_2649_; 
lean_dec(v___x_2645_);
lean_dec_ref(v_a_2612_);
lean_dec_ref(v_a_2611_);
v_tag_2649_ = 0;
struct lean_results_1 _res = {v___x_2647_, v_tag_2649_};
return _res;
}
else
{
size_t v___x_2650_; size_t v___x_2651_; 
v___x_2650_ = lean_usize_of_nat(v___x_2645_);
lean_dec(v___x_2645_);
v___x_2651_ = lean_usize_of_nat(v___x_2646_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2611_, v_a_2612_, v_tail_2630_, v___x_2650_, v___x_2651_, v___x_2647_, v___y_2616_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(v_a_2611_, v_a_2612_, v_t_2613_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8___boxed(lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_t_2658_, lean_object* v_start_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_){
_start:
{
lean_object* v_res_2672_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(v_a_2656_, v_a_2657_, v_t_2658_, v_start_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_);
v_res_2672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2672_, 0, _res.v0);
}
lean_dec(v___y_2670_);
lean_dec_ref(v___y_2669_);
lean_dec(v___y_2668_);
lean_dec_ref(v___y_2667_);
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec(v___y_2662_);
lean_dec(v___y_2661_);
lean_dec(v___y_2660_);
lean_dec(v_start_2659_);
lean_dec_ref(v_t_2658_);
return v_res_2672_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_keys_2673_, lean_object* v_k_2674_, uint8_t v_miss_2675_, size_t v_i_2676_){
_start:
{
size_t v___x_2677_; uint8_t v___x_2678_; 
v___x_2677_ = lean_array_size(v_keys_2673_);
v___x_2678_ = lean_usize_dec_lt(v_i_2676_, v___x_2677_);
if (v___x_2678_ == 0)
{
return v_miss_2675_;
}
else
{
lean_object* v_key_2679_; size_t v___x_2680_; size_t v___x_2681_; uint8_t v___x_2682_; 
v_key_2679_ = lean_array_uget_borrowed(v_keys_2673_, v_i_2676_);
v___x_2680_ = lean_ptr_addr(v_k_2674_);
v___x_2681_ = lean_ptr_addr(v_key_2679_);
v___x_2682_ = lean_usize_dec_eq(v___x_2680_, v___x_2681_);
if (v___x_2682_ == 0)
{
size_t v___x_2683_; size_t v___x_2684_; 
v___x_2683_ = ((size_t)1ULL);
v___x_2684_ = lean_usize_add(v_i_2676_, v___x_2683_);
v_i_2676_ = v___x_2684_;
goto _start;
}
else
{
return v___x_2682_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_keys_2686_, lean_object* v_k_2687_, lean_object* v_miss_2688_, lean_object* v_i_2689_){
_start:
{
uint8_t v_miss_boxed_2690_; size_t v_i_boxed_2691_; uint8_t v_res_2692_; lean_object* v_r_2693_; 
v_miss_boxed_2690_ = lean_unbox(v_miss_2688_);
v_i_boxed_2691_ = lean_unbox_usize(v_i_2689_);
lean_dec(v_i_2689_);
v_res_2692_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_keys_2686_, v_k_2687_, v_miss_boxed_2690_, v_i_boxed_2691_);
lean_dec_ref(v_k_2687_);
lean_dec_ref(v_keys_2686_);
v_r_2693_ = lean_box(v_res_2692_);
return v_r_2693_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(lean_object* v_x_2694_, size_t v_x_2695_, lean_object* v_x_2696_){
_start:
{
if (lean_ptr_tag(v_x_2694_) == 0)
{
lean_object* v_es_2697_; lean_object* v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; lean_object* v_j_2701_; lean_object* v___x_2702_; 
v_es_2697_ = lean_ctor_get(v_x_2694_, 0);
v___x_2698_ = lean_box(2);
v___x_2699_ = ((size_t)31ULL);
v___x_2700_ = lean_usize_land(v_x_2695_, v___x_2699_);
v_j_2701_ = lean_usize_to_nat(v___x_2700_);
v___x_2702_ = lean_array_get_borrowed(v___x_2698_, v_es_2697_, v_j_2701_);
lean_dec(v_j_2701_);
switch(lean_obj_tag(v___x_2702_))
{
case 0:
{
lean_object* v_key_2703_; size_t v___x_2704_; size_t v___x_2705_; uint8_t v___x_2706_; 
v_key_2703_ = lean_ctor_get(v___x_2702_, 0);
v___x_2704_ = lean_ptr_addr(v_x_2696_);
v___x_2705_ = lean_ptr_addr(v_key_2703_);
v___x_2706_ = lean_usize_dec_eq(v___x_2704_, v___x_2705_);
return v___x_2706_;
}
case 1:
{
lean_object* v_node_2707_; size_t v___x_2708_; size_t v___x_2709_; 
v_node_2707_ = lean_ctor_get(v___x_2702_, 0);
v___x_2708_ = ((size_t)5ULL);
v___x_2709_ = lean_usize_shift_right(v_x_2695_, v___x_2708_);
v_x_2694_ = v_node_2707_;
v_x_2695_ = v___x_2709_;
goto _start;
}
case 2:
{
uint8_t v___x_2711_; 
v___x_2711_ = 0;
return v___x_2711_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2712_; uint8_t v___x_2713_; size_t v_i_2714_; uint8_t v___x_2715_; 
v_ks_2712_ = lean_ctor_get(v_x_2694_, 0);
v___x_2713_ = 0;
v_i_2714_ = ((size_t)0ULL);
v___x_2715_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_ks_2712_, v_x_2696_, v___x_2713_, v_i_2714_);
return v___x_2715_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_2716_, lean_object* v_x_2717_, lean_object* v_x_2718_){
_start:
{
size_t v_x_112014__boxed_2719_; uint8_t v_res_2720_; lean_object* v_r_2721_; 
v_x_112014__boxed_2719_ = lean_unbox_usize(v_x_2717_);
lean_dec(v_x_2717_);
v_res_2720_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_2716_, v_x_112014__boxed_2719_, v_x_2718_);
lean_dec_ref(v_x_2718_);
lean_dec_ref(v_x_2716_);
v_r_2721_ = lean_box(v_res_2720_);
return v_r_2721_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(lean_object* v_x_2722_, lean_object* v_x_2723_){
_start:
{
size_t v___x_2724_; size_t v___x_2725_; size_t v___x_2726_; uint64_t v___x_2727_; size_t v___x_2728_; uint8_t v___x_2729_; 
v___x_2724_ = lean_ptr_addr(v_x_2723_);
v___x_2725_ = ((size_t)3ULL);
v___x_2726_ = lean_usize_shift_right(v___x_2724_, v___x_2725_);
v___x_2727_ = lean_usize_to_uint64(v___x_2726_);
v___x_2728_ = lean_uint64_to_usize(v___x_2727_);
v___x_2729_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_2722_, v___x_2728_, v_x_2723_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg___boxed(lean_object* v_x_2730_, lean_object* v_x_2731_){
_start:
{
uint8_t v_res_2732_; lean_object* v_r_2733_; 
v_res_2732_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_x_2730_, v_x_2731_);
lean_dec_ref(v_x_2731_);
lean_dec_ref(v_x_2730_);
v_r_2733_ = lean_box(v_res_2732_);
return v_r_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0(lean_object* v_a_2734_, lean_object* v_s_2735_){
_start:
{
lean_object* v_id_2736_; lean_object* v_type_2737_; lean_object* v_u_2738_; lean_object* v_ringInst_2739_; lean_object* v_semiringInst_2740_; lean_object* v_charInst_x3f_2741_; uint8_t v_symbolicChar_2742_; lean_object* v_addFn_x3f_2743_; lean_object* v_mulFn_x3f_2744_; lean_object* v_subFn_x3f_2745_; lean_object* v_negFn_x3f_2746_; lean_object* v_powFn_x3f_2747_; lean_object* v_natCastFn_x3f_2748_; lean_object* v_natSMulFn_x3f_2749_; lean_object* v_intSMulFn_x3f_2750_; lean_object* v_one_x3f_2751_; lean_object* v___x_2753_; uint8_t v_isShared_2754_; uint8_t v_isSharedCheck_2759_; 
v_id_2736_ = lean_ctor_get(v_s_2735_, 0);
v_type_2737_ = lean_ctor_get(v_s_2735_, 1);
v_u_2738_ = lean_ctor_get(v_s_2735_, 2);
v_ringInst_2739_ = lean_ctor_get(v_s_2735_, 3);
v_semiringInst_2740_ = lean_ctor_get(v_s_2735_, 4);
v_charInst_x3f_2741_ = lean_ctor_get(v_s_2735_, 5);
v_symbolicChar_2742_ = lean_ctor_get_uint8(v_s_2735_, sizeof(void*)*16);
v_addFn_x3f_2743_ = lean_ctor_get(v_s_2735_, 6);
v_mulFn_x3f_2744_ = lean_ctor_get(v_s_2735_, 7);
v_subFn_x3f_2745_ = lean_ctor_get(v_s_2735_, 8);
v_negFn_x3f_2746_ = lean_ctor_get(v_s_2735_, 9);
v_powFn_x3f_2747_ = lean_ctor_get(v_s_2735_, 10);
v_natCastFn_x3f_2748_ = lean_ctor_get(v_s_2735_, 12);
v_natSMulFn_x3f_2749_ = lean_ctor_get(v_s_2735_, 13);
v_intSMulFn_x3f_2750_ = lean_ctor_get(v_s_2735_, 14);
v_one_x3f_2751_ = lean_ctor_get(v_s_2735_, 15);
v_isSharedCheck_2759_ = !lean_is_exclusive(v_s_2735_);
if (v_isSharedCheck_2759_ == 0)
{
lean_object* v_unused_2760_; 
v_unused_2760_ = lean_ctor_get(v_s_2735_, 11);
lean_dec(v_unused_2760_);
v___x_2753_ = v_s_2735_;
v_isShared_2754_ = v_isSharedCheck_2759_;
goto v_resetjp_2752_;
}
else
{
lean_inc(v_one_x3f_2751_);
lean_inc(v_intSMulFn_x3f_2750_);
lean_inc(v_natSMulFn_x3f_2749_);
lean_inc(v_natCastFn_x3f_2748_);
lean_inc(v_powFn_x3f_2747_);
lean_inc(v_negFn_x3f_2746_);
lean_inc(v_subFn_x3f_2745_);
lean_inc(v_mulFn_x3f_2744_);
lean_inc(v_addFn_x3f_2743_);
lean_inc(v_charInst_x3f_2741_);
lean_inc(v_semiringInst_2740_);
lean_inc(v_ringInst_2739_);
lean_inc(v_u_2738_);
lean_inc(v_type_2737_);
lean_inc(v_id_2736_);
lean_dec(v_s_2735_);
v___x_2753_ = lean_box(0);
v_isShared_2754_ = v_isSharedCheck_2759_;
goto v_resetjp_2752_;
}
v_resetjp_2752_:
{
lean_object* v___x_2755_; lean_object* v___x_2757_; 
v___x_2755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2755_, 0, v_a_2734_);
if (v_isShared_2754_ == 0)
{
lean_ctor_set(v___x_2753_, 11, v___x_2755_);
v___x_2757_ = v___x_2753_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v_id_2736_);
lean_ctor_set(v_reuseFailAlloc_2758_, 1, v_type_2737_);
lean_ctor_set(v_reuseFailAlloc_2758_, 2, v_u_2738_);
lean_ctor_set(v_reuseFailAlloc_2758_, 3, v_ringInst_2739_);
lean_ctor_set(v_reuseFailAlloc_2758_, 4, v_semiringInst_2740_);
lean_ctor_set(v_reuseFailAlloc_2758_, 5, v_charInst_x3f_2741_);
lean_ctor_set(v_reuseFailAlloc_2758_, 6, v_addFn_x3f_2743_);
lean_ctor_set(v_reuseFailAlloc_2758_, 7, v_mulFn_x3f_2744_);
lean_ctor_set(v_reuseFailAlloc_2758_, 8, v_subFn_x3f_2745_);
lean_ctor_set(v_reuseFailAlloc_2758_, 9, v_negFn_x3f_2746_);
lean_ctor_set(v_reuseFailAlloc_2758_, 10, v_powFn_x3f_2747_);
lean_ctor_set(v_reuseFailAlloc_2758_, 11, v___x_2755_);
lean_ctor_set(v_reuseFailAlloc_2758_, 12, v_natCastFn_x3f_2748_);
lean_ctor_set(v_reuseFailAlloc_2758_, 13, v_natSMulFn_x3f_2749_);
lean_ctor_set(v_reuseFailAlloc_2758_, 14, v_intSMulFn_x3f_2750_);
lean_ctor_set(v_reuseFailAlloc_2758_, 15, v_one_x3f_2751_);
lean_ctor_set_uint8(v_reuseFailAlloc_2758_, sizeof(void*)*16, v_symbolicChar_2742_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
return v___x_2757_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v___y_2784_; uint8_t v___y_2785_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_);
v___y_2784_ = _res.v0;
v___y_2785_ = _res.v1;
}
if (v___y_2785_ == 0)
{
lean_object* v_intCastFn_x3f_2786_; 
v_intCastFn_x3f_2786_ = lean_ctor_get(v___y_2784_, 11);
if (lean_obj_tag(v_intCastFn_x3f_2786_) == 1)
{
lean_object* v_val_2787_; uint8_t v_tag_2788_; 
lean_inc_ref(v_intCastFn_x3f_2786_);
lean_dec(v___y_2784_);
v_val_2787_ = lean_ctor_get(v_intCastFn_x3f_2786_, 0);
lean_inc(v_val_2787_);
lean_dec_ref_known(v_intCastFn_x3f_2786_, 1);
v_tag_2788_ = 0;
struct lean_results_1 _res = {v_val_2787_, v_tag_2788_};
return _res;
}
else
{
lean_object* v_type_2789_; lean_object* v_u_2790_; lean_object* v_ringInst_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v_inst_x27_2796_; lean_object* v_inst_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v_instType_2820_; lean_object* v___y_2821_; uint8_t v___y_2822_; 
v_type_2789_ = lean_ctor_get(v___y_2784_, 1);
lean_inc_ref_n(v_type_2789_, 3);
v_u_2790_ = lean_ctor_get(v___y_2784_, 2);
lean_inc(v_u_2790_);
v_ringInst_2791_ = lean_ctor_get(v___y_2784_, 3);
lean_inc_ref(v_ringInst_2791_);
lean_dec(v___y_2784_);
v___x_2792_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0));
v___x_2793_ = lean_box(0);
v___x_2794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2794_, 0, v_u_2790_);
lean_ctor_set(v___x_2794_, 1, v___x_2793_);
lean_inc_ref_n(v___x_2794_, 2);
v___x_2795_ = l_Lean_mkConst(v___x_2792_, v___x_2794_);
v_inst_x27_2796_ = l_Lean_mkAppB(v___x_2795_, v_type_2789_, v_ringInst_2791_);
v___x_2818_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1));
v___x_2819_ = l_Lean_mkConst(v___x_2818_, v___x_2794_);
v_instType_2820_ = l_Lean_Expr_app___override(v___x_2819_, v_type_2789_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_2820_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_);
v___y_2821_ = _res.v0;
v___y_2822_ = _res.v1;
}
if (v___y_2822_ == 0)
{
if (!lean_is_scalar(v___y_2821_))
{
lean_object* v_val_2823_; lean_object* v___x_2824_; lean_object* v___y_2825_; uint8_t v___y_2826_; 
v_val_2823_ = lean_ctor_get(v___y_2821_, 0);
lean_inc_n(v_val_2823_, 2);
lean_dec_ref_known(v___y_2821_, 1);
v___x_2824_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_2824_, v_val_2823_, v_inst_x27_2796_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_);
v___y_2825_ = _res.v0;
v___y_2826_ = _res.v1;
}
if (v___y_2826_ == 0)
{
lean_dec(v___y_2825_);
v_inst_2798_ = v_val_2823_;
v___y_2799_ = v___y_2772_;
v___y_2800_ = v___y_2777_;
v___y_2801_ = v___y_2778_;
v___y_2802_ = v___y_2779_;
v___y_2803_ = v___y_2780_;
v___y_2804_ = v___y_2781_;
v___y_2805_ = v___y_2782_;
goto v___jp_2797_;
}
else
{
uint8_t v_tag_2827_; 
lean_dec(v_val_2823_);
lean_dec_ref_known(v___x_2794_, 2);
lean_dec_ref(v_type_2789_);
v_tag_2827_ = 1;
struct lean_results_1 _res = {v___y_2825_, v_tag_2827_};
return _res;
}
}
else
{
v_inst_2798_ = v_inst_x27_2796_;
v___y_2799_ = v___y_2772_;
v___y_2800_ = v___y_2777_;
v___y_2801_ = v___y_2778_;
v___y_2802_ = v___y_2779_;
v___y_2803_ = v___y_2780_;
v___y_2804_ = v___y_2781_;
v___y_2805_ = v___y_2782_;
goto v___jp_2797_;
}
}
else
{
uint8_t v_tag_2828_; 
lean_dec_ref(v_inst_x27_2796_);
lean_dec_ref_known(v___x_2794_, 2);
lean_dec_ref(v_type_2789_);
v_tag_2828_ = 1;
struct lean_results_1 _res = {v___y_2821_, v_tag_2828_};
return _res;
}
v___jp_2797_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___y_2809_; uint8_t v___y_2810_; 
v___x_2806_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_2807_ = l_Lean_mkConst(v___x_2806_, v___x_2794_);
v___x_2808_ = l_Lean_mkAppB(v___x_2807_, v_type_2789_, v_inst_2798_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_2808_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_);
v___y_2809_ = _res.v0;
v___y_2810_ = _res.v1;
}
if (v___y_2810_ == 0)
{
lean_object* v___y_2811_; uint8_t v___y_2812_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_2809_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_);
v___y_2811_ = _res.v0;
v___y_2812_ = _res.v1;
}
if (v___y_2812_ == 0)
{
lean_object* v___f_2813_; lean_object* v___y_2814_; uint8_t v___y_2815_; 
lean_inc(v___y_2811_);
v___f_2813_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0), 2, 1);
lean_closure_set(v___f_2813_, 0, v___y_2811_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(v___f_2813_, v___y_2799_, v___y_2801_);
v___y_2814_ = _res.v0;
v___y_2815_ = _res.v1;
}
if (v___y_2815_ == 0)
{
uint8_t v_tag_2816_; 
lean_dec(v___y_2814_);
v_tag_2816_ = 0;
struct lean_results_1 _res = {v___y_2811_, v_tag_2816_};
return _res;
}
else
{
uint8_t v_tag_2817_; 
lean_dec(v___y_2811_);
v_tag_2817_ = 1;
struct lean_results_1 _res = {v___y_2814_, v_tag_2817_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2811_, v___y_2812_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2809_, v___y_2810_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2829_; 
v_tag_2829_ = 1;
struct lean_results_1 _res = {v___y_2784_, v_tag_2829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___boxed(lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_){
_start:
{
lean_object* v_res_2842_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_);
v_res_2842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2842_, 0, _res.v0);
}
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec(v___y_2834_);
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2832_);
lean_dec(v___y_2831_);
lean_dec(v___y_2830_);
return v_res_2842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0(lean_object* v_a_2843_, lean_object* v_s_2844_){
_start:
{
lean_object* v_id_2845_; lean_object* v_type_2846_; lean_object* v_u_2847_; lean_object* v_ringInst_2848_; lean_object* v_semiringInst_2849_; lean_object* v_charInst_x3f_2850_; uint8_t v_symbolicChar_2851_; lean_object* v_addFn_x3f_2852_; lean_object* v_mulFn_x3f_2853_; lean_object* v_subFn_x3f_2854_; lean_object* v_negFn_x3f_2855_; lean_object* v_powFn_x3f_2856_; lean_object* v_intCastFn_x3f_2857_; lean_object* v_natSMulFn_x3f_2858_; lean_object* v_intSMulFn_x3f_2859_; lean_object* v_one_x3f_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2868_; 
v_id_2845_ = lean_ctor_get(v_s_2844_, 0);
v_type_2846_ = lean_ctor_get(v_s_2844_, 1);
v_u_2847_ = lean_ctor_get(v_s_2844_, 2);
v_ringInst_2848_ = lean_ctor_get(v_s_2844_, 3);
v_semiringInst_2849_ = lean_ctor_get(v_s_2844_, 4);
v_charInst_x3f_2850_ = lean_ctor_get(v_s_2844_, 5);
v_symbolicChar_2851_ = lean_ctor_get_uint8(v_s_2844_, sizeof(void*)*16);
v_addFn_x3f_2852_ = lean_ctor_get(v_s_2844_, 6);
v_mulFn_x3f_2853_ = lean_ctor_get(v_s_2844_, 7);
v_subFn_x3f_2854_ = lean_ctor_get(v_s_2844_, 8);
v_negFn_x3f_2855_ = lean_ctor_get(v_s_2844_, 9);
v_powFn_x3f_2856_ = lean_ctor_get(v_s_2844_, 10);
v_intCastFn_x3f_2857_ = lean_ctor_get(v_s_2844_, 11);
v_natSMulFn_x3f_2858_ = lean_ctor_get(v_s_2844_, 13);
v_intSMulFn_x3f_2859_ = lean_ctor_get(v_s_2844_, 14);
v_one_x3f_2860_ = lean_ctor_get(v_s_2844_, 15);
v_isSharedCheck_2868_ = !lean_is_exclusive(v_s_2844_);
if (v_isSharedCheck_2868_ == 0)
{
lean_object* v_unused_2869_; 
v_unused_2869_ = lean_ctor_get(v_s_2844_, 12);
lean_dec(v_unused_2869_);
v___x_2862_ = v_s_2844_;
v_isShared_2863_ = v_isSharedCheck_2868_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_one_x3f_2860_);
lean_inc(v_intSMulFn_x3f_2859_);
lean_inc(v_natSMulFn_x3f_2858_);
lean_inc(v_intCastFn_x3f_2857_);
lean_inc(v_powFn_x3f_2856_);
lean_inc(v_negFn_x3f_2855_);
lean_inc(v_subFn_x3f_2854_);
lean_inc(v_mulFn_x3f_2853_);
lean_inc(v_addFn_x3f_2852_);
lean_inc(v_charInst_x3f_2850_);
lean_inc(v_semiringInst_2849_);
lean_inc(v_ringInst_2848_);
lean_inc(v_u_2847_);
lean_inc(v_type_2846_);
lean_inc(v_id_2845_);
lean_dec(v_s_2844_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2868_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
lean_object* v___x_2864_; lean_object* v___x_2866_; 
v___x_2864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2864_, 0, v_a_2843_);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 12, v___x_2864_);
v___x_2866_ = v___x_2862_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v_id_2845_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_type_2846_);
lean_ctor_set(v_reuseFailAlloc_2867_, 2, v_u_2847_);
lean_ctor_set(v_reuseFailAlloc_2867_, 3, v_ringInst_2848_);
lean_ctor_set(v_reuseFailAlloc_2867_, 4, v_semiringInst_2849_);
lean_ctor_set(v_reuseFailAlloc_2867_, 5, v_charInst_x3f_2850_);
lean_ctor_set(v_reuseFailAlloc_2867_, 6, v_addFn_x3f_2852_);
lean_ctor_set(v_reuseFailAlloc_2867_, 7, v_mulFn_x3f_2853_);
lean_ctor_set(v_reuseFailAlloc_2867_, 8, v_subFn_x3f_2854_);
lean_ctor_set(v_reuseFailAlloc_2867_, 9, v_negFn_x3f_2855_);
lean_ctor_set(v_reuseFailAlloc_2867_, 10, v_powFn_x3f_2856_);
lean_ctor_set(v_reuseFailAlloc_2867_, 11, v_intCastFn_x3f_2857_);
lean_ctor_set(v_reuseFailAlloc_2867_, 12, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2867_, 13, v_natSMulFn_x3f_2858_);
lean_ctor_set(v_reuseFailAlloc_2867_, 14, v_intSMulFn_x3f_2859_);
lean_ctor_set(v_reuseFailAlloc_2867_, 15, v_one_x3f_2860_);
lean_ctor_set_uint8(v_reuseFailAlloc_2867_, sizeof(void*)*16, v_symbolicChar_2851_);
v___x_2866_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
return v___x_2866_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(lean_object* v_u_2877_, lean_object* v_type_2878_, lean_object* v_semiringInst_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_){
_start:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v_inst_x27_2891_; lean_object* v_inst_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v_instType_2909_; lean_object* v___y_2910_; uint8_t v___y_2911_; 
v___x_2887_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0));
v___x_2888_ = lean_box(0);
v___x_2889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2889_, 0, v_u_2877_);
lean_ctor_set(v___x_2889_, 1, v___x_2888_);
lean_inc_ref_n(v___x_2889_, 2);
v___x_2890_ = l_Lean_mkConst(v___x_2887_, v___x_2889_);
lean_inc_ref_n(v_type_2878_, 2);
v_inst_x27_2891_ = l_Lean_mkAppB(v___x_2890_, v_type_2878_, v_semiringInst_2879_);
v___x_2907_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1));
v___x_2908_ = l_Lean_mkConst(v___x_2907_, v___x_2889_);
v_instType_2909_ = l_Lean_Expr_app___override(v___x_2908_, v_type_2878_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_2909_, v___y_2881_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_);
v___y_2910_ = _res.v0;
v___y_2911_ = _res.v1;
}
if (v___y_2911_ == 0)
{
if (!lean_is_scalar(v___y_2910_))
{
lean_object* v_val_2912_; lean_object* v___x_2913_; lean_object* v___y_2914_; uint8_t v___y_2915_; 
v_val_2912_ = lean_ctor_get(v___y_2910_, 0);
lean_inc_n(v_val_2912_, 2);
lean_dec_ref_known(v___y_2910_, 1);
v___x_2913_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_2913_, v_val_2912_, v_inst_x27_2891_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_);
v___y_2914_ = _res.v0;
v___y_2915_ = _res.v1;
}
if (v___y_2915_ == 0)
{
lean_dec(v___y_2914_);
v_inst_2893_ = v_val_2912_;
v___y_2894_ = v___y_2880_;
v___y_2895_ = v___y_2881_;
v___y_2896_ = v___y_2882_;
v___y_2897_ = v___y_2883_;
v___y_2898_ = v___y_2884_;
v___y_2899_ = v___y_2885_;
goto v___jp_2892_;
}
else
{
uint8_t v_tag_2916_; 
lean_dec(v_val_2912_);
lean_dec_ref_known(v___x_2889_, 2);
lean_dec_ref(v_type_2878_);
v_tag_2916_ = 1;
struct lean_results_1 _res = {v___y_2914_, v_tag_2916_};
return _res;
}
}
else
{
v_inst_2893_ = v_inst_x27_2891_;
v___y_2894_ = v___y_2880_;
v___y_2895_ = v___y_2881_;
v___y_2896_ = v___y_2882_;
v___y_2897_ = v___y_2883_;
v___y_2898_ = v___y_2884_;
v___y_2899_ = v___y_2885_;
goto v___jp_2892_;
}
}
else
{
uint8_t v_tag_2917_; 
lean_dec_ref(v_inst_x27_2891_);
lean_dec_ref_known(v___x_2889_, 2);
lean_dec_ref(v_type_2878_);
v_tag_2917_ = 1;
struct lean_results_1 _res = {v___y_2910_, v_tag_2917_};
return _res;
}
v___jp_2892_:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; 
v___x_2900_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2901_ = l_Lean_mkConst(v___x_2900_, v___x_2889_);
v___x_2902_ = l_Lean_mkAppB(v___x_2901_, v_type_2878_, v_inst_2893_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_2902_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
if (v___y_2904_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_2903_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
}
else
{
struct lean_results_1 _res = {v___y_2903_, v___y_2904_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___boxed(lean_object* v_u_2918_, lean_object* v_type_2919_, lean_object* v_semiringInst_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_){
_start:
{
lean_object* v_res_2928_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_2918_, v_type_2919_, v_semiringInst_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_);
v_res_2928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2928_, 0, _res.v0);
}
lean_dec(v___y_2926_);
lean_dec_ref(v___y_2925_);
lean_dec(v___y_2924_);
lean_dec_ref(v___y_2923_);
lean_dec(v___y_2922_);
lean_dec_ref(v___y_2921_);
return v_res_2928_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v___y_2941_; uint8_t v___y_2942_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v___y_2941_ = _res.v0;
v___y_2942_ = _res.v1;
}
if (v___y_2942_ == 0)
{
lean_object* v_natCastFn_x3f_2943_; 
v_natCastFn_x3f_2943_ = lean_ctor_get(v___y_2941_, 12);
if (lean_obj_tag(v_natCastFn_x3f_2943_) == 1)
{
lean_object* v_val_2944_; uint8_t v_tag_2945_; 
lean_inc_ref(v_natCastFn_x3f_2943_);
lean_dec(v___y_2941_);
v_val_2944_ = lean_ctor_get(v_natCastFn_x3f_2943_, 0);
lean_inc(v_val_2944_);
lean_dec_ref_known(v_natCastFn_x3f_2943_, 1);
v_tag_2945_ = 0;
struct lean_results_1 _res = {v_val_2944_, v_tag_2945_};
return _res;
}
else
{
lean_object* v_type_2946_; lean_object* v_u_2947_; lean_object* v_semiringInst_2948_; lean_object* v___y_2949_; uint8_t v___y_2950_; 
v_type_2946_ = lean_ctor_get(v___y_2941_, 1);
lean_inc_ref(v_type_2946_);
v_u_2947_ = lean_ctor_get(v___y_2941_, 2);
lean_inc(v_u_2947_);
v_semiringInst_2948_ = lean_ctor_get(v___y_2941_, 4);
lean_inc_ref(v_semiringInst_2948_);
lean_dec(v___y_2941_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_2947_, v_type_2946_, v_semiringInst_2948_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v___y_2949_ = _res.v0;
v___y_2950_ = _res.v1;
}
if (v___y_2950_ == 0)
{
lean_object* v___f_2951_; lean_object* v___y_2952_; uint8_t v___y_2953_; 
lean_inc(v___y_2949_);
v___f_2951_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0), 2, 1);
lean_closure_set(v___f_2951_, 0, v___y_2949_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(v___f_2951_, v___y_2929_, v___y_2935_);
v___y_2952_ = _res.v0;
v___y_2953_ = _res.v1;
}
if (v___y_2953_ == 0)
{
uint8_t v_tag_2954_; 
lean_dec(v___y_2952_);
v_tag_2954_ = 0;
struct lean_results_1 _res = {v___y_2949_, v_tag_2954_};
return _res;
}
else
{
uint8_t v_tag_2955_; 
lean_dec(v___y_2949_);
v_tag_2955_ = 1;
struct lean_results_1 _res = {v___y_2952_, v_tag_2955_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2949_, v___y_2950_};
return _res;
}
}
}
else
{
uint8_t v_tag_2956_; 
v_tag_2956_ = 1;
struct lean_results_1 _res = {v___y_2941_, v_tag_2956_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___boxed(lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_){
_start:
{
lean_object* v_res_2969_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
v_res_2969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2969_, 0, _res.v0);
}
lean_dec(v___y_2967_);
lean_dec_ref(v___y_2966_);
lean_dec(v___y_2965_);
lean_dec_ref(v___y_2964_);
lean_dec(v___y_2963_);
lean_dec_ref(v___y_2962_);
lean_dec(v___y_2961_);
lean_dec_ref(v___y_2960_);
lean_dec(v___y_2959_);
lean_dec(v___y_2958_);
lean_dec(v___y_2957_);
return v_res_2969_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(lean_object* v_x_2970_, lean_object* v_x_2971_, lean_object* v_x_2972_, lean_object* v_x_2973_){
_start:
{
lean_object* v_ks_2974_; lean_object* v_vs_2975_; lean_object* v___x_2977_; uint8_t v_isShared_2978_; uint8_t v_isSharedCheck_3001_; 
v_ks_2974_ = lean_ctor_get(v_x_2970_, 0);
v_vs_2975_ = lean_ctor_get(v_x_2970_, 1);
v_isSharedCheck_3001_ = !lean_is_exclusive(v_x_2970_);
if (v_isSharedCheck_3001_ == 0)
{
v___x_2977_ = v_x_2970_;
v_isShared_2978_ = v_isSharedCheck_3001_;
goto v_resetjp_2976_;
}
else
{
lean_inc(v_vs_2975_);
lean_inc(v_ks_2974_);
lean_dec(v_x_2970_);
v___x_2977_ = lean_box(0);
v_isShared_2978_ = v_isSharedCheck_3001_;
goto v_resetjp_2976_;
}
v_resetjp_2976_:
{
lean_object* v___x_2979_; uint8_t v___x_2980_; 
v___x_2979_ = lean_array_get_size(v_ks_2974_);
v___x_2980_ = lean_nat_dec_lt(v_x_2971_, v___x_2979_);
if (v___x_2980_ == 0)
{
lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2984_; 
lean_dec(v_x_2971_);
v___x_2981_ = lean_array_push(v_ks_2974_, v_x_2972_);
v___x_2982_ = lean_array_push(v_vs_2975_, v_x_2973_);
if (v_isShared_2978_ == 0)
{
lean_ctor_set(v___x_2977_, 1, v___x_2982_);
lean_ctor_set(v___x_2977_, 0, v___x_2981_);
v___x_2984_ = v___x_2977_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2981_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v___x_2982_);
v___x_2984_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
return v___x_2984_;
}
}
else
{
lean_object* v_k_x27_2986_; size_t v___x_2987_; size_t v___x_2988_; uint8_t v___x_2989_; 
v_k_x27_2986_ = lean_array_fget_borrowed(v_ks_2974_, v_x_2971_);
v___x_2987_ = lean_ptr_addr(v_x_2972_);
v___x_2988_ = lean_ptr_addr(v_k_x27_2986_);
v___x_2989_ = lean_usize_dec_eq(v___x_2987_, v___x_2988_);
if (v___x_2989_ == 0)
{
lean_object* v___x_2991_; 
if (v_isShared_2978_ == 0)
{
v___x_2991_ = v___x_2977_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v_ks_2974_);
lean_ctor_set(v_reuseFailAlloc_2995_, 1, v_vs_2975_);
v___x_2991_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; 
v___x_2992_ = lean_unsigned_to_nat(1u);
v___x_2993_ = lean_nat_add(v_x_2971_, v___x_2992_);
lean_dec(v_x_2971_);
v_x_2970_ = v___x_2991_;
v_x_2971_ = v___x_2993_;
goto _start;
}
}
else
{
lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2999_; 
v___x_2996_ = lean_array_fset(v_ks_2974_, v_x_2971_, v_x_2972_);
v___x_2997_ = lean_array_fset(v_vs_2975_, v_x_2971_, v_x_2973_);
lean_dec(v_x_2971_);
if (v_isShared_2978_ == 0)
{
lean_ctor_set(v___x_2977_, 1, v___x_2997_);
lean_ctor_set(v___x_2977_, 0, v___x_2996_);
v___x_2999_ = v___x_2977_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2996_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v___x_2997_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
return v___x_2999_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(lean_object* v_n_3002_, lean_object* v_k_3003_, lean_object* v_v_3004_){
_start:
{
lean_object* v___x_3005_; lean_object* v___x_3006_; 
v___x_3005_ = lean_unsigned_to_nat(0u);
v___x_3006_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(v_n_3002_, v___x_3005_, v_k_3003_, v_v_3004_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(lean_object* v_x_3007_, size_t v_x_3008_, size_t v_x_3009_, lean_object* v_x_3010_, lean_object* v_x_3011_){
_start:
{
if (lean_ptr_tag(v_x_3007_) == 0)
{
lean_object* v_es_3012_; size_t v___x_3013_; size_t v___x_3014_; lean_object* v_j_3015_; lean_object* v___x_3016_; uint8_t v___x_3017_; 
v_es_3012_ = lean_ctor_get(v_x_3007_, 0);
v___x_3013_ = ((size_t)31ULL);
v___x_3014_ = lean_usize_land(v_x_3008_, v___x_3013_);
v_j_3015_ = lean_usize_to_nat(v___x_3014_);
v___x_3016_ = lean_array_get_size(v_es_3012_);
v___x_3017_ = lean_nat_dec_lt(v_j_3015_, v___x_3016_);
if (v___x_3017_ == 0)
{
lean_dec(v_j_3015_);
lean_dec(v_x_3011_);
lean_dec_ref(v_x_3010_);
return v_x_3007_;
}
else
{
lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3059_; 
lean_inc_ref(v_es_3012_);
v_isSharedCheck_3059_ = !lean_is_exclusive(v_x_3007_);
if (v_isSharedCheck_3059_ == 0)
{
lean_object* v_unused_3060_; 
v_unused_3060_ = lean_ctor_get(v_x_3007_, 0);
lean_dec(v_unused_3060_);
v___x_3019_ = v_x_3007_;
v_isShared_3020_ = v_isSharedCheck_3059_;
goto v_resetjp_3018_;
}
else
{
lean_dec(v_x_3007_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3059_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v_xs_3021_; lean_object* v_v_3022_; lean_object* v___x_3023_; lean_object* v_xs_x27_3024_; lean_object* v___y_3026_; 
v_xs_3021_ = lean_ensure_exclusive_array(v_es_3012_);
v_v_3022_ = lean_array_fget_borrowed(v_xs_3021_, v_j_3015_);
v___x_3023_ = lean_box(0);
v_xs_x27_3024_ = lean_array_fset_exclusive_no_dec(v_xs_3021_, v_j_3015_, v___x_3023_);
switch(lean_obj_tag(v_v_3022_))
{
case 0:
{
lean_object* v_key_3031_; lean_object* v_val_3032_; lean_object* v___x_3034_; uint8_t v_isShared_3035_; uint8_t v_isSharedCheck_3044_; 
v_key_3031_ = lean_ctor_get(v_v_3022_, 0);
v_val_3032_ = lean_ctor_get(v_v_3022_, 1);
v_isSharedCheck_3044_ = !lean_is_exclusive(v_v_3022_);
if (v_isSharedCheck_3044_ == 0)
{
v___x_3034_ = v_v_3022_;
v_isShared_3035_ = v_isSharedCheck_3044_;
goto v_resetjp_3033_;
}
else
{
lean_inc(v_val_3032_);
lean_inc(v_key_3031_);
lean_dec(v_v_3022_);
v___x_3034_ = lean_box(0);
v_isShared_3035_ = v_isSharedCheck_3044_;
goto v_resetjp_3033_;
}
v_resetjp_3033_:
{
size_t v___x_3036_; size_t v___x_3037_; uint8_t v___x_3038_; 
v___x_3036_ = lean_ptr_addr(v_x_3010_);
v___x_3037_ = lean_ptr_addr(v_key_3031_);
v___x_3038_ = lean_usize_dec_eq(v___x_3036_, v___x_3037_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; 
lean_del_object(v___x_3034_);
v___x_3039_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3031_, v_val_3032_, v_x_3010_, v_x_3011_);
v___x_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3039_);
v___y_3026_ = v___x_3040_;
goto v___jp_3025_;
}
else
{
lean_object* v___x_3042_; 
lean_dec(v_val_3032_);
lean_dec(v_key_3031_);
if (v_isShared_3035_ == 0)
{
lean_ctor_set(v___x_3034_, 1, v_x_3011_);
lean_ctor_set(v___x_3034_, 0, v_x_3010_);
v___x_3042_ = v___x_3034_;
goto v_reusejp_3041_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v_x_3010_);
lean_ctor_set(v_reuseFailAlloc_3043_, 1, v_x_3011_);
v___x_3042_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3041_;
}
v_reusejp_3041_:
{
v___y_3026_ = v___x_3042_;
goto v___jp_3025_;
}
}
}
}
case 1:
{
lean_object* v_node_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3057_; 
v_node_3045_ = lean_ctor_get(v_v_3022_, 0);
v_isSharedCheck_3057_ = !lean_is_exclusive(v_v_3022_);
if (v_isSharedCheck_3057_ == 0)
{
v___x_3047_ = v_v_3022_;
v_isShared_3048_ = v_isSharedCheck_3057_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_node_3045_);
lean_dec(v_v_3022_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3057_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
size_t v___x_3049_; size_t v___x_3050_; size_t v___x_3051_; size_t v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3055_; 
v___x_3049_ = ((size_t)5ULL);
v___x_3050_ = lean_usize_shift_right(v_x_3008_, v___x_3049_);
v___x_3051_ = ((size_t)1ULL);
v___x_3052_ = lean_usize_add(v_x_3009_, v___x_3051_);
v___x_3053_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_node_3045_, v___x_3050_, v___x_3052_, v_x_3010_, v_x_3011_);
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 0, v___x_3053_);
v___x_3055_ = v___x_3047_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v___x_3053_);
v___x_3055_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
v___y_3026_ = v___x_3055_;
goto v___jp_3025_;
}
}
}
case 2:
{
lean_object* v___x_3058_; 
v___x_3058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3058_, 0, v_x_3010_);
lean_ctor_set(v___x_3058_, 1, v_x_3011_);
v___y_3026_ = v___x_3058_;
goto v___jp_3025_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3025_:
{
lean_object* v___x_3027_; lean_object* v___x_3029_; 
v___x_3027_ = lean_array_fset(v_xs_x27_3024_, v_j_3015_, v___y_3026_);
lean_dec(v_j_3015_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 0, v___x_3027_);
v___x_3029_ = v___x_3019_;
goto v_reusejp_3028_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v___x_3027_);
v___x_3029_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3028_;
}
v_reusejp_3028_:
{
return v___x_3029_;
}
}
}
}
}
else
{
lean_object* v_ks_3061_; lean_object* v_vs_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3080_; 
v_ks_3061_ = lean_ctor_get(v_x_3007_, 0);
v_vs_3062_ = lean_ctor_get(v_x_3007_, 1);
v_isSharedCheck_3080_ = !lean_is_exclusive(v_x_3007_);
if (v_isSharedCheck_3080_ == 0)
{
v___x_3064_ = v_x_3007_;
v_isShared_3065_ = v_isSharedCheck_3080_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_vs_3062_);
lean_inc(v_ks_3061_);
lean_dec(v_x_3007_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3080_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3067_; 
if (v_isShared_3065_ == 0)
{
v___x_3067_ = v___x_3064_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3079_; 
v_reuseFailAlloc_3079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3079_, 0, v_ks_3061_);
lean_ctor_set(v_reuseFailAlloc_3079_, 1, v_vs_3062_);
v___x_3067_ = v_reuseFailAlloc_3079_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
lean_object* v_newNode_3068_; size_t v___x_3069_; uint8_t v___x_3070_; 
v_newNode_3068_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(v___x_3067_, v_x_3010_, v_x_3011_);
v___x_3069_ = ((size_t)7ULL);
v___x_3070_ = lean_usize_dec_le(v___x_3069_, v_x_3009_);
if (v___x_3070_ == 0)
{
lean_object* v___x_3071_; lean_object* v___x_3072_; uint8_t v___x_3073_; 
v___x_3071_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3068_);
v___x_3072_ = lean_unsigned_to_nat(4u);
v___x_3073_ = lean_nat_dec_lt(v___x_3071_, v___x_3072_);
lean_dec(v___x_3071_);
if (v___x_3073_ == 0)
{
lean_object* v_ks_3074_; lean_object* v_vs_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
v_ks_3074_ = lean_ctor_get(v_newNode_3068_, 0);
lean_inc_ref(v_ks_3074_);
v_vs_3075_ = lean_ctor_get(v_newNode_3068_, 1);
lean_inc_ref(v_vs_3075_);
lean_dec_ref(v_newNode_3068_);
v___x_3076_ = lean_unsigned_to_nat(0u);
v___x_3077_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0);
v___x_3078_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_x_3009_, v_ks_3074_, v_vs_3075_, v___x_3076_, v___x_3077_);
lean_dec_ref(v_vs_3075_);
lean_dec_ref(v_ks_3074_);
return v___x_3078_;
}
else
{
return v_newNode_3068_;
}
}
else
{
return v_newNode_3068_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(size_t v_depth_3081_, lean_object* v_keys_3082_, lean_object* v_vals_3083_, lean_object* v_i_3084_, lean_object* v_entries_3085_){
_start:
{
lean_object* v___x_3086_; uint8_t v___x_3087_; 
v___x_3086_ = lean_array_get_size(v_keys_3082_);
v___x_3087_ = lean_nat_dec_lt(v_i_3084_, v___x_3086_);
if (v___x_3087_ == 0)
{
lean_dec(v_i_3084_);
return v_entries_3085_;
}
else
{
lean_object* v_k_3088_; lean_object* v_v_3089_; size_t v___x_3090_; size_t v___x_3091_; size_t v___x_3092_; uint64_t v___x_3093_; size_t v_h_3094_; size_t v___x_3095_; lean_object* v___x_3096_; size_t v___x_3097_; size_t v___x_3098_; size_t v___x_3099_; size_t v_h_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
v_k_3088_ = lean_array_fget_borrowed(v_keys_3082_, v_i_3084_);
v_v_3089_ = lean_array_fget_borrowed(v_vals_3083_, v_i_3084_);
v___x_3090_ = lean_ptr_addr(v_k_3088_);
v___x_3091_ = ((size_t)3ULL);
v___x_3092_ = lean_usize_shift_right(v___x_3090_, v___x_3091_);
v___x_3093_ = lean_usize_to_uint64(v___x_3092_);
v_h_3094_ = lean_uint64_to_usize(v___x_3093_);
v___x_3095_ = ((size_t)5ULL);
v___x_3096_ = lean_unsigned_to_nat(1u);
v___x_3097_ = ((size_t)1ULL);
v___x_3098_ = lean_usize_sub(v_depth_3081_, v___x_3097_);
v___x_3099_ = lean_usize_mul(v___x_3095_, v___x_3098_);
v_h_3100_ = lean_usize_shift_right(v_h_3094_, v___x_3099_);
v___x_3101_ = lean_nat_add(v_i_3084_, v___x_3096_);
lean_dec(v_i_3084_);
lean_inc(v_v_3089_);
lean_inc(v_k_3088_);
v___x_3102_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_entries_3085_, v_h_3100_, v_depth_3081_, v_k_3088_, v_v_3089_);
v_i_3084_ = v___x_3101_;
v_entries_3085_ = v___x_3102_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg___boxed(lean_object* v_depth_3104_, lean_object* v_keys_3105_, lean_object* v_vals_3106_, lean_object* v_i_3107_, lean_object* v_entries_3108_){
_start:
{
size_t v_depth_boxed_3109_; lean_object* v_res_3110_; 
v_depth_boxed_3109_ = lean_unbox_usize(v_depth_3104_);
lean_dec(v_depth_3104_);
v_res_3110_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_depth_boxed_3109_, v_keys_3105_, v_vals_3106_, v_i_3107_, v_entries_3108_);
lean_dec_ref(v_vals_3106_);
lean_dec_ref(v_keys_3105_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_x_3111_, lean_object* v_x_3112_, lean_object* v_x_3113_, lean_object* v_x_3114_, lean_object* v_x_3115_){
_start:
{
size_t v_x_112562__boxed_3116_; size_t v_x_112563__boxed_3117_; lean_object* v_res_3118_; 
v_x_112562__boxed_3116_ = lean_unbox_usize(v_x_3112_);
lean_dec(v_x_3112_);
v_x_112563__boxed_3117_ = lean_unbox_usize(v_x_3113_);
lean_dec(v_x_3113_);
v_res_3118_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_3111_, v_x_112562__boxed_3116_, v_x_112563__boxed_3117_, v_x_3114_, v_x_3115_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(lean_object* v_x_3119_, lean_object* v_x_3120_, lean_object* v_x_3121_){
_start:
{
size_t v___x_3122_; size_t v___x_3123_; size_t v___x_3124_; uint64_t v___x_3125_; size_t v___x_3126_; size_t v___x_3127_; lean_object* v___x_3128_; 
v___x_3122_ = lean_ptr_addr(v_x_3120_);
v___x_3123_ = ((size_t)3ULL);
v___x_3124_ = lean_usize_shift_right(v___x_3122_, v___x_3123_);
v___x_3125_ = lean_usize_to_uint64(v___x_3124_);
v___x_3126_ = lean_uint64_to_usize(v___x_3125_);
v___x_3127_ = ((size_t)1ULL);
v___x_3128_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_3119_, v___x_3126_, v___x_3127_, v_x_3120_, v_x_3121_);
return v___x_3128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1(lean_object* v_e_3129_, lean_object* v_s_3130_){
_start:
{
lean_object* v_vars_3131_; lean_object* v_varMap_3132_; lean_object* v_denote_3133_; lean_object* v_natCastSet_3134_; lean_object* v_natCasts_3135_; uint8_t v_hasIntCast_3136_; lean_object* v___x_3138_; uint8_t v_isShared_3139_; uint8_t v_isSharedCheck_3145_; 
v_vars_3131_ = lean_ctor_get(v_s_3130_, 0);
v_varMap_3132_ = lean_ctor_get(v_s_3130_, 1);
v_denote_3133_ = lean_ctor_get(v_s_3130_, 2);
v_natCastSet_3134_ = lean_ctor_get(v_s_3130_, 3);
v_natCasts_3135_ = lean_ctor_get(v_s_3130_, 4);
v_hasIntCast_3136_ = lean_ctor_get_uint8(v_s_3130_, sizeof(void*)*5);
v_isSharedCheck_3145_ = !lean_is_exclusive(v_s_3130_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3138_ = v_s_3130_;
v_isShared_3139_ = v_isSharedCheck_3145_;
goto v_resetjp_3137_;
}
else
{
lean_inc(v_natCasts_3135_);
lean_inc(v_natCastSet_3134_);
lean_inc(v_denote_3133_);
lean_inc(v_varMap_3132_);
lean_inc(v_vars_3131_);
lean_dec(v_s_3130_);
v___x_3138_ = lean_box(0);
v_isShared_3139_ = v_isSharedCheck_3145_;
goto v_resetjp_3137_;
}
v_resetjp_3137_:
{
lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3143_; 
v___x_3140_ = lean_box(0);
v___x_3141_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_natCastSet_3134_, v_e_3129_, v___x_3140_);
if (v_isShared_3139_ == 0)
{
lean_ctor_set(v___x_3138_, 3, v___x_3141_);
v___x_3143_ = v___x_3138_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v_vars_3131_);
lean_ctor_set(v_reuseFailAlloc_3144_, 1, v_varMap_3132_);
lean_ctor_set(v_reuseFailAlloc_3144_, 2, v_denote_3133_);
lean_ctor_set(v_reuseFailAlloc_3144_, 3, v___x_3141_);
lean_ctor_set(v_reuseFailAlloc_3144_, 4, v_natCasts_3135_);
lean_ctor_set_uint8(v_reuseFailAlloc_3144_, sizeof(void*)*5, v_hasIntCast_3136_);
v___x_3143_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
return v___x_3143_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(lean_object* v_e_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_){
_start:
{
lean_object* v___f_3159_; lean_object* v___f_3160_; lean_object* v___y_3161_; uint8_t v___y_3162_; 
lean_inc_ref_n(v_e_3146_, 3);
v___f_3159_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3159_, 0, v_e_3146_);
v___f_3160_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1), 2, 1);
lean_closure_set(v___f_3160_, 0, v_e_3146_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3146_, v___y_3155_);
v___y_3161_ = _res.v0;
v___y_3162_ = _res.v1;
}
if (v___y_3162_ == 0)
{
lean_object* v___x_3166_; uint8_t v___x_3167_; 
v___x_3166_ = l_Lean_Expr_cleanupAnnotations(v___y_3161_);
lean_dec(v___y_3161_);
v___x_3167_ = l_Lean_Expr_isApp(v___x_3166_);
if (v___x_3167_ == 0)
{
lean_dec_ref(v___x_3166_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
goto v___jp_3163_;
}
else
{
lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3166_);
v___x_3169_ = l_Lean_Expr_isApp(v___x_3168_);
if (v___x_3169_ == 0)
{
lean_dec_ref(v___x_3168_);
lean_dec_ref(v___x_3166_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
goto v___jp_3163_;
}
else
{
lean_object* v___x_3170_; uint8_t v___x_3171_; 
v___x_3170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3168_);
v___x_3171_ = l_Lean_Expr_isApp(v___x_3170_);
if (v___x_3171_ == 0)
{
lean_dec_ref(v___x_3170_);
lean_dec_ref(v___x_3168_);
lean_dec_ref(v___x_3166_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
goto v___jp_3163_;
}
else
{
lean_object* v_arg_3172_; lean_object* v_arg_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; uint8_t v___x_3176_; 
v_arg_3172_ = lean_ctor_get(v___x_3166_, 1);
lean_inc_ref(v_arg_3172_);
lean_dec_ref(v___x_3166_);
v_arg_3173_ = lean_ctor_get(v___x_3168_, 1);
lean_inc_ref(v_arg_3173_);
lean_dec_ref(v___x_3168_);
v___x_3174_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3170_);
lean_dec_ref(v___x_3170_);
v___x_3175_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3176_ = l_Lean_Expr_isConstOf(v___x_3174_, v___x_3175_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3178_ = l_Lean_Expr_isConstOf(v___x_3174_, v___x_3177_);
lean_dec_ref(v___x_3174_);
if (v___x_3178_ == 0)
{
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v_arg_3172_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
goto v___jp_3163_;
}
else
{
uint8_t v___x_3179_; 
v___x_3179_ = l_Lean_Meta_Sym_isNatValue(v_arg_3172_);
lean_dec_ref(v_arg_3172_);
if (v___x_3179_ == 0)
{
lean_object* v___y_3180_; uint8_t v___y_3181_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3147_, v___y_3148_, v___y_3156_);
v___y_3180_ = _res.v0;
v___y_3181_ = _res.v1;
}
if (v___y_3181_ == 0)
{
lean_object* v_natCastSet_3182_; uint8_t v___x_3183_; 
v_natCastSet_3182_ = lean_ctor_get(v___y_3180_, 3);
lean_inc_ref(v_natCastSet_3182_);
lean_dec(v___y_3180_);
v___x_3183_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_natCastSet_3182_, v_e_3146_);
lean_dec_ref(v_natCastSet_3182_);
if (v___x_3183_ == 0)
{
lean_object* v___y_3184_; uint8_t v___y_3185_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3184_ = _res.v0;
v___y_3185_ = _res.v1;
}
if (v___y_3185_ == 0)
{
lean_object* v___x_3186_; size_t v___x_3187_; size_t v___x_3188_; uint8_t v___x_3189_; 
v___x_3186_ = l_Lean_Expr_appArg_x21(v___y_3184_);
lean_dec(v___y_3184_);
v___x_3187_ = lean_ptr_addr(v___x_3186_);
lean_dec_ref(v___x_3186_);
v___x_3188_ = lean_ptr_addr(v_arg_3173_);
lean_dec_ref(v_arg_3173_);
v___x_3189_ = lean_usize_dec_eq(v___x_3187_, v___x_3188_);
if (v___x_3189_ == 0)
{
lean_object* v___x_3190_; uint8_t v_tag_3191_; 
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v___x_3190_ = lean_box(0);
v_tag_3191_ = 0;
struct lean_results_1 _res = {v___x_3190_, v_tag_3191_};
return _res;
}
else
{
lean_object* v___y_3192_; uint8_t v___y_3193_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3160_, v___y_3147_, v___y_3148_);
v___y_3192_ = _res.v0;
v___y_3193_ = _res.v1;
}
if (v___y_3193_ == 0)
{
lean_object* v___y_3194_; uint8_t v___y_3195_; 
lean_dec(v___y_3192_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3147_, v___y_3148_, v___y_3156_);
v___y_3194_ = _res.v0;
v___y_3195_ = _res.v1;
}
if (v___y_3195_ == 0)
{
uint8_t v_hasIntCast_3196_; 
v_hasIntCast_3196_ = lean_ctor_get_uint8(v___y_3194_, sizeof(void*)*5);
lean_dec(v___y_3194_);
if (v_hasIntCast_3196_ == 0)
{
lean_dec_ref(v_e_3146_);
return l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3159_, v___y_3147_, v___y_3148_);
}
else
{
lean_object* v___y_3199_; uint8_t v___y_3200_; 
lean_dec_ref(v___f_3159_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3199_ = _res.v0;
v___y_3200_ = _res.v1;
}
if (v___y_3200_ == 0)
{
lean_object* v___y_3201_; uint8_t v___y_3202_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3201_ = _res.v0;
v___y_3202_ = _res.v1;
}
if (v___y_3202_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v___y_3199_, v___y_3201_, v_e_3146_, v___y_3148_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
}
else
{
uint8_t v_tag_3205_; 
lean_dec(v___y_3199_);
lean_dec_ref(v_e_3146_);
v_tag_3205_ = 1;
struct lean_results_1 _res = {v___y_3201_, v_tag_3205_};
return _res;
}
}
else
{
uint8_t v_tag_3206_; 
lean_dec_ref(v_e_3146_);
v_tag_3206_ = 1;
struct lean_results_1 _res = {v___y_3199_, v_tag_3206_};
return _res;
}
}
}
else
{
uint8_t v_tag_3207_; 
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v_tag_3207_ = 1;
struct lean_results_1 _res = {v___y_3194_, v_tag_3207_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
struct lean_results_1 _res = {v___y_3192_, v___y_3193_};
return _res;
}
}
}
else
{
uint8_t v_tag_3208_; 
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v_tag_3208_ = 1;
struct lean_results_1 _res = {v___y_3184_, v_tag_3208_};
return _res;
}
}
else
{
lean_object* v___x_3209_; uint8_t v_tag_3210_; 
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v___x_3209_ = lean_box(0);
v_tag_3210_ = 0;
struct lean_results_1 _res = {v___x_3209_, v_tag_3210_};
return _res;
}
}
else
{
uint8_t v_tag_3211_; 
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v_tag_3211_ = 1;
struct lean_results_1 _res = {v___y_3180_, v_tag_3211_};
return _res;
}
}
else
{
lean_object* v___x_3212_; uint8_t v_tag_3213_; 
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v___x_3212_ = lean_box(0);
v_tag_3213_ = 0;
struct lean_results_1 _res = {v___x_3212_, v_tag_3213_};
return _res;
}
}
}
else
{
lean_object* v___x_3214_; lean_object* v___f_3215_; lean_object* v___y_3216_; uint8_t v___y_3217_; 
lean_dec_ref(v___x_3174_);
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v___x_3214_ = lean_box(v___x_3176_);
v___f_3215_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_3215_, 0, v___x_3214_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3147_, v___y_3148_, v___y_3156_);
v___y_3216_ = _res.v0;
v___y_3217_ = _res.v1;
}
if (v___y_3217_ == 0)
{
uint8_t v_hasIntCast_3218_; 
v_hasIntCast_3218_ = lean_ctor_get_uint8(v___y_3216_, sizeof(void*)*5);
lean_dec(v___y_3216_);
if (v_hasIntCast_3218_ == 0)
{
lean_object* v___x_3219_; 
v___x_3219_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_3172_);
lean_dec_ref(v_arg_3172_);
if (!lean_is_scalar(v___x_3219_))
{
lean_object* v___x_3244_; uint8_t v_tag_3245_; 
lean_dec_ref_known(v___x_3219_, 1);
lean_dec_ref(v___f_3215_);
lean_dec_ref(v_arg_3173_);
v___x_3244_ = lean_box(0);
v_tag_3245_ = 0;
struct lean_results_1 _res = {v___x_3244_, v_tag_3245_};
return _res;
}
else
{
lean_object* v___y_3220_; uint8_t v___y_3221_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3220_ = _res.v0;
v___y_3221_ = _res.v1;
}
if (v___y_3221_ == 0)
{
lean_object* v___x_3222_; size_t v___x_3223_; size_t v___x_3224_; uint8_t v___x_3225_; 
v___x_3222_ = l_Lean_Expr_appArg_x21(v___y_3220_);
lean_dec(v___y_3220_);
v___x_3223_ = lean_ptr_addr(v___x_3222_);
lean_dec_ref(v___x_3222_);
v___x_3224_ = lean_ptr_addr(v_arg_3173_);
lean_dec_ref(v_arg_3173_);
v___x_3225_ = lean_usize_dec_eq(v___x_3223_, v___x_3224_);
if (v___x_3225_ == 0)
{
lean_object* v___x_3226_; uint8_t v_tag_3227_; 
lean_dec_ref(v___f_3215_);
v___x_3226_ = lean_box(0);
v_tag_3227_ = 0;
struct lean_results_1 _res = {v___x_3226_, v_tag_3227_};
return _res;
}
else
{
lean_object* v___y_3228_; uint8_t v___y_3229_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3147_, v___y_3148_, v___y_3156_);
v___y_3228_ = _res.v0;
v___y_3229_ = _res.v1;
}
if (v___y_3229_ == 0)
{
lean_object* v_natCasts_3230_; lean_object* v___y_3231_; uint8_t v___y_3232_; 
v_natCasts_3230_ = lean_ctor_get(v___y_3228_, 4);
lean_inc_ref(v_natCasts_3230_);
lean_dec(v___y_3228_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3215_, v___y_3147_, v___y_3148_);
v___y_3231_ = _res.v0;
v___y_3232_ = _res.v1;
}
if (v___y_3232_ == 0)
{
lean_object* v___y_3233_; uint8_t v___y_3234_; 
lean_dec(v___y_3231_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3233_ = _res.v0;
v___y_3234_ = _res.v1;
}
if (v___y_3234_ == 0)
{
lean_object* v___y_3235_; uint8_t v___y_3236_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3235_ = _res.v0;
v___y_3236_ = _res.v1;
}
if (v___y_3236_ == 0)
{
lean_object* v___x_3237_; lean_object* v___y_3238_; uint8_t v___y_3239_; 
v___x_3237_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(v___y_3233_, v___y_3235_, v_natCasts_3230_, v___x_3237_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v___y_3238_ = _res.v0;
v___y_3239_ = _res.v1;
}
lean_dec_ref(v_natCasts_3230_);
struct lean_results_1 _res = {v___y_3238_, v___y_3239_};
return _res;
}
else
{
uint8_t v_tag_3240_; 
lean_dec(v___y_3233_);
lean_dec_ref(v_natCasts_3230_);
v_tag_3240_ = 1;
struct lean_results_1 _res = {v___y_3235_, v_tag_3240_};
return _res;
}
}
else
{
uint8_t v_tag_3241_; 
lean_dec_ref(v_natCasts_3230_);
v_tag_3241_ = 1;
struct lean_results_1 _res = {v___y_3233_, v_tag_3241_};
return _res;
}
}
else
{
lean_dec_ref(v_natCasts_3230_);
struct lean_results_1 _res = {v___y_3231_, v___y_3232_};
return _res;
}
}
else
{
uint8_t v_tag_3242_; 
lean_dec_ref(v___f_3215_);
v_tag_3242_ = 1;
struct lean_results_1 _res = {v___y_3228_, v_tag_3242_};
return _res;
}
}
}
else
{
uint8_t v_tag_3243_; 
lean_dec_ref(v___f_3215_);
lean_dec_ref(v_arg_3173_);
v_tag_3243_ = 1;
struct lean_results_1 _res = {v___y_3220_, v_tag_3243_};
return _res;
}
}
}
else
{
lean_object* v___x_3246_; uint8_t v_tag_3247_; 
lean_dec_ref(v___f_3215_);
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v_arg_3172_);
v___x_3246_ = lean_box(0);
v_tag_3247_ = 0;
struct lean_results_1 _res = {v___x_3246_, v_tag_3247_};
return _res;
}
}
else
{
uint8_t v_tag_3248_; 
lean_dec_ref(v___f_3215_);
lean_dec_ref(v_arg_3173_);
lean_dec_ref(v_arg_3172_);
v_tag_3248_ = 1;
struct lean_results_1 _res = {v___y_3216_, v_tag_3248_};
return _res;
}
}
}
}
}
v___jp_3163_:
{
lean_object* v___x_3164_; uint8_t v_tag_3165_; 
v___x_3164_ = lean_box(0);
v_tag_3165_ = 0;
struct lean_results_1 _res = {v___x_3164_, v_tag_3165_};
return _res;
}
}
else
{
uint8_t v_tag_3249_; 
lean_dec_ref(v___f_3160_);
lean_dec_ref(v___f_3159_);
lean_dec_ref(v_e_3146_);
v_tag_3249_ = 1;
struct lean_results_1 _res = {v___y_3161_, v_tag_3249_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___boxed(lean_object* v_e_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_){
_start:
{
lean_object* v_res_3263_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(v_e_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_);
v_res_3263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3263_, 0, _res.v0);
}
lean_dec(v___y_3261_);
lean_dec_ref(v___y_3260_);
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec(v___y_3251_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0(lean_object* v_a_3264_, lean_object* v_s_3265_){
_start:
{
lean_object* v_toRing_3266_; lean_object* v_invFn_x3f_3267_; lean_object* v_divFn_x3f_3268_; lean_object* v_zpowFn_x3f_3269_; lean_object* v_semiringId_x3f_3270_; lean_object* v_commSemiringInst_3271_; lean_object* v_commRingInst_3272_; lean_object* v_noZeroDivInst_x3f_3273_; lean_object* v_fieldInst_x3f_3274_; lean_object* v_powIdentityInst_x3f_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3307_; 
v_toRing_3266_ = lean_ctor_get(v_s_3265_, 0);
v_invFn_x3f_3267_ = lean_ctor_get(v_s_3265_, 1);
v_divFn_x3f_3268_ = lean_ctor_get(v_s_3265_, 2);
v_zpowFn_x3f_3269_ = lean_ctor_get(v_s_3265_, 3);
v_semiringId_x3f_3270_ = lean_ctor_get(v_s_3265_, 4);
v_commSemiringInst_3271_ = lean_ctor_get(v_s_3265_, 5);
v_commRingInst_3272_ = lean_ctor_get(v_s_3265_, 6);
v_noZeroDivInst_x3f_3273_ = lean_ctor_get(v_s_3265_, 7);
v_fieldInst_x3f_3274_ = lean_ctor_get(v_s_3265_, 8);
v_powIdentityInst_x3f_3275_ = lean_ctor_get(v_s_3265_, 9);
v_isSharedCheck_3307_ = !lean_is_exclusive(v_s_3265_);
if (v_isSharedCheck_3307_ == 0)
{
v___x_3277_ = v_s_3265_;
v_isShared_3278_ = v_isSharedCheck_3307_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3275_);
lean_inc(v_fieldInst_x3f_3274_);
lean_inc(v_noZeroDivInst_x3f_3273_);
lean_inc(v_commRingInst_3272_);
lean_inc(v_commSemiringInst_3271_);
lean_inc(v_semiringId_x3f_3270_);
lean_inc(v_zpowFn_x3f_3269_);
lean_inc(v_divFn_x3f_3268_);
lean_inc(v_invFn_x3f_3267_);
lean_inc(v_toRing_3266_);
lean_dec(v_s_3265_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3307_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v_id_3279_; lean_object* v_type_3280_; lean_object* v_u_3281_; lean_object* v_ringInst_3282_; lean_object* v_semiringInst_3283_; lean_object* v_charInst_x3f_3284_; uint8_t v_symbolicChar_3285_; lean_object* v_addFn_x3f_3286_; lean_object* v_mulFn_x3f_3287_; lean_object* v_subFn_x3f_3288_; lean_object* v_negFn_x3f_3289_; lean_object* v_powFn_x3f_3290_; lean_object* v_natCastFn_x3f_3291_; lean_object* v_natSMulFn_x3f_3292_; lean_object* v_intSMulFn_x3f_3293_; lean_object* v_one_x3f_3294_; lean_object* v___x_3296_; uint8_t v_isShared_3297_; uint8_t v_isSharedCheck_3305_; 
v_id_3279_ = lean_ctor_get(v_toRing_3266_, 0);
v_type_3280_ = lean_ctor_get(v_toRing_3266_, 1);
v_u_3281_ = lean_ctor_get(v_toRing_3266_, 2);
v_ringInst_3282_ = lean_ctor_get(v_toRing_3266_, 3);
v_semiringInst_3283_ = lean_ctor_get(v_toRing_3266_, 4);
v_charInst_x3f_3284_ = lean_ctor_get(v_toRing_3266_, 5);
v_symbolicChar_3285_ = lean_ctor_get_uint8(v_toRing_3266_, sizeof(void*)*16);
v_addFn_x3f_3286_ = lean_ctor_get(v_toRing_3266_, 6);
v_mulFn_x3f_3287_ = lean_ctor_get(v_toRing_3266_, 7);
v_subFn_x3f_3288_ = lean_ctor_get(v_toRing_3266_, 8);
v_negFn_x3f_3289_ = lean_ctor_get(v_toRing_3266_, 9);
v_powFn_x3f_3290_ = lean_ctor_get(v_toRing_3266_, 10);
v_natCastFn_x3f_3291_ = lean_ctor_get(v_toRing_3266_, 12);
v_natSMulFn_x3f_3292_ = lean_ctor_get(v_toRing_3266_, 13);
v_intSMulFn_x3f_3293_ = lean_ctor_get(v_toRing_3266_, 14);
v_one_x3f_3294_ = lean_ctor_get(v_toRing_3266_, 15);
v_isSharedCheck_3305_ = !lean_is_exclusive(v_toRing_3266_);
if (v_isSharedCheck_3305_ == 0)
{
lean_object* v_unused_3306_; 
v_unused_3306_ = lean_ctor_get(v_toRing_3266_, 11);
lean_dec(v_unused_3306_);
v___x_3296_ = v_toRing_3266_;
v_isShared_3297_ = v_isSharedCheck_3305_;
goto v_resetjp_3295_;
}
else
{
lean_inc(v_one_x3f_3294_);
lean_inc(v_intSMulFn_x3f_3293_);
lean_inc(v_natSMulFn_x3f_3292_);
lean_inc(v_natCastFn_x3f_3291_);
lean_inc(v_powFn_x3f_3290_);
lean_inc(v_negFn_x3f_3289_);
lean_inc(v_subFn_x3f_3288_);
lean_inc(v_mulFn_x3f_3287_);
lean_inc(v_addFn_x3f_3286_);
lean_inc(v_charInst_x3f_3284_);
lean_inc(v_semiringInst_3283_);
lean_inc(v_ringInst_3282_);
lean_inc(v_u_3281_);
lean_inc(v_type_3280_);
lean_inc(v_id_3279_);
lean_dec(v_toRing_3266_);
v___x_3296_ = lean_box(0);
v_isShared_3297_ = v_isSharedCheck_3305_;
goto v_resetjp_3295_;
}
v_resetjp_3295_:
{
lean_object* v___x_3298_; lean_object* v___x_3300_; 
v___x_3298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3298_, 0, v_a_3264_);
if (v_isShared_3297_ == 0)
{
lean_ctor_set(v___x_3296_, 11, v___x_3298_);
v___x_3300_ = v___x_3296_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3304_; 
v_reuseFailAlloc_3304_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3304_, 0, v_id_3279_);
lean_ctor_set(v_reuseFailAlloc_3304_, 1, v_type_3280_);
lean_ctor_set(v_reuseFailAlloc_3304_, 2, v_u_3281_);
lean_ctor_set(v_reuseFailAlloc_3304_, 3, v_ringInst_3282_);
lean_ctor_set(v_reuseFailAlloc_3304_, 4, v_semiringInst_3283_);
lean_ctor_set(v_reuseFailAlloc_3304_, 5, v_charInst_x3f_3284_);
lean_ctor_set(v_reuseFailAlloc_3304_, 6, v_addFn_x3f_3286_);
lean_ctor_set(v_reuseFailAlloc_3304_, 7, v_mulFn_x3f_3287_);
lean_ctor_set(v_reuseFailAlloc_3304_, 8, v_subFn_x3f_3288_);
lean_ctor_set(v_reuseFailAlloc_3304_, 9, v_negFn_x3f_3289_);
lean_ctor_set(v_reuseFailAlloc_3304_, 10, v_powFn_x3f_3290_);
lean_ctor_set(v_reuseFailAlloc_3304_, 11, v___x_3298_);
lean_ctor_set(v_reuseFailAlloc_3304_, 12, v_natCastFn_x3f_3291_);
lean_ctor_set(v_reuseFailAlloc_3304_, 13, v_natSMulFn_x3f_3292_);
lean_ctor_set(v_reuseFailAlloc_3304_, 14, v_intSMulFn_x3f_3293_);
lean_ctor_set(v_reuseFailAlloc_3304_, 15, v_one_x3f_3294_);
lean_ctor_set_uint8(v_reuseFailAlloc_3304_, sizeof(void*)*16, v_symbolicChar_3285_);
v___x_3300_ = v_reuseFailAlloc_3304_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
lean_object* v___x_3302_; 
if (v_isShared_3278_ == 0)
{
lean_ctor_set(v___x_3277_, 0, v___x_3300_);
v___x_3302_ = v___x_3277_;
goto v_reusejp_3301_;
}
else
{
lean_object* v_reuseFailAlloc_3303_; 
v_reuseFailAlloc_3303_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3303_, 0, v___x_3300_);
lean_ctor_set(v_reuseFailAlloc_3303_, 1, v_invFn_x3f_3267_);
lean_ctor_set(v_reuseFailAlloc_3303_, 2, v_divFn_x3f_3268_);
lean_ctor_set(v_reuseFailAlloc_3303_, 3, v_zpowFn_x3f_3269_);
lean_ctor_set(v_reuseFailAlloc_3303_, 4, v_semiringId_x3f_3270_);
lean_ctor_set(v_reuseFailAlloc_3303_, 5, v_commSemiringInst_3271_);
lean_ctor_set(v_reuseFailAlloc_3303_, 6, v_commRingInst_3272_);
lean_ctor_set(v_reuseFailAlloc_3303_, 7, v_noZeroDivInst_x3f_3273_);
lean_ctor_set(v_reuseFailAlloc_3303_, 8, v_fieldInst_x3f_3274_);
lean_ctor_set(v_reuseFailAlloc_3303_, 9, v_powIdentityInst_x3f_3275_);
v___x_3302_ = v_reuseFailAlloc_3303_;
goto v_reusejp_3301_;
}
v_reusejp_3301_:
{
return v___x_3302_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_){
_start:
{
lean_object* v___y_3320_; uint8_t v___y_3321_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3320_ = _res.v0;
v___y_3321_ = _res.v1;
}
if (v___y_3321_ == 0)
{
lean_object* v_toRing_3322_; lean_object* v_intCastFn_x3f_3323_; 
v_toRing_3322_ = lean_ctor_get(v___y_3320_, 0);
lean_inc_ref(v_toRing_3322_);
lean_dec(v___y_3320_);
v_intCastFn_x3f_3323_ = lean_ctor_get(v_toRing_3322_, 11);
if (lean_obj_tag(v_intCastFn_x3f_3323_) == 1)
{
lean_object* v_val_3324_; uint8_t v_tag_3325_; 
lean_inc_ref(v_intCastFn_x3f_3323_);
lean_dec_ref(v_toRing_3322_);
v_val_3324_ = lean_ctor_get(v_intCastFn_x3f_3323_, 0);
lean_inc(v_val_3324_);
lean_dec_ref_known(v_intCastFn_x3f_3323_, 1);
v_tag_3325_ = 0;
struct lean_results_1 _res = {v_val_3324_, v_tag_3325_};
return _res;
}
else
{
lean_object* v_type_3326_; lean_object* v_u_3327_; lean_object* v_ringInst_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v_inst_x27_3333_; lean_object* v_inst_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v_instType_3357_; lean_object* v___y_3358_; uint8_t v___y_3359_; 
v_type_3326_ = lean_ctor_get(v_toRing_3322_, 1);
lean_inc_ref_n(v_type_3326_, 3);
v_u_3327_ = lean_ctor_get(v_toRing_3322_, 2);
lean_inc(v_u_3327_);
v_ringInst_3328_ = lean_ctor_get(v_toRing_3322_, 3);
lean_inc_ref(v_ringInst_3328_);
lean_dec_ref(v_toRing_3322_);
v___x_3329_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0));
v___x_3330_ = lean_box(0);
v___x_3331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3331_, 0, v_u_3327_);
lean_ctor_set(v___x_3331_, 1, v___x_3330_);
lean_inc_ref_n(v___x_3331_, 2);
v___x_3332_ = l_Lean_mkConst(v___x_3329_, v___x_3331_);
v_inst_x27_3333_ = l_Lean_mkAppB(v___x_3332_, v_type_3326_, v_ringInst_3328_);
v___x_3355_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1));
v___x_3356_ = l_Lean_mkConst(v___x_3355_, v___x_3331_);
v_instType_3357_ = l_Lean_Expr_app___override(v___x_3356_, v_type_3326_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3357_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3358_ = _res.v0;
v___y_3359_ = _res.v1;
}
if (v___y_3359_ == 0)
{
if (!lean_is_scalar(v___y_3358_))
{
lean_object* v_val_3360_; lean_object* v___x_3361_; lean_object* v___y_3362_; uint8_t v___y_3363_; 
v_val_3360_ = lean_ctor_get(v___y_3358_, 0);
lean_inc_n(v_val_3360_, 2);
lean_dec_ref_known(v___y_3358_, 1);
v___x_3361_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3361_, v_val_3360_, v_inst_x27_3333_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
lean_dec(v___y_3362_);
v_inst_3335_ = v_val_3360_;
v___y_3336_ = v___y_3308_;
v___y_3337_ = v___y_3313_;
v___y_3338_ = v___y_3314_;
v___y_3339_ = v___y_3315_;
v___y_3340_ = v___y_3316_;
v___y_3341_ = v___y_3317_;
v___y_3342_ = v___y_3318_;
goto v___jp_3334_;
}
else
{
uint8_t v_tag_3364_; 
lean_dec(v_val_3360_);
lean_dec_ref_known(v___x_3331_, 2);
lean_dec_ref(v_type_3326_);
v_tag_3364_ = 1;
struct lean_results_1 _res = {v___y_3362_, v_tag_3364_};
return _res;
}
}
else
{
v_inst_3335_ = v_inst_x27_3333_;
v___y_3336_ = v___y_3308_;
v___y_3337_ = v___y_3313_;
v___y_3338_ = v___y_3314_;
v___y_3339_ = v___y_3315_;
v___y_3340_ = v___y_3316_;
v___y_3341_ = v___y_3317_;
v___y_3342_ = v___y_3318_;
goto v___jp_3334_;
}
}
else
{
uint8_t v_tag_3365_; 
lean_dec_ref(v_inst_x27_3333_);
lean_dec_ref_known(v___x_3331_, 2);
lean_dec_ref(v_type_3326_);
v_tag_3365_ = 1;
struct lean_results_1 _res = {v___y_3358_, v_tag_3365_};
return _res;
}
v___jp_3334_:
{
lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___y_3346_; uint8_t v___y_3347_; 
v___x_3343_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3344_ = l_Lean_mkConst(v___x_3343_, v___x_3331_);
v___x_3345_ = l_Lean_mkAppB(v___x_3344_, v_type_3326_, v_inst_3335_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_3345_, v___y_3337_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
v___y_3346_ = _res.v0;
v___y_3347_ = _res.v1;
}
if (v___y_3347_ == 0)
{
lean_object* v___y_3348_; uint8_t v___y_3349_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_3346_, v___y_3337_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
v___y_3348_ = _res.v0;
v___y_3349_ = _res.v1;
}
if (v___y_3349_ == 0)
{
lean_object* v___f_3350_; lean_object* v___y_3351_; uint8_t v___y_3352_; 
lean_inc(v___y_3348_);
v___f_3350_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_3350_, 0, v___y_3348_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3350_, v___y_3336_, v___y_3338_);
v___y_3351_ = _res.v0;
v___y_3352_ = _res.v1;
}
if (v___y_3352_ == 0)
{
uint8_t v_tag_3353_; 
lean_dec(v___y_3351_);
v_tag_3353_ = 0;
struct lean_results_1 _res = {v___y_3348_, v_tag_3353_};
return _res;
}
else
{
uint8_t v_tag_3354_; 
lean_dec(v___y_3348_);
v_tag_3354_ = 1;
struct lean_results_1 _res = {v___y_3351_, v_tag_3354_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3348_, v___y_3349_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3346_, v___y_3347_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3366_; 
v_tag_3366_ = 1;
struct lean_results_1 _res = {v___y_3320_, v_tag_3366_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___boxed(lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_){
_start:
{
lean_object* v_res_3379_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
lean_dec(v___y_3377_);
lean_dec_ref(v___y_3376_);
lean_dec(v___y_3375_);
lean_dec_ref(v___y_3374_);
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec_ref(v___y_3367_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(uint8_t v___x_3380_, lean_object* v_s_3381_){
_start:
{
lean_object* v_toRingState_3382_; lean_object* v_denoteEntries_3383_; lean_object* v_nextId_3384_; lean_object* v_steps_3385_; lean_object* v_queue_3386_; lean_object* v_basis_3387_; lean_object* v_diseqs_3388_; uint8_t v_recheck_3389_; lean_object* v_invSet_3390_; lean_object* v_powIdentityVarCount_3391_; lean_object* v_numEq0_x3f_3392_; uint8_t v_numEq0Updated_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3415_; 
v_toRingState_3382_ = lean_ctor_get(v_s_3381_, 0);
v_denoteEntries_3383_ = lean_ctor_get(v_s_3381_, 1);
v_nextId_3384_ = lean_ctor_get(v_s_3381_, 2);
v_steps_3385_ = lean_ctor_get(v_s_3381_, 3);
v_queue_3386_ = lean_ctor_get(v_s_3381_, 4);
v_basis_3387_ = lean_ctor_get(v_s_3381_, 5);
v_diseqs_3388_ = lean_ctor_get(v_s_3381_, 6);
v_recheck_3389_ = lean_ctor_get_uint8(v_s_3381_, sizeof(void*)*10);
v_invSet_3390_ = lean_ctor_get(v_s_3381_, 7);
v_powIdentityVarCount_3391_ = lean_ctor_get(v_s_3381_, 8);
v_numEq0_x3f_3392_ = lean_ctor_get(v_s_3381_, 9);
v_numEq0Updated_3393_ = lean_ctor_get_uint8(v_s_3381_, sizeof(void*)*10 + 1);
v_isSharedCheck_3415_ = !lean_is_exclusive(v_s_3381_);
if (v_isSharedCheck_3415_ == 0)
{
v___x_3395_ = v_s_3381_;
v_isShared_3396_ = v_isSharedCheck_3415_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_numEq0_x3f_3392_);
lean_inc(v_powIdentityVarCount_3391_);
lean_inc(v_invSet_3390_);
lean_inc(v_diseqs_3388_);
lean_inc(v_basis_3387_);
lean_inc(v_queue_3386_);
lean_inc(v_steps_3385_);
lean_inc(v_nextId_3384_);
lean_inc(v_denoteEntries_3383_);
lean_inc(v_toRingState_3382_);
lean_dec(v_s_3381_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3415_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v_vars_3397_; lean_object* v_varMap_3398_; lean_object* v_denote_3399_; lean_object* v_natCastSet_3400_; lean_object* v___x_3402_; uint8_t v_isShared_3403_; uint8_t v_isSharedCheck_3413_; 
v_vars_3397_ = lean_ctor_get(v_toRingState_3382_, 0);
v_varMap_3398_ = lean_ctor_get(v_toRingState_3382_, 1);
v_denote_3399_ = lean_ctor_get(v_toRingState_3382_, 2);
v_natCastSet_3400_ = lean_ctor_get(v_toRingState_3382_, 3);
v_isSharedCheck_3413_ = !lean_is_exclusive(v_toRingState_3382_);
if (v_isSharedCheck_3413_ == 0)
{
lean_object* v_unused_3414_; 
v_unused_3414_ = lean_ctor_get(v_toRingState_3382_, 4);
lean_dec(v_unused_3414_);
v___x_3402_ = v_toRingState_3382_;
v_isShared_3403_ = v_isSharedCheck_3413_;
goto v_resetjp_3401_;
}
else
{
lean_inc(v_natCastSet_3400_);
lean_inc(v_denote_3399_);
lean_inc(v_varMap_3398_);
lean_inc(v_vars_3397_);
lean_dec(v_toRingState_3382_);
v___x_3402_ = lean_box(0);
v_isShared_3403_ = v_isSharedCheck_3413_;
goto v_resetjp_3401_;
}
v_resetjp_3401_:
{
lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3408_; 
v___x_3404_ = lean_unsigned_to_nat(32u);
v___x_3405_ = lean_mk_empty_array_with_capacity(v___x_3404_);
lean_dec_ref(v___x_3405_);
v___x_3406_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1);
if (v_isShared_3403_ == 0)
{
lean_ctor_set(v___x_3402_, 4, v___x_3406_);
v___x_3408_ = v___x_3402_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v_vars_3397_);
lean_ctor_set(v_reuseFailAlloc_3412_, 1, v_varMap_3398_);
lean_ctor_set(v_reuseFailAlloc_3412_, 2, v_denote_3399_);
lean_ctor_set(v_reuseFailAlloc_3412_, 3, v_natCastSet_3400_);
lean_ctor_set(v_reuseFailAlloc_3412_, 4, v___x_3406_);
v___x_3408_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
lean_object* v___x_3410_; 
lean_ctor_set_uint8(v___x_3408_, sizeof(void*)*5, v___x_3380_);
if (v_isShared_3396_ == 0)
{
lean_ctor_set(v___x_3395_, 0, v___x_3408_);
v___x_3410_ = v___x_3395_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3408_);
lean_ctor_set(v_reuseFailAlloc_3411_, 1, v_denoteEntries_3383_);
lean_ctor_set(v_reuseFailAlloc_3411_, 2, v_nextId_3384_);
lean_ctor_set(v_reuseFailAlloc_3411_, 3, v_steps_3385_);
lean_ctor_set(v_reuseFailAlloc_3411_, 4, v_queue_3386_);
lean_ctor_set(v_reuseFailAlloc_3411_, 5, v_basis_3387_);
lean_ctor_set(v_reuseFailAlloc_3411_, 6, v_diseqs_3388_);
lean_ctor_set(v_reuseFailAlloc_3411_, 7, v_invSet_3390_);
lean_ctor_set(v_reuseFailAlloc_3411_, 8, v_powIdentityVarCount_3391_);
lean_ctor_set(v_reuseFailAlloc_3411_, 9, v_numEq0_x3f_3392_);
lean_ctor_set_uint8(v_reuseFailAlloc_3411_, sizeof(void*)*10, v_recheck_3389_);
lean_ctor_set_uint8(v_reuseFailAlloc_3411_, sizeof(void*)*10 + 1, v_numEq0Updated_3393_);
v___x_3410_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
return v___x_3410_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed(lean_object* v___x_3416_, lean_object* v_s_3417_){
_start:
{
uint8_t v___x_113238__boxed_3418_; lean_object* v_res_3419_; 
v___x_113238__boxed_3418_ = lean_unbox(v___x_3416_);
v_res_3419_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(v___x_113238__boxed_3418_, v_s_3417_);
return v_res_3419_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(lean_object* v_u_3420_, lean_object* v_type_3421_, lean_object* v_semiringInst_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v_inst_x27_3434_; lean_object* v_inst_3436_; lean_object* v___y_3437_; lean_object* v___y_3438_; lean_object* v___y_3439_; lean_object* v___y_3440_; lean_object* v___y_3441_; lean_object* v___y_3442_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v_instType_3452_; lean_object* v___y_3453_; uint8_t v___y_3454_; 
v___x_3430_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0));
v___x_3431_ = lean_box(0);
v___x_3432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3432_, 0, v_u_3420_);
lean_ctor_set(v___x_3432_, 1, v___x_3431_);
lean_inc_ref_n(v___x_3432_, 2);
v___x_3433_ = l_Lean_mkConst(v___x_3430_, v___x_3432_);
lean_inc_ref_n(v_type_3421_, 2);
v_inst_x27_3434_ = l_Lean_mkAppB(v___x_3433_, v_type_3421_, v_semiringInst_3422_);
v___x_3450_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1));
v___x_3451_ = l_Lean_mkConst(v___x_3450_, v___x_3432_);
v_instType_3452_ = l_Lean_Expr_app___override(v___x_3451_, v_type_3421_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3452_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
v___y_3453_ = _res.v0;
v___y_3454_ = _res.v1;
}
if (v___y_3454_ == 0)
{
if (!lean_is_scalar(v___y_3453_))
{
lean_object* v_val_3455_; lean_object* v___x_3456_; lean_object* v___y_3457_; uint8_t v___y_3458_; 
v_val_3455_ = lean_ctor_get(v___y_3453_, 0);
lean_inc_n(v_val_3455_, 2);
lean_dec_ref_known(v___y_3453_, 1);
v___x_3456_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3456_, v_val_3455_, v_inst_x27_3434_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
v___y_3457_ = _res.v0;
v___y_3458_ = _res.v1;
}
if (v___y_3458_ == 0)
{
lean_dec(v___y_3457_);
v_inst_3436_ = v_val_3455_;
v___y_3437_ = v___y_3423_;
v___y_3438_ = v___y_3424_;
v___y_3439_ = v___y_3425_;
v___y_3440_ = v___y_3426_;
v___y_3441_ = v___y_3427_;
v___y_3442_ = v___y_3428_;
goto v___jp_3435_;
}
else
{
uint8_t v_tag_3459_; 
lean_dec(v_val_3455_);
lean_dec_ref_known(v___x_3432_, 2);
lean_dec_ref(v_type_3421_);
v_tag_3459_ = 1;
struct lean_results_1 _res = {v___y_3457_, v_tag_3459_};
return _res;
}
}
else
{
v_inst_3436_ = v_inst_x27_3434_;
v___y_3437_ = v___y_3423_;
v___y_3438_ = v___y_3424_;
v___y_3439_ = v___y_3425_;
v___y_3440_ = v___y_3426_;
v___y_3441_ = v___y_3427_;
v___y_3442_ = v___y_3428_;
goto v___jp_3435_;
}
}
else
{
uint8_t v_tag_3460_; 
lean_dec_ref(v_inst_x27_3434_);
lean_dec_ref_known(v___x_3432_, 2);
lean_dec_ref(v_type_3421_);
v_tag_3460_ = 1;
struct lean_results_1 _res = {v___y_3453_, v_tag_3460_};
return _res;
}
v___jp_3435_:
{
lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___y_3446_; uint8_t v___y_3447_; 
v___x_3443_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3444_ = l_Lean_mkConst(v___x_3443_, v___x_3432_);
v___x_3445_ = l_Lean_mkAppB(v___x_3444_, v_type_3421_, v_inst_3436_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_3445_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_);
v___y_3446_ = _res.v0;
v___y_3447_ = _res.v1;
}
if (v___y_3447_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_3446_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_);
}
else
{
struct lean_results_1 _res = {v___y_3446_, v___y_3447_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_u_3461_, lean_object* v_type_3462_, lean_object* v_semiringInst_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_){
_start:
{
lean_object* v_res_3471_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_3461_, v_type_3462_, v_semiringInst_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_);
v_res_3471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3471_, 0, _res.v0);
}
lean_dec(v___y_3469_);
lean_dec_ref(v___y_3468_);
lean_dec(v___y_3467_);
lean_dec_ref(v___y_3466_);
lean_dec(v___y_3465_);
lean_dec_ref(v___y_3464_);
return v_res_3471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0(lean_object* v_a_3472_, lean_object* v_s_3473_){
_start:
{
lean_object* v_toRing_3474_; lean_object* v_invFn_x3f_3475_; lean_object* v_divFn_x3f_3476_; lean_object* v_zpowFn_x3f_3477_; lean_object* v_semiringId_x3f_3478_; lean_object* v_commSemiringInst_3479_; lean_object* v_commRingInst_3480_; lean_object* v_noZeroDivInst_x3f_3481_; lean_object* v_fieldInst_x3f_3482_; lean_object* v_powIdentityInst_x3f_3483_; lean_object* v___x_3485_; uint8_t v_isShared_3486_; uint8_t v_isSharedCheck_3515_; 
v_toRing_3474_ = lean_ctor_get(v_s_3473_, 0);
v_invFn_x3f_3475_ = lean_ctor_get(v_s_3473_, 1);
v_divFn_x3f_3476_ = lean_ctor_get(v_s_3473_, 2);
v_zpowFn_x3f_3477_ = lean_ctor_get(v_s_3473_, 3);
v_semiringId_x3f_3478_ = lean_ctor_get(v_s_3473_, 4);
v_commSemiringInst_3479_ = lean_ctor_get(v_s_3473_, 5);
v_commRingInst_3480_ = lean_ctor_get(v_s_3473_, 6);
v_noZeroDivInst_x3f_3481_ = lean_ctor_get(v_s_3473_, 7);
v_fieldInst_x3f_3482_ = lean_ctor_get(v_s_3473_, 8);
v_powIdentityInst_x3f_3483_ = lean_ctor_get(v_s_3473_, 9);
v_isSharedCheck_3515_ = !lean_is_exclusive(v_s_3473_);
if (v_isSharedCheck_3515_ == 0)
{
v___x_3485_ = v_s_3473_;
v_isShared_3486_ = v_isSharedCheck_3515_;
goto v_resetjp_3484_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3483_);
lean_inc(v_fieldInst_x3f_3482_);
lean_inc(v_noZeroDivInst_x3f_3481_);
lean_inc(v_commRingInst_3480_);
lean_inc(v_commSemiringInst_3479_);
lean_inc(v_semiringId_x3f_3478_);
lean_inc(v_zpowFn_x3f_3477_);
lean_inc(v_divFn_x3f_3476_);
lean_inc(v_invFn_x3f_3475_);
lean_inc(v_toRing_3474_);
lean_dec(v_s_3473_);
v___x_3485_ = lean_box(0);
v_isShared_3486_ = v_isSharedCheck_3515_;
goto v_resetjp_3484_;
}
v_resetjp_3484_:
{
lean_object* v_id_3487_; lean_object* v_type_3488_; lean_object* v_u_3489_; lean_object* v_ringInst_3490_; lean_object* v_semiringInst_3491_; lean_object* v_charInst_x3f_3492_; uint8_t v_symbolicChar_3493_; lean_object* v_addFn_x3f_3494_; lean_object* v_mulFn_x3f_3495_; lean_object* v_subFn_x3f_3496_; lean_object* v_negFn_x3f_3497_; lean_object* v_powFn_x3f_3498_; lean_object* v_intCastFn_x3f_3499_; lean_object* v_natSMulFn_x3f_3500_; lean_object* v_intSMulFn_x3f_3501_; lean_object* v_one_x3f_3502_; lean_object* v___x_3504_; uint8_t v_isShared_3505_; uint8_t v_isSharedCheck_3513_; 
v_id_3487_ = lean_ctor_get(v_toRing_3474_, 0);
v_type_3488_ = lean_ctor_get(v_toRing_3474_, 1);
v_u_3489_ = lean_ctor_get(v_toRing_3474_, 2);
v_ringInst_3490_ = lean_ctor_get(v_toRing_3474_, 3);
v_semiringInst_3491_ = lean_ctor_get(v_toRing_3474_, 4);
v_charInst_x3f_3492_ = lean_ctor_get(v_toRing_3474_, 5);
v_symbolicChar_3493_ = lean_ctor_get_uint8(v_toRing_3474_, sizeof(void*)*16);
v_addFn_x3f_3494_ = lean_ctor_get(v_toRing_3474_, 6);
v_mulFn_x3f_3495_ = lean_ctor_get(v_toRing_3474_, 7);
v_subFn_x3f_3496_ = lean_ctor_get(v_toRing_3474_, 8);
v_negFn_x3f_3497_ = lean_ctor_get(v_toRing_3474_, 9);
v_powFn_x3f_3498_ = lean_ctor_get(v_toRing_3474_, 10);
v_intCastFn_x3f_3499_ = lean_ctor_get(v_toRing_3474_, 11);
v_natSMulFn_x3f_3500_ = lean_ctor_get(v_toRing_3474_, 13);
v_intSMulFn_x3f_3501_ = lean_ctor_get(v_toRing_3474_, 14);
v_one_x3f_3502_ = lean_ctor_get(v_toRing_3474_, 15);
v_isSharedCheck_3513_ = !lean_is_exclusive(v_toRing_3474_);
if (v_isSharedCheck_3513_ == 0)
{
lean_object* v_unused_3514_; 
v_unused_3514_ = lean_ctor_get(v_toRing_3474_, 12);
lean_dec(v_unused_3514_);
v___x_3504_ = v_toRing_3474_;
v_isShared_3505_ = v_isSharedCheck_3513_;
goto v_resetjp_3503_;
}
else
{
lean_inc(v_one_x3f_3502_);
lean_inc(v_intSMulFn_x3f_3501_);
lean_inc(v_natSMulFn_x3f_3500_);
lean_inc(v_intCastFn_x3f_3499_);
lean_inc(v_powFn_x3f_3498_);
lean_inc(v_negFn_x3f_3497_);
lean_inc(v_subFn_x3f_3496_);
lean_inc(v_mulFn_x3f_3495_);
lean_inc(v_addFn_x3f_3494_);
lean_inc(v_charInst_x3f_3492_);
lean_inc(v_semiringInst_3491_);
lean_inc(v_ringInst_3490_);
lean_inc(v_u_3489_);
lean_inc(v_type_3488_);
lean_inc(v_id_3487_);
lean_dec(v_toRing_3474_);
v___x_3504_ = lean_box(0);
v_isShared_3505_ = v_isSharedCheck_3513_;
goto v_resetjp_3503_;
}
v_resetjp_3503_:
{
lean_object* v___x_3506_; lean_object* v___x_3508_; 
v___x_3506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3506_, 0, v_a_3472_);
if (v_isShared_3505_ == 0)
{
lean_ctor_set(v___x_3504_, 12, v___x_3506_);
v___x_3508_ = v___x_3504_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_id_3487_);
lean_ctor_set(v_reuseFailAlloc_3512_, 1, v_type_3488_);
lean_ctor_set(v_reuseFailAlloc_3512_, 2, v_u_3489_);
lean_ctor_set(v_reuseFailAlloc_3512_, 3, v_ringInst_3490_);
lean_ctor_set(v_reuseFailAlloc_3512_, 4, v_semiringInst_3491_);
lean_ctor_set(v_reuseFailAlloc_3512_, 5, v_charInst_x3f_3492_);
lean_ctor_set(v_reuseFailAlloc_3512_, 6, v_addFn_x3f_3494_);
lean_ctor_set(v_reuseFailAlloc_3512_, 7, v_mulFn_x3f_3495_);
lean_ctor_set(v_reuseFailAlloc_3512_, 8, v_subFn_x3f_3496_);
lean_ctor_set(v_reuseFailAlloc_3512_, 9, v_negFn_x3f_3497_);
lean_ctor_set(v_reuseFailAlloc_3512_, 10, v_powFn_x3f_3498_);
lean_ctor_set(v_reuseFailAlloc_3512_, 11, v_intCastFn_x3f_3499_);
lean_ctor_set(v_reuseFailAlloc_3512_, 12, v___x_3506_);
lean_ctor_set(v_reuseFailAlloc_3512_, 13, v_natSMulFn_x3f_3500_);
lean_ctor_set(v_reuseFailAlloc_3512_, 14, v_intSMulFn_x3f_3501_);
lean_ctor_set(v_reuseFailAlloc_3512_, 15, v_one_x3f_3502_);
lean_ctor_set_uint8(v_reuseFailAlloc_3512_, sizeof(void*)*16, v_symbolicChar_3493_);
v___x_3508_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v___x_3510_; 
if (v_isShared_3486_ == 0)
{
lean_ctor_set(v___x_3485_, 0, v___x_3508_);
v___x_3510_ = v___x_3485_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v___x_3508_);
lean_ctor_set(v_reuseFailAlloc_3511_, 1, v_invFn_x3f_3475_);
lean_ctor_set(v_reuseFailAlloc_3511_, 2, v_divFn_x3f_3476_);
lean_ctor_set(v_reuseFailAlloc_3511_, 3, v_zpowFn_x3f_3477_);
lean_ctor_set(v_reuseFailAlloc_3511_, 4, v_semiringId_x3f_3478_);
lean_ctor_set(v_reuseFailAlloc_3511_, 5, v_commSemiringInst_3479_);
lean_ctor_set(v_reuseFailAlloc_3511_, 6, v_commRingInst_3480_);
lean_ctor_set(v_reuseFailAlloc_3511_, 7, v_noZeroDivInst_x3f_3481_);
lean_ctor_set(v_reuseFailAlloc_3511_, 8, v_fieldInst_x3f_3482_);
lean_ctor_set(v_reuseFailAlloc_3511_, 9, v_powIdentityInst_x3f_3483_);
v___x_3510_ = v_reuseFailAlloc_3511_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
return v___x_3510_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_){
_start:
{
lean_object* v___y_3528_; uint8_t v___y_3529_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_, v___y_3526_);
v___y_3528_ = _res.v0;
v___y_3529_ = _res.v1;
}
if (v___y_3529_ == 0)
{
lean_object* v_toRing_3530_; lean_object* v_natCastFn_x3f_3531_; 
v_toRing_3530_ = lean_ctor_get(v___y_3528_, 0);
lean_inc_ref(v_toRing_3530_);
lean_dec(v___y_3528_);
v_natCastFn_x3f_3531_ = lean_ctor_get(v_toRing_3530_, 12);
if (lean_obj_tag(v_natCastFn_x3f_3531_) == 1)
{
lean_object* v_val_3532_; uint8_t v_tag_3533_; 
lean_inc_ref(v_natCastFn_x3f_3531_);
lean_dec_ref(v_toRing_3530_);
v_val_3532_ = lean_ctor_get(v_natCastFn_x3f_3531_, 0);
lean_inc(v_val_3532_);
lean_dec_ref_known(v_natCastFn_x3f_3531_, 1);
v_tag_3533_ = 0;
struct lean_results_1 _res = {v_val_3532_, v_tag_3533_};
return _res;
}
else
{
lean_object* v_type_3534_; lean_object* v_u_3535_; lean_object* v_semiringInst_3536_; lean_object* v___y_3537_; uint8_t v___y_3538_; 
v_type_3534_ = lean_ctor_get(v_toRing_3530_, 1);
lean_inc_ref(v_type_3534_);
v_u_3535_ = lean_ctor_get(v_toRing_3530_, 2);
lean_inc(v_u_3535_);
v_semiringInst_3536_ = lean_ctor_get(v_toRing_3530_, 4);
lean_inc_ref(v_semiringInst_3536_);
lean_dec_ref(v_toRing_3530_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_3535_, v_type_3534_, v_semiringInst_3536_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_, v___y_3526_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
if (v___y_3538_ == 0)
{
lean_object* v___f_3539_; lean_object* v___y_3540_; uint8_t v___y_3541_; 
lean_inc(v___y_3537_);
v___f_3539_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0), 2, 1);
lean_closure_set(v___f_3539_, 0, v___y_3537_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3539_, v___y_3516_, v___y_3522_);
v___y_3540_ = _res.v0;
v___y_3541_ = _res.v1;
}
if (v___y_3541_ == 0)
{
uint8_t v_tag_3542_; 
lean_dec(v___y_3540_);
v_tag_3542_ = 0;
struct lean_results_1 _res = {v___y_3537_, v_tag_3542_};
return _res;
}
else
{
uint8_t v_tag_3543_; 
lean_dec(v___y_3537_);
v_tag_3543_ = 1;
struct lean_results_1 _res = {v___y_3540_, v_tag_3543_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3537_, v___y_3538_};
return _res;
}
}
}
else
{
uint8_t v_tag_3544_; 
v_tag_3544_ = 1;
struct lean_results_1 _res = {v___y_3528_, v_tag_3544_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___boxed(lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_){
_start:
{
lean_object* v_res_3557_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_, v___y_3553_, v___y_3554_, v___y_3555_);
v_res_3557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3557_, 0, _res.v0);
}
lean_dec(v___y_3555_);
lean_dec_ref(v___y_3554_);
lean_dec(v___y_3553_);
lean_dec_ref(v___y_3552_);
lean_dec(v___y_3551_);
lean_dec_ref(v___y_3550_);
lean_dec(v___y_3549_);
lean_dec_ref(v___y_3548_);
lean_dec(v___y_3547_);
lean_dec(v___y_3546_);
lean_dec_ref(v___y_3545_);
return v_res_3557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2(lean_object* v_e_3558_, lean_object* v_s_3559_){
_start:
{
lean_object* v_toRingState_3560_; lean_object* v_denoteEntries_3561_; lean_object* v_nextId_3562_; lean_object* v_steps_3563_; lean_object* v_queue_3564_; lean_object* v_basis_3565_; lean_object* v_diseqs_3566_; uint8_t v_recheck_3567_; lean_object* v_invSet_3568_; lean_object* v_powIdentityVarCount_3569_; lean_object* v_numEq0_x3f_3570_; uint8_t v_numEq0Updated_3571_; lean_object* v___x_3573_; uint8_t v_isShared_3574_; uint8_t v_isSharedCheck_3592_; 
v_toRingState_3560_ = lean_ctor_get(v_s_3559_, 0);
v_denoteEntries_3561_ = lean_ctor_get(v_s_3559_, 1);
v_nextId_3562_ = lean_ctor_get(v_s_3559_, 2);
v_steps_3563_ = lean_ctor_get(v_s_3559_, 3);
v_queue_3564_ = lean_ctor_get(v_s_3559_, 4);
v_basis_3565_ = lean_ctor_get(v_s_3559_, 5);
v_diseqs_3566_ = lean_ctor_get(v_s_3559_, 6);
v_recheck_3567_ = lean_ctor_get_uint8(v_s_3559_, sizeof(void*)*10);
v_invSet_3568_ = lean_ctor_get(v_s_3559_, 7);
v_powIdentityVarCount_3569_ = lean_ctor_get(v_s_3559_, 8);
v_numEq0_x3f_3570_ = lean_ctor_get(v_s_3559_, 9);
v_numEq0Updated_3571_ = lean_ctor_get_uint8(v_s_3559_, sizeof(void*)*10 + 1);
v_isSharedCheck_3592_ = !lean_is_exclusive(v_s_3559_);
if (v_isSharedCheck_3592_ == 0)
{
v___x_3573_ = v_s_3559_;
v_isShared_3574_ = v_isSharedCheck_3592_;
goto v_resetjp_3572_;
}
else
{
lean_inc(v_numEq0_x3f_3570_);
lean_inc(v_powIdentityVarCount_3569_);
lean_inc(v_invSet_3568_);
lean_inc(v_diseqs_3566_);
lean_inc(v_basis_3565_);
lean_inc(v_queue_3564_);
lean_inc(v_steps_3563_);
lean_inc(v_nextId_3562_);
lean_inc(v_denoteEntries_3561_);
lean_inc(v_toRingState_3560_);
lean_dec(v_s_3559_);
v___x_3573_ = lean_box(0);
v_isShared_3574_ = v_isSharedCheck_3592_;
goto v_resetjp_3572_;
}
v_resetjp_3572_:
{
lean_object* v_vars_3575_; lean_object* v_varMap_3576_; lean_object* v_denote_3577_; lean_object* v_natCastSet_3578_; lean_object* v_natCasts_3579_; uint8_t v_hasIntCast_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3591_; 
v_vars_3575_ = lean_ctor_get(v_toRingState_3560_, 0);
v_varMap_3576_ = lean_ctor_get(v_toRingState_3560_, 1);
v_denote_3577_ = lean_ctor_get(v_toRingState_3560_, 2);
v_natCastSet_3578_ = lean_ctor_get(v_toRingState_3560_, 3);
v_natCasts_3579_ = lean_ctor_get(v_toRingState_3560_, 4);
v_hasIntCast_3580_ = lean_ctor_get_uint8(v_toRingState_3560_, sizeof(void*)*5);
v_isSharedCheck_3591_ = !lean_is_exclusive(v_toRingState_3560_);
if (v_isSharedCheck_3591_ == 0)
{
v___x_3582_ = v_toRingState_3560_;
v_isShared_3583_ = v_isSharedCheck_3591_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_natCasts_3579_);
lean_inc(v_natCastSet_3578_);
lean_inc(v_denote_3577_);
lean_inc(v_varMap_3576_);
lean_inc(v_vars_3575_);
lean_dec(v_toRingState_3560_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3591_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
lean_object* v___x_3584_; lean_object* v___x_3586_; 
v___x_3584_ = l_Lean_PersistentArray_push___redArg(v_natCasts_3579_, v_e_3558_);
if (v_isShared_3583_ == 0)
{
lean_ctor_set(v___x_3582_, 4, v___x_3584_);
v___x_3586_ = v___x_3582_;
goto v_reusejp_3585_;
}
else
{
lean_object* v_reuseFailAlloc_3590_; 
v_reuseFailAlloc_3590_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3590_, 0, v_vars_3575_);
lean_ctor_set(v_reuseFailAlloc_3590_, 1, v_varMap_3576_);
lean_ctor_set(v_reuseFailAlloc_3590_, 2, v_denote_3577_);
lean_ctor_set(v_reuseFailAlloc_3590_, 3, v_natCastSet_3578_);
lean_ctor_set(v_reuseFailAlloc_3590_, 4, v___x_3584_);
lean_ctor_set_uint8(v_reuseFailAlloc_3590_, sizeof(void*)*5, v_hasIntCast_3580_);
v___x_3586_ = v_reuseFailAlloc_3590_;
goto v_reusejp_3585_;
}
v_reusejp_3585_:
{
lean_object* v___x_3588_; 
if (v_isShared_3574_ == 0)
{
lean_ctor_set(v___x_3573_, 0, v___x_3586_);
v___x_3588_ = v___x_3573_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3589_; 
v_reuseFailAlloc_3589_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_3589_, 0, v___x_3586_);
lean_ctor_set(v_reuseFailAlloc_3589_, 1, v_denoteEntries_3561_);
lean_ctor_set(v_reuseFailAlloc_3589_, 2, v_nextId_3562_);
lean_ctor_set(v_reuseFailAlloc_3589_, 3, v_steps_3563_);
lean_ctor_set(v_reuseFailAlloc_3589_, 4, v_queue_3564_);
lean_ctor_set(v_reuseFailAlloc_3589_, 5, v_basis_3565_);
lean_ctor_set(v_reuseFailAlloc_3589_, 6, v_diseqs_3566_);
lean_ctor_set(v_reuseFailAlloc_3589_, 7, v_invSet_3568_);
lean_ctor_set(v_reuseFailAlloc_3589_, 8, v_powIdentityVarCount_3569_);
lean_ctor_set(v_reuseFailAlloc_3589_, 9, v_numEq0_x3f_3570_);
lean_ctor_set_uint8(v_reuseFailAlloc_3589_, sizeof(void*)*10, v_recheck_3567_);
lean_ctor_set_uint8(v_reuseFailAlloc_3589_, sizeof(void*)*10 + 1, v_numEq0Updated_3571_);
v___x_3588_ = v_reuseFailAlloc_3589_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
return v___x_3588_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(lean_object* v_____do__lift_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_){
_start:
{
lean_object* v_toRingState_3606_; uint8_t v_tag_3607_; 
v_toRingState_3606_ = lean_ctor_get(v_____do__lift_3593_, 0);
v_tag_3607_ = 0;
lean_inc_ref(v_toRingState_3606_);
struct lean_results_1 _res = {v_toRingState_3606_, v_tag_3607_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0___boxed(lean_object* v_____do__lift_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_){
_start:
{
lean_object* v_res_3621_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_____do__lift_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_, v___y_3619_);
v_res_3621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3621_, 0, _res.v0);
}
lean_dec(v___y_3619_);
lean_dec_ref(v___y_3618_);
lean_dec(v___y_3617_);
lean_dec_ref(v___y_3616_);
lean_dec(v___y_3615_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec_ref(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec(v___y_3610_);
lean_dec_ref(v___y_3609_);
lean_dec_ref(v_____do__lift_3608_);
return v_res_3621_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(lean_object* v___x_3622_, lean_object* v_a_3623_, lean_object* v_as_3624_, size_t v_i_3625_, size_t v_stop_3626_, lean_object* v_b_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_){
_start:
{
uint8_t v___x_3636_; 
v___x_3636_ = lean_usize_dec_eq(v_i_3625_, v_stop_3626_);
if (v___x_3636_ == 0)
{
lean_object* v___x_3637_; lean_object* v___y_3638_; uint8_t v___y_3639_; 
v___x_3637_ = lean_array_uget_borrowed(v_as_3624_, v_i_3625_);
lean_inc(v___x_3637_);
lean_inc_ref(v_a_3623_);
lean_inc_ref(v___x_3622_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v___x_3622_, v_a_3623_, v___x_3637_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_);
v___y_3638_ = _res.v0;
v___y_3639_ = _res.v1;
}
if (v___y_3639_ == 0)
{
size_t v___x_3640_; size_t v___x_3641_; 
v___x_3640_ = ((size_t)1ULL);
v___x_3641_ = lean_usize_add(v_i_3625_, v___x_3640_);
v_i_3625_ = v___x_3641_;
v_b_3627_ = v___y_3638_;
goto _start;
}
else
{
lean_dec_ref(v_a_3623_);
lean_dec_ref(v___x_3622_);
struct lean_results_1 _res = {v___y_3638_, v___y_3639_};
return _res;
}
}
else
{
uint8_t v_tag_3644_; 
lean_dec_ref(v_a_3623_);
lean_dec_ref(v___x_3622_);
v_tag_3644_ = 0;
struct lean_results_1 _res = {v_b_3627_, v_tag_3644_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg___boxed(lean_object* v___x_3645_, lean_object* v_a_3646_, lean_object* v_as_3647_, lean_object* v_i_3648_, lean_object* v_stop_3649_, lean_object* v_b_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_){
_start:
{
size_t v_i_boxed_3659_; size_t v_stop_boxed_3660_; lean_object* v_res_3661_; 
v_i_boxed_3659_ = lean_unbox_usize(v_i_3648_);
lean_dec(v_i_3648_);
v_stop_boxed_3660_ = lean_unbox_usize(v_stop_3649_);
lean_dec(v_stop_3649_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_3645_, v_a_3646_, v_as_3647_, v_i_boxed_3659_, v_stop_boxed_3660_, v_b_3650_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_);
v_res_3661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3661_, 0, _res.v0);
}
lean_dec(v___y_3657_);
lean_dec_ref(v___y_3656_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec_ref(v_as_3647_);
return v_res_3661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(lean_object* v___x_3662_, lean_object* v_a_3663_, lean_object* v_x_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_){
_start:
{
if (lean_ptr_tag(v_x_3664_) == 0)
{
lean_object* v_cs_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v_cs_3677_ = lean_ctor_get(v_x_3664_, 0);
v___x_3678_ = lean_unsigned_to_nat(0u);
v___x_3679_ = lean_array_get_size(v_cs_3677_);
v___x_3680_ = lean_box(0);
v___x_3681_ = lean_nat_dec_lt(v___x_3678_, v___x_3679_);
if (v___x_3681_ == 0)
{
uint8_t v_tag_3682_; 
lean_dec_ref(v_a_3663_);
lean_dec_ref(v___x_3662_);
v_tag_3682_ = 0;
struct lean_results_1 _res = {v___x_3680_, v_tag_3682_};
return _res;
}
else
{
size_t v___x_3683_; size_t v___x_3684_; 
v___x_3683_ = ((size_t)0ULL);
v___x_3684_ = lean_usize_of_nat(v___x_3679_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_3662_, v_a_3663_, v_cs_3677_, v___x_3683_, v___x_3684_, v___x_3680_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_);
}
}
else
{
lean_object* v_vs_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; uint8_t v___x_3691_; 
v_vs_3687_ = lean_ctor_get(v_x_3664_, 0);
v___x_3688_ = lean_unsigned_to_nat(0u);
v___x_3689_ = lean_array_get_size(v_vs_3687_);
v___x_3690_ = lean_box(0);
v___x_3691_ = lean_nat_dec_lt(v___x_3688_, v___x_3689_);
if (v___x_3691_ == 0)
{
uint8_t v_tag_3692_; 
lean_dec_ref(v_a_3663_);
lean_dec_ref(v___x_3662_);
v_tag_3692_ = 0;
struct lean_results_1 _res = {v___x_3690_, v_tag_3692_};
return _res;
}
else
{
size_t v___x_3693_; size_t v___x_3694_; 
v___x_3693_ = ((size_t)0ULL);
v___x_3694_ = lean_usize_of_nat(v___x_3689_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_3662_, v_a_3663_, v_vs_3687_, v___x_3693_, v___x_3694_, v___x_3690_, v___y_3666_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(lean_object* v___x_3697_, lean_object* v_a_3698_, lean_object* v_as_3699_, size_t v_i_3700_, size_t v_stop_3701_, lean_object* v_b_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_){
_start:
{
uint8_t v___x_3715_; 
v___x_3715_ = lean_usize_dec_eq(v_i_3700_, v_stop_3701_);
if (v___x_3715_ == 0)
{
lean_object* v___x_3716_; lean_object* v___y_3717_; uint8_t v___y_3718_; 
v___x_3716_ = lean_array_uget_borrowed(v_as_3699_, v_i_3700_);
lean_inc_ref(v_a_3698_);
lean_inc_ref(v___x_3697_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_3697_, v_a_3698_, v___x_3716_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_);
v___y_3717_ = _res.v0;
v___y_3718_ = _res.v1;
}
if (v___y_3718_ == 0)
{
size_t v___x_3719_; size_t v___x_3720_; 
v___x_3719_ = ((size_t)1ULL);
v___x_3720_ = lean_usize_add(v_i_3700_, v___x_3719_);
v_i_3700_ = v___x_3720_;
v_b_3702_ = v___y_3717_;
goto _start;
}
else
{
lean_dec_ref(v_a_3698_);
lean_dec_ref(v___x_3697_);
struct lean_results_1 _res = {v___y_3717_, v___y_3718_};
return _res;
}
}
else
{
uint8_t v_tag_3723_; 
lean_dec_ref(v_a_3698_);
lean_dec_ref(v___x_3697_);
v_tag_3723_ = 0;
struct lean_results_1 _res = {v_b_3702_, v_tag_3723_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15___boxed(lean_object** _args){
lean_object* v___x_3724_ = _args[0];
lean_object* v_a_3725_ = _args[1];
lean_object* v_as_3726_ = _args[2];
lean_object* v_i_3727_ = _args[3];
lean_object* v_stop_3728_ = _args[4];
lean_object* v_b_3729_ = _args[5];
lean_object* v___y_3730_ = _args[6];
lean_object* v___y_3731_ = _args[7];
lean_object* v___y_3732_ = _args[8];
lean_object* v___y_3733_ = _args[9];
lean_object* v___y_3734_ = _args[10];
lean_object* v___y_3735_ = _args[11];
lean_object* v___y_3736_ = _args[12];
lean_object* v___y_3737_ = _args[13];
lean_object* v___y_3738_ = _args[14];
lean_object* v___y_3739_ = _args[15];
lean_object* v___y_3740_ = _args[16];
lean_object* v___y_3741_ = _args[17];
_start:
{
size_t v_i_boxed_3742_; size_t v_stop_boxed_3743_; lean_object* v_res_3744_; 
v_i_boxed_3742_ = lean_unbox_usize(v_i_3727_);
lean_dec(v_i_3727_);
v_stop_boxed_3743_ = lean_unbox_usize(v_stop_3728_);
lean_dec(v_stop_3728_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_3724_, v_a_3725_, v_as_3726_, v_i_boxed_3742_, v_stop_boxed_3743_, v_b_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_);
v_res_3744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3744_, 0, _res.v0);
}
lean_dec(v___y_3740_);
lean_dec_ref(v___y_3739_);
lean_dec(v___y_3738_);
lean_dec_ref(v___y_3737_);
lean_dec(v___y_3736_);
lean_dec_ref(v___y_3735_);
lean_dec(v___y_3734_);
lean_dec_ref(v___y_3733_);
lean_dec(v___y_3732_);
lean_dec(v___y_3731_);
lean_dec_ref(v___y_3730_);
lean_dec_ref(v_as_3726_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14___boxed(lean_object* v___x_3745_, lean_object* v_a_3746_, lean_object* v_x_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v_res_3760_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_3745_, v_a_3746_, v_x_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_);
v_res_3760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3760_, 0, _res.v0);
}
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec_ref(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v___y_3750_);
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec_ref(v_x_3747_);
return v_res_3760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(lean_object* v___x_3761_, lean_object* v_a_3762_, lean_object* v_x_3763_, size_t v_x_3764_, size_t v_x_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_){
_start:
{
if (lean_ptr_tag(v_x_3763_) == 0)
{
lean_object* v_cs_3778_; lean_object* v___x_3779_; size_t v___x_3780_; lean_object* v_j_3781_; lean_object* v___x_3782_; size_t v___x_3783_; size_t v___x_3784_; size_t v___x_3785_; size_t v___x_3786_; size_t v___x_3787_; size_t v___x_3788_; lean_object* v___y_3789_; uint8_t v___y_3790_; 
v_cs_3778_ = lean_ctor_get(v_x_3763_, 0);
v___x_3779_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0);
v___x_3780_ = lean_usize_shift_right(v_x_3764_, v_x_3765_);
v_j_3781_ = lean_usize_to_nat(v___x_3780_);
v___x_3782_ = lean_array_get_borrowed(v___x_3779_, v_cs_3778_, v_j_3781_);
v___x_3783_ = ((size_t)1ULL);
v___x_3784_ = lean_usize_shift_left(v___x_3783_, v_x_3765_);
v___x_3785_ = lean_usize_sub(v___x_3784_, v___x_3783_);
v___x_3786_ = lean_usize_land(v_x_3764_, v___x_3785_);
v___x_3787_ = ((size_t)5ULL);
v___x_3788_ = lean_usize_sub(v_x_3765_, v___x_3787_);
lean_inc_ref(v_a_3762_);
lean_inc_ref(v___x_3761_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_3761_, v_a_3762_, v___x_3782_, v___x_3786_, v___x_3788_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_);
v___y_3789_ = _res.v0;
v___y_3790_ = _res.v1;
}
if (v___y_3790_ == 0)
{
lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; uint8_t v___x_3795_; 
lean_dec(v___y_3789_);
v___x_3791_ = lean_unsigned_to_nat(1u);
v___x_3792_ = lean_nat_add(v_j_3781_, v___x_3791_);
lean_dec(v_j_3781_);
v___x_3793_ = lean_array_get_size(v_cs_3778_);
v___x_3794_ = lean_box(0);
v___x_3795_ = lean_nat_dec_lt(v___x_3792_, v___x_3793_);
if (v___x_3795_ == 0)
{
uint8_t v_tag_3796_; 
lean_dec(v___x_3792_);
lean_dec_ref(v_a_3762_);
lean_dec_ref(v___x_3761_);
v_tag_3796_ = 0;
struct lean_results_1 _res = {v___x_3794_, v_tag_3796_};
return _res;
}
else
{
size_t v___x_3797_; size_t v___x_3798_; 
v___x_3797_ = lean_usize_of_nat(v___x_3792_);
lean_dec(v___x_3792_);
v___x_3798_ = lean_usize_of_nat(v___x_3793_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_3761_, v_a_3762_, v_cs_3778_, v___x_3797_, v___x_3798_, v___x_3794_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_);
}
}
else
{
lean_dec(v_j_3781_);
lean_dec_ref(v_a_3762_);
lean_dec_ref(v___x_3761_);
struct lean_results_1 _res = {v___y_3789_, v___y_3790_};
return _res;
}
}
else
{
lean_object* v_vs_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; uint8_t v___x_3805_; 
v_vs_3801_ = lean_ctor_get(v_x_3763_, 0);
v___x_3802_ = lean_usize_to_nat(v_x_3764_);
v___x_3803_ = lean_array_get_size(v_vs_3801_);
v___x_3804_ = lean_box(0);
v___x_3805_ = lean_nat_dec_lt(v___x_3802_, v___x_3803_);
if (v___x_3805_ == 0)
{
uint8_t v_tag_3806_; 
lean_dec(v___x_3802_);
lean_dec_ref(v_a_3762_);
lean_dec_ref(v___x_3761_);
v_tag_3806_ = 0;
struct lean_results_1 _res = {v___x_3804_, v_tag_3806_};
return _res;
}
else
{
size_t v___x_3807_; size_t v___x_3808_; 
v___x_3807_ = lean_usize_of_nat(v___x_3802_);
lean_dec(v___x_3802_);
v___x_3808_ = lean_usize_of_nat(v___x_3803_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_3761_, v_a_3762_, v_vs_3801_, v___x_3807_, v___x_3808_, v___x_3804_, v___y_3767_, v___y_3771_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8___boxed(lean_object** _args){
lean_object* v___x_3811_ = _args[0];
lean_object* v_a_3812_ = _args[1];
lean_object* v_x_3813_ = _args[2];
lean_object* v_x_3814_ = _args[3];
lean_object* v_x_3815_ = _args[4];
lean_object* v___y_3816_ = _args[5];
lean_object* v___y_3817_ = _args[6];
lean_object* v___y_3818_ = _args[7];
lean_object* v___y_3819_ = _args[8];
lean_object* v___y_3820_ = _args[9];
lean_object* v___y_3821_ = _args[10];
lean_object* v___y_3822_ = _args[11];
lean_object* v___y_3823_ = _args[12];
lean_object* v___y_3824_ = _args[13];
lean_object* v___y_3825_ = _args[14];
lean_object* v___y_3826_ = _args[15];
lean_object* v___y_3827_ = _args[16];
_start:
{
size_t v_x_113787__boxed_3828_; size_t v_x_113788__boxed_3829_; lean_object* v_res_3830_; 
v_x_113787__boxed_3828_ = lean_unbox_usize(v_x_3814_);
lean_dec(v_x_3814_);
v_x_113788__boxed_3829_ = lean_unbox_usize(v_x_3815_);
lean_dec(v_x_3815_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_3811_, v_a_3812_, v_x_3813_, v_x_113787__boxed_3828_, v_x_113788__boxed_3829_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_);
v_res_3830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3830_, 0, _res.v0);
}
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
lean_dec(v___y_3824_);
lean_dec_ref(v___y_3823_);
lean_dec(v___y_3822_);
lean_dec_ref(v___y_3821_);
lean_dec(v___y_3820_);
lean_dec_ref(v___y_3819_);
lean_dec(v___y_3818_);
lean_dec(v___y_3817_);
lean_dec_ref(v___y_3816_);
lean_dec_ref(v_x_3813_);
return v_res_3830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(lean_object* v___x_3831_, lean_object* v_a_3832_, lean_object* v_t_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_){
_start:
{
lean_object* v_root_3846_; lean_object* v_tail_3847_; lean_object* v___y_3848_; uint8_t v___y_3849_; 
v_root_3846_ = lean_ctor_get(v_t_3833_, 0);
v_tail_3847_ = lean_ctor_get(v_t_3833_, 1);
lean_inc_ref(v_a_3832_);
lean_inc_ref(v___x_3831_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_3831_, v_a_3832_, v_root_3846_, v___y_3834_, v___y_3835_, v___y_3836_, v___y_3837_, v___y_3838_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_);
v___y_3848_ = _res.v0;
v___y_3849_ = _res.v1;
}
if (v___y_3849_ == 0)
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; uint8_t v___x_3853_; 
lean_dec(v___y_3848_);
v___x_3850_ = lean_unsigned_to_nat(0u);
v___x_3851_ = lean_array_get_size(v_tail_3847_);
v___x_3852_ = lean_box(0);
v___x_3853_ = lean_nat_dec_lt(v___x_3850_, v___x_3851_);
if (v___x_3853_ == 0)
{
uint8_t v_tag_3854_; 
lean_dec_ref(v_a_3832_);
lean_dec_ref(v___x_3831_);
v_tag_3854_ = 0;
struct lean_results_1 _res = {v___x_3852_, v_tag_3854_};
return _res;
}
else
{
size_t v___x_3855_; size_t v___x_3856_; 
v___x_3855_ = ((size_t)0ULL);
v___x_3856_ = lean_usize_of_nat(v___x_3851_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_3831_, v_a_3832_, v_tail_3847_, v___x_3855_, v___x_3856_, v___x_3852_, v___y_3835_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_);
}
}
else
{
lean_dec_ref(v_a_3832_);
lean_dec_ref(v___x_3831_);
struct lean_results_1 _res = {v___y_3848_, v___y_3849_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10___boxed(lean_object* v___x_3859_, lean_object* v_a_3860_, lean_object* v_t_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_){
_start:
{
lean_object* v_res_3874_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(v___x_3859_, v_a_3860_, v_t_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v_res_3874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3874_, 0, _res.v0);
}
lean_dec(v___y_3872_);
lean_dec_ref(v___y_3871_);
lean_dec(v___y_3870_);
lean_dec_ref(v___y_3869_);
lean_dec(v___y_3868_);
lean_dec_ref(v___y_3867_);
lean_dec(v___y_3866_);
lean_dec_ref(v___y_3865_);
lean_dec(v___y_3864_);
lean_dec(v___y_3863_);
lean_dec_ref(v___y_3862_);
lean_dec_ref(v_t_3861_);
return v_res_3874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(lean_object* v___x_3875_, lean_object* v_a_3876_, lean_object* v_t_3877_, lean_object* v_start_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_){
_start:
{
lean_object* v___x_3891_; uint8_t v___x_3892_; 
v___x_3891_ = lean_unsigned_to_nat(0u);
v___x_3892_ = lean_nat_dec_eq(v_start_3878_, v___x_3891_);
if (v___x_3892_ == 0)
{
lean_object* v_root_3893_; lean_object* v_tail_3894_; size_t v_shift_3895_; lean_object* v_tailOff_3896_; uint8_t v___x_3897_; 
v_root_3893_ = lean_ctor_get(v_t_3877_, 0);
v_tail_3894_ = lean_ctor_get(v_t_3877_, 1);
v_shift_3895_ = lean_ctor_get_usize(v_t_3877_, 4);
v_tailOff_3896_ = lean_ctor_get(v_t_3877_, 3);
v___x_3897_ = lean_nat_dec_le(v_tailOff_3896_, v_start_3878_);
if (v___x_3897_ == 0)
{
size_t v___x_3898_; lean_object* v___y_3899_; uint8_t v___y_3900_; 
v___x_3898_ = lean_usize_of_nat(v_start_3878_);
lean_inc_ref(v_a_3876_);
lean_inc_ref(v___x_3875_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_3875_, v_a_3876_, v_root_3893_, v___x_3898_, v_shift_3895_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_);
v___y_3899_ = _res.v0;
v___y_3900_ = _res.v1;
}
if (v___y_3900_ == 0)
{
lean_object* v___x_3901_; lean_object* v___x_3902_; uint8_t v___x_3903_; 
lean_dec(v___y_3899_);
v___x_3901_ = lean_array_get_size(v_tail_3894_);
v___x_3902_ = lean_box(0);
v___x_3903_ = lean_nat_dec_lt(v___x_3891_, v___x_3901_);
if (v___x_3903_ == 0)
{
uint8_t v_tag_3904_; 
lean_dec_ref(v_a_3876_);
lean_dec_ref(v___x_3875_);
v_tag_3904_ = 0;
struct lean_results_1 _res = {v___x_3902_, v_tag_3904_};
return _res;
}
else
{
size_t v___x_3905_; size_t v___x_3906_; 
v___x_3905_ = ((size_t)0ULL);
v___x_3906_ = lean_usize_of_nat(v___x_3901_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_3875_, v_a_3876_, v_tail_3894_, v___x_3905_, v___x_3906_, v___x_3902_, v___y_3880_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_);
}
}
else
{
lean_dec_ref(v_a_3876_);
lean_dec_ref(v___x_3875_);
struct lean_results_1 _res = {v___y_3899_, v___y_3900_};
return _res;
}
}
else
{
lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; uint8_t v___x_3912_; 
v___x_3909_ = lean_nat_sub(v_start_3878_, v_tailOff_3896_);
v___x_3910_ = lean_array_get_size(v_tail_3894_);
v___x_3911_ = lean_box(0);
v___x_3912_ = lean_nat_dec_lt(v___x_3909_, v___x_3910_);
if (v___x_3912_ == 0)
{
uint8_t v_tag_3913_; 
lean_dec(v___x_3909_);
lean_dec_ref(v_a_3876_);
lean_dec_ref(v___x_3875_);
v_tag_3913_ = 0;
struct lean_results_1 _res = {v___x_3911_, v_tag_3913_};
return _res;
}
else
{
size_t v___x_3914_; size_t v___x_3915_; 
v___x_3914_ = lean_usize_of_nat(v___x_3909_);
lean_dec(v___x_3909_);
v___x_3915_ = lean_usize_of_nat(v___x_3910_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_3875_, v_a_3876_, v_tail_3894_, v___x_3914_, v___x_3915_, v___x_3911_, v___y_3880_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(v___x_3875_, v_a_3876_, v_t_3877_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4___boxed(lean_object* v___x_3920_, lean_object* v_a_3921_, lean_object* v_t_3922_, lean_object* v_start_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_){
_start:
{
lean_object* v_res_3936_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(v___x_3920_, v_a_3921_, v_t_3922_, v_start_3923_, v___y_3924_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_, v___y_3934_);
v_res_3936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3936_, 0, _res.v0);
}
lean_dec(v___y_3934_);
lean_dec_ref(v___y_3933_);
lean_dec(v___y_3932_);
lean_dec_ref(v___y_3931_);
lean_dec(v___y_3930_);
lean_dec_ref(v___y_3929_);
lean_dec(v___y_3928_);
lean_dec_ref(v___y_3927_);
lean_dec(v___y_3926_);
lean_dec(v___y_3925_);
lean_dec_ref(v___y_3924_);
lean_dec(v_start_3923_);
lean_dec_ref(v_t_3922_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1(lean_object* v_e_3937_, lean_object* v_s_3938_){
_start:
{
lean_object* v_toRingState_3939_; lean_object* v_denoteEntries_3940_; lean_object* v_nextId_3941_; lean_object* v_steps_3942_; lean_object* v_queue_3943_; lean_object* v_basis_3944_; lean_object* v_diseqs_3945_; uint8_t v_recheck_3946_; lean_object* v_invSet_3947_; lean_object* v_powIdentityVarCount_3948_; lean_object* v_numEq0_x3f_3949_; uint8_t v_numEq0Updated_3950_; lean_object* v___x_3952_; uint8_t v_isShared_3953_; uint8_t v_isSharedCheck_3972_; 
v_toRingState_3939_ = lean_ctor_get(v_s_3938_, 0);
v_denoteEntries_3940_ = lean_ctor_get(v_s_3938_, 1);
v_nextId_3941_ = lean_ctor_get(v_s_3938_, 2);
v_steps_3942_ = lean_ctor_get(v_s_3938_, 3);
v_queue_3943_ = lean_ctor_get(v_s_3938_, 4);
v_basis_3944_ = lean_ctor_get(v_s_3938_, 5);
v_diseqs_3945_ = lean_ctor_get(v_s_3938_, 6);
v_recheck_3946_ = lean_ctor_get_uint8(v_s_3938_, sizeof(void*)*10);
v_invSet_3947_ = lean_ctor_get(v_s_3938_, 7);
v_powIdentityVarCount_3948_ = lean_ctor_get(v_s_3938_, 8);
v_numEq0_x3f_3949_ = lean_ctor_get(v_s_3938_, 9);
v_numEq0Updated_3950_ = lean_ctor_get_uint8(v_s_3938_, sizeof(void*)*10 + 1);
v_isSharedCheck_3972_ = !lean_is_exclusive(v_s_3938_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3952_ = v_s_3938_;
v_isShared_3953_ = v_isSharedCheck_3972_;
goto v_resetjp_3951_;
}
else
{
lean_inc(v_numEq0_x3f_3949_);
lean_inc(v_powIdentityVarCount_3948_);
lean_inc(v_invSet_3947_);
lean_inc(v_diseqs_3945_);
lean_inc(v_basis_3944_);
lean_inc(v_queue_3943_);
lean_inc(v_steps_3942_);
lean_inc(v_nextId_3941_);
lean_inc(v_denoteEntries_3940_);
lean_inc(v_toRingState_3939_);
lean_dec(v_s_3938_);
v___x_3952_ = lean_box(0);
v_isShared_3953_ = v_isSharedCheck_3972_;
goto v_resetjp_3951_;
}
v_resetjp_3951_:
{
lean_object* v_vars_3954_; lean_object* v_varMap_3955_; lean_object* v_denote_3956_; lean_object* v_natCastSet_3957_; lean_object* v_natCasts_3958_; uint8_t v_hasIntCast_3959_; lean_object* v___x_3961_; uint8_t v_isShared_3962_; uint8_t v_isSharedCheck_3971_; 
v_vars_3954_ = lean_ctor_get(v_toRingState_3939_, 0);
v_varMap_3955_ = lean_ctor_get(v_toRingState_3939_, 1);
v_denote_3956_ = lean_ctor_get(v_toRingState_3939_, 2);
v_natCastSet_3957_ = lean_ctor_get(v_toRingState_3939_, 3);
v_natCasts_3958_ = lean_ctor_get(v_toRingState_3939_, 4);
v_hasIntCast_3959_ = lean_ctor_get_uint8(v_toRingState_3939_, sizeof(void*)*5);
v_isSharedCheck_3971_ = !lean_is_exclusive(v_toRingState_3939_);
if (v_isSharedCheck_3971_ == 0)
{
v___x_3961_ = v_toRingState_3939_;
v_isShared_3962_ = v_isSharedCheck_3971_;
goto v_resetjp_3960_;
}
else
{
lean_inc(v_natCasts_3958_);
lean_inc(v_natCastSet_3957_);
lean_inc(v_denote_3956_);
lean_inc(v_varMap_3955_);
lean_inc(v_vars_3954_);
lean_dec(v_toRingState_3939_);
v___x_3961_ = lean_box(0);
v_isShared_3962_ = v_isSharedCheck_3971_;
goto v_resetjp_3960_;
}
v_resetjp_3960_:
{
lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3966_; 
v___x_3963_ = lean_box(0);
v___x_3964_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_natCastSet_3957_, v_e_3937_, v___x_3963_);
if (v_isShared_3962_ == 0)
{
lean_ctor_set(v___x_3961_, 3, v___x_3964_);
v___x_3966_ = v___x_3961_;
goto v_reusejp_3965_;
}
else
{
lean_object* v_reuseFailAlloc_3970_; 
v_reuseFailAlloc_3970_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3970_, 0, v_vars_3954_);
lean_ctor_set(v_reuseFailAlloc_3970_, 1, v_varMap_3955_);
lean_ctor_set(v_reuseFailAlloc_3970_, 2, v_denote_3956_);
lean_ctor_set(v_reuseFailAlloc_3970_, 3, v___x_3964_);
lean_ctor_set(v_reuseFailAlloc_3970_, 4, v_natCasts_3958_);
lean_ctor_set_uint8(v_reuseFailAlloc_3970_, sizeof(void*)*5, v_hasIntCast_3959_);
v___x_3966_ = v_reuseFailAlloc_3970_;
goto v_reusejp_3965_;
}
v_reusejp_3965_:
{
lean_object* v___x_3968_; 
if (v_isShared_3953_ == 0)
{
lean_ctor_set(v___x_3952_, 0, v___x_3966_);
v___x_3968_ = v___x_3952_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v___x_3966_);
lean_ctor_set(v_reuseFailAlloc_3969_, 1, v_denoteEntries_3940_);
lean_ctor_set(v_reuseFailAlloc_3969_, 2, v_nextId_3941_);
lean_ctor_set(v_reuseFailAlloc_3969_, 3, v_steps_3942_);
lean_ctor_set(v_reuseFailAlloc_3969_, 4, v_queue_3943_);
lean_ctor_set(v_reuseFailAlloc_3969_, 5, v_basis_3944_);
lean_ctor_set(v_reuseFailAlloc_3969_, 6, v_diseqs_3945_);
lean_ctor_set(v_reuseFailAlloc_3969_, 7, v_invSet_3947_);
lean_ctor_set(v_reuseFailAlloc_3969_, 8, v_powIdentityVarCount_3948_);
lean_ctor_set(v_reuseFailAlloc_3969_, 9, v_numEq0_x3f_3949_);
lean_ctor_set_uint8(v_reuseFailAlloc_3969_, sizeof(void*)*10, v_recheck_3946_);
lean_ctor_set_uint8(v_reuseFailAlloc_3969_, sizeof(void*)*10 + 1, v_numEq0Updated_3950_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(lean_object* v_e_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
lean_object* v___f_3986_; lean_object* v___f_3987_; lean_object* v___y_3988_; uint8_t v___y_3989_; 
lean_inc_ref_n(v_e_3973_, 3);
v___f_3986_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1), 2, 1);
lean_closure_set(v___f_3986_, 0, v_e_3973_);
v___f_3987_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2), 2, 1);
lean_closure_set(v___f_3987_, 0, v_e_3973_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3973_, v___y_3982_);
v___y_3988_ = _res.v0;
v___y_3989_ = _res.v1;
}
if (v___y_3989_ == 0)
{
lean_object* v___x_3993_; uint8_t v___x_3994_; 
v___x_3993_ = l_Lean_Expr_cleanupAnnotations(v___y_3988_);
lean_dec(v___y_3988_);
v___x_3994_ = l_Lean_Expr_isApp(v___x_3993_);
if (v___x_3994_ == 0)
{
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
goto v___jp_3990_;
}
else
{
lean_object* v___x_3995_; uint8_t v___x_3996_; 
v___x_3995_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3993_);
v___x_3996_ = l_Lean_Expr_isApp(v___x_3995_);
if (v___x_3996_ == 0)
{
lean_dec_ref(v___x_3995_);
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
goto v___jp_3990_;
}
else
{
lean_object* v___x_3997_; uint8_t v___x_3998_; 
v___x_3997_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3995_);
v___x_3998_ = l_Lean_Expr_isApp(v___x_3997_);
if (v___x_3998_ == 0)
{
lean_dec_ref(v___x_3997_);
lean_dec_ref(v___x_3995_);
lean_dec_ref(v___x_3993_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
goto v___jp_3990_;
}
else
{
lean_object* v_arg_3999_; lean_object* v_arg_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; uint8_t v___x_4003_; 
v_arg_3999_ = lean_ctor_get(v___x_3993_, 1);
lean_inc_ref(v_arg_3999_);
lean_dec_ref(v___x_3993_);
v_arg_4000_ = lean_ctor_get(v___x_3995_, 1);
lean_inc_ref(v_arg_4000_);
lean_dec_ref(v___x_3995_);
v___x_4001_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3997_);
lean_dec_ref(v___x_3997_);
v___x_4002_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_4003_ = l_Lean_Expr_isConstOf(v___x_4001_, v___x_4002_);
if (v___x_4003_ == 0)
{
lean_object* v___x_4004_; uint8_t v___x_4005_; 
v___x_4004_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4005_ = l_Lean_Expr_isConstOf(v___x_4001_, v___x_4004_);
lean_dec_ref(v___x_4001_);
if (v___x_4005_ == 0)
{
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v_arg_3999_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
goto v___jp_3990_;
}
else
{
uint8_t v___x_4006_; 
v___x_4006_ = l_Lean_Meta_Sym_isNatValue(v_arg_3999_);
lean_dec_ref(v_arg_3999_);
if (v___x_4006_ == 0)
{
lean_object* v___y_4007_; uint8_t v___y_4008_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3974_, v___y_3975_, v___y_3983_);
v___y_4007_ = _res.v0;
v___y_4008_ = _res.v1;
}
if (v___y_4008_ == 0)
{
lean_object* v___y_4009_; uint8_t v___y_4010_; lean_object* v_natCastSet_4011_; uint8_t v___x_4012_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v___y_4007_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4009_ = _res.v0;
v___y_4010_ = _res.v1;
}
lean_dec(v___y_4007_);
v_natCastSet_4011_ = lean_ctor_get(v___y_4009_, 3);
lean_inc_ref(v_natCastSet_4011_);
lean_dec(v___y_4009_);
v___x_4012_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_natCastSet_4011_, v_e_3973_);
lean_dec_ref(v_natCastSet_4011_);
if (v___x_4012_ == 0)
{
lean_object* v___y_4013_; uint8_t v___y_4014_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4013_ = _res.v0;
v___y_4014_ = _res.v1;
}
if (v___y_4014_ == 0)
{
lean_object* v___x_4015_; size_t v___x_4016_; size_t v___x_4017_; uint8_t v___x_4018_; 
v___x_4015_ = l_Lean_Expr_appArg_x21(v___y_4013_);
lean_dec(v___y_4013_);
v___x_4016_ = lean_ptr_addr(v___x_4015_);
lean_dec_ref(v___x_4015_);
v___x_4017_ = lean_ptr_addr(v_arg_4000_);
lean_dec_ref(v_arg_4000_);
v___x_4018_ = lean_usize_dec_eq(v___x_4016_, v___x_4017_);
if (v___x_4018_ == 0)
{
lean_object* v___x_4019_; uint8_t v_tag_4020_; 
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v___x_4019_ = lean_box(0);
v_tag_4020_ = 0;
struct lean_results_1 _res = {v___x_4019_, v_tag_4020_};
return _res;
}
else
{
lean_object* v___y_4021_; uint8_t v___y_4022_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_3986_, v___y_3974_, v___y_3975_);
v___y_4021_ = _res.v0;
v___y_4022_ = _res.v1;
}
if (v___y_4022_ == 0)
{
lean_object* v___y_4023_; uint8_t v___y_4024_; 
lean_dec(v___y_4021_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3974_, v___y_3975_, v___y_3983_);
v___y_4023_ = _res.v0;
v___y_4024_ = _res.v1;
}
if (v___y_4024_ == 0)
{
lean_object* v___y_4025_; uint8_t v___y_4026_; uint8_t v_hasIntCast_4027_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v___y_4023_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4025_ = _res.v0;
v___y_4026_ = _res.v1;
}
lean_dec(v___y_4023_);
v_hasIntCast_4027_ = lean_ctor_get_uint8(v___y_4025_, sizeof(void*)*5);
lean_dec(v___y_4025_);
if (v_hasIntCast_4027_ == 0)
{
lean_dec_ref(v_e_3973_);
return l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_3987_, v___y_3974_, v___y_3975_);
}
else
{
lean_object* v___y_4030_; uint8_t v___y_4031_; 
lean_dec_ref(v___f_3987_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4030_ = _res.v0;
v___y_4031_ = _res.v1;
}
if (v___y_4031_ == 0)
{
lean_object* v_toRing_4032_; lean_object* v___y_4033_; uint8_t v___y_4034_; 
v_toRing_4032_ = lean_ctor_get(v___y_4030_, 0);
lean_inc_ref(v_toRing_4032_);
lean_dec(v___y_4030_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4033_ = _res.v0;
v___y_4034_ = _res.v1;
}
if (v___y_4034_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_toRing_4032_, v___y_4033_, v_e_3973_, v___y_3975_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
}
else
{
uint8_t v_tag_4037_; 
lean_dec_ref(v_toRing_4032_);
lean_dec_ref(v_e_3973_);
v_tag_4037_ = 1;
struct lean_results_1 _res = {v___y_4033_, v_tag_4037_};
return _res;
}
}
else
{
uint8_t v_tag_4038_; 
lean_dec_ref(v_e_3973_);
v_tag_4038_ = 1;
struct lean_results_1 _res = {v___y_4030_, v_tag_4038_};
return _res;
}
}
}
else
{
uint8_t v_tag_4039_; 
lean_dec_ref(v___f_3987_);
lean_dec_ref(v_e_3973_);
v_tag_4039_ = 1;
struct lean_results_1 _res = {v___y_4023_, v_tag_4039_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3987_);
lean_dec_ref(v_e_3973_);
struct lean_results_1 _res = {v___y_4021_, v___y_4022_};
return _res;
}
}
}
else
{
uint8_t v_tag_4040_; 
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v_tag_4040_ = 1;
struct lean_results_1 _res = {v___y_4013_, v_tag_4040_};
return _res;
}
}
else
{
lean_object* v___x_4041_; uint8_t v_tag_4042_; 
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v___x_4041_ = lean_box(0);
v_tag_4042_ = 0;
struct lean_results_1 _res = {v___x_4041_, v_tag_4042_};
return _res;
}
}
else
{
uint8_t v_tag_4043_; 
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v_tag_4043_ = 1;
struct lean_results_1 _res = {v___y_4007_, v_tag_4043_};
return _res;
}
}
else
{
lean_object* v___x_4044_; uint8_t v_tag_4045_; 
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v___x_4044_ = lean_box(0);
v_tag_4045_ = 0;
struct lean_results_1 _res = {v___x_4044_, v_tag_4045_};
return _res;
}
}
}
else
{
lean_object* v___x_4046_; lean_object* v___f_4047_; lean_object* v___y_4048_; uint8_t v___y_4049_; 
lean_dec_ref(v___x_4001_);
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v___x_4046_ = lean_box(v___x_4003_);
v___f_4047_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed), 2, 1);
lean_closure_set(v___f_4047_, 0, v___x_4046_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3974_, v___y_3975_, v___y_3983_);
v___y_4048_ = _res.v0;
v___y_4049_ = _res.v1;
}
if (v___y_4049_ == 0)
{
lean_object* v___y_4050_; uint8_t v___y_4051_; uint8_t v_hasIntCast_4052_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v___y_4048_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4050_ = _res.v0;
v___y_4051_ = _res.v1;
}
lean_dec(v___y_4048_);
v_hasIntCast_4052_ = lean_ctor_get_uint8(v___y_4050_, sizeof(void*)*5);
lean_dec(v___y_4050_);
if (v_hasIntCast_4052_ == 0)
{
lean_object* v___x_4053_; 
v___x_4053_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_3999_);
lean_dec_ref(v_arg_3999_);
if (!lean_is_scalar(v___x_4053_))
{
lean_object* v___x_4081_; uint8_t v_tag_4082_; 
lean_dec_ref_known(v___x_4053_, 1);
lean_dec_ref(v___f_4047_);
lean_dec_ref(v_arg_4000_);
v___x_4081_ = lean_box(0);
v_tag_4082_ = 0;
struct lean_results_1 _res = {v___x_4081_, v_tag_4082_};
return _res;
}
else
{
lean_object* v___y_4054_; uint8_t v___y_4055_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4054_ = _res.v0;
v___y_4055_ = _res.v1;
}
if (v___y_4055_ == 0)
{
lean_object* v___x_4056_; size_t v___x_4057_; size_t v___x_4058_; uint8_t v___x_4059_; 
v___x_4056_ = l_Lean_Expr_appArg_x21(v___y_4054_);
lean_dec(v___y_4054_);
v___x_4057_ = lean_ptr_addr(v___x_4056_);
lean_dec_ref(v___x_4056_);
v___x_4058_ = lean_ptr_addr(v_arg_4000_);
lean_dec_ref(v_arg_4000_);
v___x_4059_ = lean_usize_dec_eq(v___x_4057_, v___x_4058_);
if (v___x_4059_ == 0)
{
lean_object* v___x_4060_; uint8_t v_tag_4061_; 
lean_dec_ref(v___f_4047_);
v___x_4060_ = lean_box(0);
v_tag_4061_ = 0;
struct lean_results_1 _res = {v___x_4060_, v_tag_4061_};
return _res;
}
else
{
lean_object* v___y_4062_; uint8_t v___y_4063_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_3974_, v___y_3975_, v___y_3983_);
v___y_4062_ = _res.v0;
v___y_4063_ = _res.v1;
}
if (v___y_4063_ == 0)
{
lean_object* v___y_4064_; uint8_t v___y_4065_; lean_object* v_natCasts_4066_; lean_object* v___y_4067_; uint8_t v___y_4068_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v___y_4062_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4064_ = _res.v0;
v___y_4065_ = _res.v1;
}
lean_dec(v___y_4062_);
v_natCasts_4066_ = lean_ctor_get(v___y_4064_, 4);
lean_inc_ref(v_natCasts_4066_);
lean_dec(v___y_4064_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4047_, v___y_3974_, v___y_3975_);
v___y_4067_ = _res.v0;
v___y_4068_ = _res.v1;
}
if (v___y_4068_ == 0)
{
lean_object* v___y_4069_; uint8_t v___y_4070_; 
lean_dec(v___y_4067_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4069_ = _res.v0;
v___y_4070_ = _res.v1;
}
if (v___y_4070_ == 0)
{
lean_object* v_toRing_4071_; lean_object* v___y_4072_; uint8_t v___y_4073_; 
v_toRing_4071_ = lean_ctor_get(v___y_4069_, 0);
lean_inc_ref(v_toRing_4071_);
lean_dec(v___y_4069_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4072_ = _res.v0;
v___y_4073_ = _res.v1;
}
if (v___y_4073_ == 0)
{
lean_object* v___x_4074_; lean_object* v___y_4075_; uint8_t v___y_4076_; 
v___x_4074_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(v_toRing_4071_, v___y_4072_, v_natCasts_4066_, v___x_4074_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v___y_4075_ = _res.v0;
v___y_4076_ = _res.v1;
}
lean_dec_ref(v_natCasts_4066_);
struct lean_results_1 _res = {v___y_4075_, v___y_4076_};
return _res;
}
else
{
uint8_t v_tag_4077_; 
lean_dec_ref(v_toRing_4071_);
lean_dec_ref(v_natCasts_4066_);
v_tag_4077_ = 1;
struct lean_results_1 _res = {v___y_4072_, v_tag_4077_};
return _res;
}
}
else
{
uint8_t v_tag_4078_; 
lean_dec_ref(v_natCasts_4066_);
v_tag_4078_ = 1;
struct lean_results_1 _res = {v___y_4069_, v_tag_4078_};
return _res;
}
}
else
{
lean_dec_ref(v_natCasts_4066_);
struct lean_results_1 _res = {v___y_4067_, v___y_4068_};
return _res;
}
}
else
{
uint8_t v_tag_4079_; 
lean_dec_ref(v___f_4047_);
v_tag_4079_ = 1;
struct lean_results_1 _res = {v___y_4062_, v_tag_4079_};
return _res;
}
}
}
else
{
uint8_t v_tag_4080_; 
lean_dec_ref(v___f_4047_);
lean_dec_ref(v_arg_4000_);
v_tag_4080_ = 1;
struct lean_results_1 _res = {v___y_4054_, v_tag_4080_};
return _res;
}
}
}
else
{
lean_object* v___x_4083_; uint8_t v_tag_4084_; 
lean_dec_ref(v___f_4047_);
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v_arg_3999_);
v___x_4083_ = lean_box(0);
v_tag_4084_ = 0;
struct lean_results_1 _res = {v___x_4083_, v_tag_4084_};
return _res;
}
}
else
{
uint8_t v_tag_4085_; 
lean_dec_ref(v___f_4047_);
lean_dec_ref(v_arg_4000_);
lean_dec_ref(v_arg_3999_);
v_tag_4085_ = 1;
struct lean_results_1 _res = {v___y_4048_, v_tag_4085_};
return _res;
}
}
}
}
}
v___jp_3990_:
{
lean_object* v___x_3991_; uint8_t v_tag_3992_; 
v___x_3991_ = lean_box(0);
v_tag_3992_ = 0;
struct lean_results_1 _res = {v___x_3991_, v_tag_3992_};
return _res;
}
}
else
{
uint8_t v_tag_4086_; 
lean_dec_ref(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v_e_3973_);
v_tag_4086_ = 1;
struct lean_results_1 _res = {v___y_3988_, v_tag_4086_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___boxed(lean_object* v_e_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_){
_start:
{
lean_object* v_res_4100_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(v_e_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_);
v_res_4100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4100_, 0, _res.v0);
}
lean_dec(v___y_4098_);
lean_dec_ref(v___y_4097_);
lean_dec(v___y_4096_);
lean_dec_ref(v___y_4095_);
lean_dec(v___y_4094_);
lean_dec_ref(v___y_4093_);
lean_dec(v___y_4092_);
lean_dec_ref(v___y_4091_);
lean_dec(v___y_4090_);
lean_dec(v___y_4089_);
lean_dec_ref(v___y_4088_);
return v_res_4100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(lean_object* v_e_4101_, lean_object* v_a_4102_, lean_object* v_a_4103_, lean_object* v_a_4104_, lean_object* v_a_4105_, lean_object* v_a_4106_, lean_object* v_a_4107_, lean_object* v_a_4108_, lean_object* v_a_4109_, lean_object* v_a_4110_, lean_object* v_a_4111_){
_start:
{
lean_object* v_00_u03b1_4117_; lean_object* v___y_4118_; lean_object* v___y_4119_; lean_object* v___y_4120_; lean_object* v___y_4121_; lean_object* v___y_4122_; lean_object* v___y_4123_; lean_object* v___y_4124_; lean_object* v___y_4125_; lean_object* v___y_4126_; lean_object* v___y_4127_; lean_object* v___y_4147_; uint8_t v___y_4148_; 
lean_inc_ref(v_e_4101_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4101_, v_a_4109_);
v___y_4147_ = _res.v0;
v___y_4148_ = _res.v1;
}
if (v___y_4148_ == 0)
{
lean_object* v___x_4149_; uint8_t v___x_4150_; 
v___x_4149_ = l_Lean_Expr_cleanupAnnotations(v___y_4147_);
lean_dec(v___y_4147_);
v___x_4150_ = l_Lean_Expr_isApp(v___x_4149_);
if (v___x_4150_ == 0)
{
lean_dec_ref(v___x_4149_);
lean_dec_ref(v_e_4101_);
goto v___jp_4113_;
}
else
{
lean_object* v___x_4151_; uint8_t v___x_4152_; 
v___x_4151_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4149_);
lean_dec_ref(v___x_4149_);
v___x_4152_ = l_Lean_Expr_isApp(v___x_4151_);
if (v___x_4152_ == 0)
{
lean_dec_ref(v___x_4151_);
lean_dec_ref(v_e_4101_);
goto v___jp_4113_;
}
else
{
lean_object* v___x_4153_; uint8_t v___x_4154_; 
v___x_4153_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4151_);
lean_dec_ref(v___x_4151_);
v___x_4154_ = l_Lean_Expr_isApp(v___x_4153_);
if (v___x_4154_ == 0)
{
lean_dec_ref(v___x_4153_);
lean_dec_ref(v_e_4101_);
goto v___jp_4113_;
}
else
{
lean_object* v_arg_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; uint8_t v___x_4158_; 
v_arg_4155_ = lean_ctor_get(v___x_4153_, 1);
lean_inc_ref(v_arg_4155_);
v___x_4156_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4153_);
lean_dec_ref(v___x_4153_);
v___x_4157_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_4158_ = l_Lean_Expr_isConstOf(v___x_4156_, v___x_4157_);
if (v___x_4158_ == 0)
{
lean_object* v___x_4159_; uint8_t v___x_4160_; 
v___x_4159_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4160_ = l_Lean_Expr_isConstOf(v___x_4156_, v___x_4159_);
lean_dec_ref(v___x_4156_);
if (v___x_4160_ == 0)
{
lean_dec_ref(v_arg_4155_);
lean_dec_ref(v_e_4101_);
goto v___jp_4113_;
}
else
{
v_00_u03b1_4117_ = v_arg_4155_;
v___y_4118_ = v_a_4102_;
v___y_4119_ = v_a_4103_;
v___y_4120_ = v_a_4104_;
v___y_4121_ = v_a_4105_;
v___y_4122_ = v_a_4106_;
v___y_4123_ = v_a_4107_;
v___y_4124_ = v_a_4108_;
v___y_4125_ = v_a_4109_;
v___y_4126_ = v_a_4110_;
v___y_4127_ = v_a_4111_;
goto v___jp_4116_;
}
}
else
{
lean_dec_ref(v___x_4156_);
v_00_u03b1_4117_ = v_arg_4155_;
v___y_4118_ = v_a_4102_;
v___y_4119_ = v_a_4103_;
v___y_4120_ = v_a_4104_;
v___y_4121_ = v_a_4105_;
v___y_4122_ = v_a_4106_;
v___y_4123_ = v_a_4107_;
v___y_4124_ = v_a_4108_;
v___y_4125_ = v_a_4109_;
v___y_4126_ = v_a_4110_;
v___y_4127_ = v_a_4111_;
goto v___jp_4116_;
}
}
}
}
}
else
{
uint8_t v_tag_4161_; 
lean_dec_ref(v_e_4101_);
v_tag_4161_ = 1;
struct lean_results_1 _res = {v___y_4147_, v_tag_4161_};
return _res;
}
v___jp_4113_:
{
lean_object* v___x_4114_; uint8_t v_tag_4115_; 
v___x_4114_ = lean_box(0);
v_tag_4115_ = 0;
struct lean_results_1 _res = {v___x_4114_, v_tag_4115_};
return _res;
}
v___jp_4116_:
{
lean_object* v___x_4128_; uint8_t v___x_4129_; 
v___x_4128_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28));
v___x_4129_ = l_Lean_Expr_isConstOf(v_00_u03b1_4117_, v___x_4128_);
if (v___x_4129_ == 0)
{
lean_object* v___y_4130_; uint8_t v___y_4131_; 
lean_inc_ref(v_00_u03b1_4117_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_00_u03b1_4117_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
v___y_4130_ = _res.v0;
v___y_4131_ = _res.v1;
}
if (v___y_4131_ == 0)
{
if (lean_obj_tag(v___y_4130_) == 1)
{
lean_object* v_val_4132_; lean_object* v___x_4133_; lean_object* v___y_4134_; uint8_t v___y_4135_; 
lean_dec_ref(v_00_u03b1_4117_);
v_val_4132_ = lean_ctor_get(v___y_4130_, 0);
lean_inc(v_val_4132_);
lean_dec_ref_known(v___y_4130_, 1);
v___x_4133_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4133_, 0, v_val_4132_);
lean_ctor_set_uint8(v___x_4133_, sizeof(void*)*1, v___x_4129_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(v_e_4101_, v___x_4133_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
v___y_4134_ = _res.v0;
v___y_4135_ = _res.v1;
}
lean_dec_ref_known(v___x_4133_, 1);
struct lean_results_1 _res = {v___y_4134_, v___y_4135_};
return _res;
}
else
{
lean_object* v___y_4136_; uint8_t v___y_4137_; 
lean_dec(v___y_4130_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(v_00_u03b1_4117_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
v___y_4136_ = _res.v0;
v___y_4137_ = _res.v1;
}
if (v___y_4137_ == 0)
{
if (lean_obj_tag(v___y_4136_) == 1)
{
lean_object* v_val_4138_; lean_object* v___y_4139_; uint8_t v___y_4140_; 
v_val_4138_ = lean_ctor_get(v___y_4136_, 0);
lean_inc(v_val_4138_);
lean_dec_ref_known(v___y_4136_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(v_e_4101_, v_val_4138_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
v___y_4139_ = _res.v0;
v___y_4140_ = _res.v1;
}
lean_dec(v_val_4138_);
struct lean_results_1 _res = {v___y_4139_, v___y_4140_};
return _res;
}
else
{
lean_object* v___x_4141_; uint8_t v_tag_4142_; 
lean_dec(v___y_4136_);
lean_dec_ref(v_e_4101_);
v___x_4141_ = lean_box(0);
v_tag_4142_ = 0;
struct lean_results_1 _res = {v___x_4141_, v_tag_4142_};
return _res;
}
}
else
{
uint8_t v_tag_4143_; 
lean_dec_ref(v_e_4101_);
v_tag_4143_ = 1;
struct lean_results_1 _res = {v___y_4136_, v_tag_4143_};
return _res;
}
}
}
else
{
uint8_t v_tag_4144_; 
lean_dec_ref(v_00_u03b1_4117_);
lean_dec_ref(v_e_4101_);
v_tag_4144_ = 1;
struct lean_results_1 _res = {v___y_4130_, v_tag_4144_};
return _res;
}
}
else
{
lean_object* v___x_4145_; uint8_t v_tag_4146_; 
lean_dec_ref(v_00_u03b1_4117_);
lean_dec_ref(v_e_4101_);
v___x_4145_ = lean_box(0);
v_tag_4146_ = 0;
struct lean_results_1 _res = {v___x_4145_, v_tag_4146_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast___boxed(lean_object* v_e_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_, lean_object* v_a_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_){
_start:
{
lean_object* v_res_4174_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(v_e_4162_, v_a_4163_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_, v_a_4168_, v_a_4169_, v_a_4170_, v_a_4171_, v_a_4172_);
v_res_4174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4174_, 0, _res.v0);
}
lean_dec(v_a_4172_);
lean_dec_ref(v_a_4171_);
lean_dec(v_a_4170_);
lean_dec_ref(v_a_4169_);
lean_dec(v_a_4168_);
lean_dec_ref(v_a_4167_);
lean_dec(v_a_4166_);
lean_dec_ref(v_a_4165_);
lean_dec(v_a_4164_);
lean_dec(v_a_4163_);
return v_res_4174_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(lean_object* v_00_u03b2_4175_, lean_object* v_x_4176_, lean_object* v_x_4177_){
_start:
{
uint8_t v___x_4178_; 
v___x_4178_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_x_4176_, v_x_4177_);
return v___x_4178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4179_, lean_object* v_x_4180_, lean_object* v_x_4181_){
_start:
{
uint8_t v_res_4182_; lean_object* v_r_4183_; 
v_res_4182_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(v_00_u03b2_4179_, v_x_4180_, v_x_4181_);
lean_dec_ref(v_x_4181_);
lean_dec_ref(v_x_4180_);
v_r_4183_ = lean_box(v_res_4182_);
return v_r_4183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(lean_object* v_u_4184_, lean_object* v_type_4185_, lean_object* v_semiringInst_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_4184_, v_type_4185_, v_semiringInst_4186_, v___y_4192_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_, v___y_4197_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___boxed(lean_object* v_u_4201_, lean_object* v_type_4202_, lean_object* v_semiringInst_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_){
_start:
{
lean_object* v_res_4216_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(v_u_4201_, v_type_4202_, v_semiringInst_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_);
v_res_4216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4216_, 0, _res.v0);
}
lean_dec(v___y_4214_);
lean_dec_ref(v___y_4213_);
lean_dec(v___y_4212_);
lean_dec_ref(v___y_4211_);
lean_dec(v___y_4210_);
lean_dec_ref(v___y_4209_);
lean_dec(v___y_4208_);
lean_dec_ref(v___y_4207_);
lean_dec(v___y_4206_);
lean_dec(v___y_4205_);
lean_dec_ref(v___y_4204_);
return v_res_4216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2(lean_object* v_00_u03b2_4217_, lean_object* v_x_4218_, lean_object* v_x_4219_, lean_object* v_x_4220_){
_start:
{
lean_object* v___x_4221_; 
v___x_4221_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_x_4218_, v_x_4219_, v_x_4220_);
return v___x_4221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(lean_object* v_u_4222_, lean_object* v_type_4223_, lean_object* v_semiringInst_4224_, lean_object* v___y_4225_, lean_object* v___y_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_4222_, v_type_4223_, v_semiringInst_4224_, v___y_4230_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_, v___y_4235_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___boxed(lean_object* v_u_4239_, lean_object* v_type_4240_, lean_object* v_semiringInst_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_){
_start:
{
lean_object* v_res_4254_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(v_u_4239_, v_type_4240_, v_semiringInst_4241_, v___y_4242_, v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
v_res_4254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4254_, 0, _res.v0);
}
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
lean_dec(v___y_4248_);
lean_dec_ref(v___y_4247_);
lean_dec(v___y_4246_);
lean_dec_ref(v___y_4245_);
lean_dec(v___y_4244_);
lean_dec(v___y_4243_);
lean_dec(v___y_4242_);
return v_res_4254_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_4255_, lean_object* v_x_4256_, size_t v_x_4257_, lean_object* v_x_4258_){
_start:
{
uint8_t v___x_4259_; 
v___x_4259_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_4256_, v_x_4257_, v_x_4258_);
return v___x_4259_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_4260_, lean_object* v_x_4261_, lean_object* v_x_4262_, lean_object* v_x_4263_){
_start:
{
size_t v_x_114637__boxed_4264_; uint8_t v_res_4265_; lean_object* v_r_4266_; 
v_x_114637__boxed_4264_ = lean_unbox_usize(v_x_4262_);
lean_dec(v_x_4262_);
v_res_4265_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(v_00_u03b2_4260_, v_x_4261_, v_x_114637__boxed_4264_, v_x_4263_);
lean_dec_ref(v_x_4263_);
lean_dec_ref(v_x_4261_);
v_r_4266_ = lean_box(v_res_4265_);
return v_r_4266_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_4267_, lean_object* v_x_4268_, size_t v_x_4269_, size_t v_x_4270_, lean_object* v_x_4271_, lean_object* v_x_4272_){
_start:
{
lean_object* v___x_4273_; 
v___x_4273_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_4268_, v_x_4269_, v_x_4270_, v_x_4271_, v_x_4272_);
return v___x_4273_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_4274_, lean_object* v_x_4275_, lean_object* v_x_4276_, lean_object* v_x_4277_, lean_object* v_x_4278_, lean_object* v_x_4279_){
_start:
{
size_t v_x_114648__boxed_4280_; size_t v_x_114649__boxed_4281_; lean_object* v_res_4282_; 
v_x_114648__boxed_4280_ = lean_unbox_usize(v_x_4276_);
lean_dec(v_x_4276_);
v_x_114649__boxed_4281_ = lean_unbox_usize(v_x_4277_);
lean_dec(v_x_4277_);
v_res_4282_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(v_00_u03b2_4274_, v_x_4275_, v_x_114648__boxed_4280_, v_x_114649__boxed_4281_, v_x_4278_, v_x_4279_);
return v_res_4282_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(lean_object* v___x_4283_, lean_object* v_a_4284_, lean_object* v_as_4285_, size_t v_i_4286_, size_t v_stop_4287_, lean_object* v_b_4288_, lean_object* v___y_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4283_, v_a_4284_, v_as_4285_, v_i_4286_, v_stop_4287_, v_b_4288_, v___y_4290_, v___y_4294_, v___y_4295_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___boxed(lean_object** _args){
lean_object* v___x_4303_ = _args[0];
lean_object* v_a_4304_ = _args[1];
lean_object* v_as_4305_ = _args[2];
lean_object* v_i_4306_ = _args[3];
lean_object* v_stop_4307_ = _args[4];
lean_object* v_b_4308_ = _args[5];
lean_object* v___y_4309_ = _args[6];
lean_object* v___y_4310_ = _args[7];
lean_object* v___y_4311_ = _args[8];
lean_object* v___y_4312_ = _args[9];
lean_object* v___y_4313_ = _args[10];
lean_object* v___y_4314_ = _args[11];
lean_object* v___y_4315_ = _args[12];
lean_object* v___y_4316_ = _args[13];
lean_object* v___y_4317_ = _args[14];
lean_object* v___y_4318_ = _args[15];
lean_object* v___y_4319_ = _args[16];
lean_object* v___y_4320_ = _args[17];
_start:
{
size_t v_i_boxed_4321_; size_t v_stop_boxed_4322_; lean_object* v_res_4323_; 
v_i_boxed_4321_ = lean_unbox_usize(v_i_4306_);
lean_dec(v_i_4306_);
v_stop_boxed_4322_ = lean_unbox_usize(v_stop_4307_);
lean_dec(v_stop_4307_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(v___x_4303_, v_a_4304_, v_as_4305_, v_i_boxed_4321_, v_stop_boxed_4322_, v_b_4308_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_);
v_res_4323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4323_, 0, _res.v0);
}
lean_dec(v___y_4319_);
lean_dec_ref(v___y_4318_);
lean_dec(v___y_4317_);
lean_dec_ref(v___y_4316_);
lean_dec(v___y_4315_);
lean_dec_ref(v___y_4314_);
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
lean_dec(v___y_4311_);
lean_dec(v___y_4310_);
lean_dec_ref(v___y_4309_);
lean_dec_ref(v_as_4305_);
return v_res_4323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(lean_object* v_a_4324_, lean_object* v_a_4325_, lean_object* v_as_4326_, size_t v_i_4327_, size_t v_stop_4328_, lean_object* v_b_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_4324_, v_a_4325_, v_as_4326_, v_i_4327_, v_stop_4328_, v_b_4329_, v___y_4331_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___boxed(lean_object** _args){
lean_object* v_a_4344_ = _args[0];
lean_object* v_a_4345_ = _args[1];
lean_object* v_as_4346_ = _args[2];
lean_object* v_i_4347_ = _args[3];
lean_object* v_stop_4348_ = _args[4];
lean_object* v_b_4349_ = _args[5];
lean_object* v___y_4350_ = _args[6];
lean_object* v___y_4351_ = _args[7];
lean_object* v___y_4352_ = _args[8];
lean_object* v___y_4353_ = _args[9];
lean_object* v___y_4354_ = _args[10];
lean_object* v___y_4355_ = _args[11];
lean_object* v___y_4356_ = _args[12];
lean_object* v___y_4357_ = _args[13];
lean_object* v___y_4358_ = _args[14];
lean_object* v___y_4359_ = _args[15];
lean_object* v___y_4360_ = _args[16];
lean_object* v___y_4361_ = _args[17];
_start:
{
size_t v_i_boxed_4362_; size_t v_stop_boxed_4363_; lean_object* v_res_4364_; 
v_i_boxed_4362_ = lean_unbox_usize(v_i_4347_);
lean_dec(v_i_4347_);
v_stop_boxed_4363_ = lean_unbox_usize(v_stop_4348_);
lean_dec(v_stop_4348_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(v_a_4344_, v_a_4345_, v_as_4346_, v_i_boxed_4362_, v_stop_boxed_4363_, v_b_4349_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_, v___y_4359_, v___y_4360_);
v_res_4364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4364_, 0, _res.v0);
}
lean_dec(v___y_4360_);
lean_dec_ref(v___y_4359_);
lean_dec(v___y_4358_);
lean_dec_ref(v___y_4357_);
lean_dec(v___y_4356_);
lean_dec_ref(v___y_4355_);
lean_dec(v___y_4354_);
lean_dec_ref(v___y_4353_);
lean_dec(v___y_4352_);
lean_dec(v___y_4351_);
lean_dec(v___y_4350_);
lean_dec_ref(v_as_4346_);
return v_res_4364_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_4365_, lean_object* v_keys_4366_, lean_object* v_vals_4367_, lean_object* v_heq_4368_, lean_object* v_k_4369_, uint8_t v_miss_4370_, size_t v_i_4371_){
_start:
{
uint8_t v___x_4372_; 
v___x_4372_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_keys_4366_, v_k_4369_, v_miss_4370_, v_i_4371_);
return v___x_4372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b2_4373_, lean_object* v_keys_4374_, lean_object* v_vals_4375_, lean_object* v_heq_4376_, lean_object* v_k_4377_, lean_object* v_miss_4378_, lean_object* v_i_4379_){
_start:
{
uint8_t v_miss_boxed_4380_; size_t v_i_boxed_4381_; uint8_t v_res_4382_; lean_object* v_r_4383_; 
v_miss_boxed_4380_ = lean_unbox(v_miss_4378_);
v_i_boxed_4381_ = lean_unbox_usize(v_i_4379_);
lean_dec(v_i_4379_);
v_res_4382_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(v_00_u03b2_4373_, v_keys_4374_, v_vals_4375_, v_heq_4376_, v_k_4377_, v_miss_boxed_4380_, v_i_boxed_4381_);
lean_dec_ref(v_k_4377_);
lean_dec_ref(v_vals_4375_);
lean_dec_ref(v_keys_4374_);
v_r_4383_ = lean_box(v_res_4382_);
return v_r_4383_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10(lean_object* v_00_u03b2_4384_, lean_object* v_n_4385_, lean_object* v_k_4386_, lean_object* v_v_4387_){
_start:
{
lean_object* v___x_4388_; 
v___x_4388_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(v_n_4385_, v_k_4386_, v_v_4387_);
return v___x_4388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(lean_object* v_00_u03b2_4389_, size_t v_depth_4390_, lean_object* v_keys_4391_, lean_object* v_vals_4392_, lean_object* v_heq_4393_, lean_object* v_i_4394_, lean_object* v_entries_4395_){
_start:
{
lean_object* v___x_4396_; 
v___x_4396_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_depth_4390_, v_keys_4391_, v_vals_4392_, v_i_4394_, v_entries_4395_);
return v___x_4396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___boxed(lean_object* v_00_u03b2_4397_, lean_object* v_depth_4398_, lean_object* v_keys_4399_, lean_object* v_vals_4400_, lean_object* v_heq_4401_, lean_object* v_i_4402_, lean_object* v_entries_4403_){
_start:
{
size_t v_depth_boxed_4404_; lean_object* v_res_4405_; 
v_depth_boxed_4404_ = lean_unbox_usize(v_depth_4398_);
lean_dec(v_depth_4398_);
v_res_4405_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(v_00_u03b2_4397_, v_depth_boxed_4404_, v_keys_4399_, v_vals_4400_, v_heq_4401_, v_i_4402_, v_entries_4403_);
lean_dec_ref(v_vals_4400_);
lean_dec_ref(v_keys_4399_);
return v_res_4405_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15(lean_object* v_00_u03b2_4406_, lean_object* v_x_4407_, lean_object* v_x_4408_, lean_object* v_x_4409_, lean_object* v_x_4410_){
_start:
{
lean_object* v___x_4411_; 
v___x_4411_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(v_x_4407_, v_x_4408_, v_x_4409_, v_x_4410_);
return v___x_4411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(lean_object* v_e_4412_, lean_object* v_a_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_, lean_object* v_a_4417_, lean_object* v_a_4418_, lean_object* v_a_4419_, lean_object* v_a_4420_, lean_object* v_a_4421_, lean_object* v_a_4422_){
_start:
{
lean_object* v___y_4428_; uint8_t v___y_4429_; 
lean_inc_ref(v_e_4412_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4412_, v_a_4420_);
v___y_4428_ = _res.v0;
v___y_4429_ = _res.v1;
}
if (v___y_4429_ == 0)
{
lean_object* v___x_4430_; uint8_t v___x_4431_; 
v___x_4430_ = l_Lean_Expr_cleanupAnnotations(v___y_4428_);
lean_dec(v___y_4428_);
v___x_4431_ = l_Lean_Expr_isApp(v___x_4430_);
if (v___x_4431_ == 0)
{
lean_dec_ref(v___x_4430_);
lean_dec_ref(v_e_4412_);
goto v___jp_4424_;
}
else
{
lean_object* v___x_4432_; uint8_t v___x_4433_; 
v___x_4432_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4430_);
v___x_4433_ = l_Lean_Expr_isApp(v___x_4432_);
if (v___x_4433_ == 0)
{
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4430_);
lean_dec_ref(v_e_4412_);
goto v___jp_4424_;
}
else
{
lean_object* v___x_4434_; uint8_t v___x_4435_; 
v___x_4434_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4432_);
v___x_4435_ = l_Lean_Expr_isApp(v___x_4434_);
if (v___x_4435_ == 0)
{
lean_dec_ref(v___x_4434_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4430_);
lean_dec_ref(v_e_4412_);
goto v___jp_4424_;
}
else
{
lean_object* v___x_4436_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
v___x_4436_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4434_);
v___x_4437_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6));
v___x_4438_ = l_Lean_Expr_isConstOf(v___x_4436_, v___x_4437_);
lean_dec_ref(v___x_4436_);
if (v___x_4438_ == 0)
{
lean_dec_ref(v___x_4434_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4430_);
lean_dec_ref(v_e_4412_);
goto v___jp_4424_;
}
else
{
lean_object* v_arg_4439_; lean_object* v_arg_4440_; lean_object* v_arg_4441_; lean_object* v___y_4442_; uint8_t v___y_4443_; 
v_arg_4439_ = lean_ctor_get(v___x_4430_, 1);
lean_inc_ref(v_arg_4439_);
lean_dec_ref(v___x_4430_);
v_arg_4440_ = lean_ctor_get(v___x_4432_, 1);
lean_inc_ref(v_arg_4440_);
lean_dec_ref(v___x_4432_);
v_arg_4441_ = lean_ctor_get(v___x_4434_, 1);
lean_inc_ref(v_arg_4441_);
lean_dec_ref(v___x_4434_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_arg_4441_, v_a_4417_, v_a_4418_, v_a_4419_, v_a_4420_, v_a_4421_, v_a_4422_);
v___y_4442_ = _res.v0;
v___y_4443_ = _res.v1;
}
if (v___y_4443_ == 0)
{
if (lean_obj_tag(v___y_4442_) == 1)
{
lean_object* v_val_4444_; uint8_t v___x_4445_; lean_object* v___x_4446_; lean_object* v___y_4447_; uint8_t v___y_4448_; 
v_val_4444_ = lean_ctor_get(v___y_4442_, 0);
lean_inc(v_val_4444_);
lean_dec_ref_known(v___y_4442_, 1);
v___x_4445_ = 0;
v___x_4446_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4446_, 0, v_val_4444_);
lean_ctor_set_uint8(v___x_4446_, sizeof(void*)*1, v___x_4445_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(v_e_4412_, v_arg_4440_, v_arg_4439_, v___x_4446_, v_a_4413_, v_a_4414_, v_a_4415_, v_a_4416_, v_a_4417_, v_a_4418_, v_a_4419_, v_a_4420_, v_a_4421_, v_a_4422_);
v___y_4447_ = _res.v0;
v___y_4448_ = _res.v1;
}
lean_dec_ref_known(v___x_4446_, 1);
lean_dec_ref(v_arg_4440_);
if (v___y_4448_ == 0)
{
uint8_t v_tag_4449_; lean_object* v___x_4450_; 
lean_dec(v___y_4447_);
v_tag_4449_ = 0;
v___x_4450_ = lean_box(v___x_4438_);
struct lean_results_1 _res = {v___x_4450_, v_tag_4449_};
return _res;
}
else
{
uint8_t v_tag_4451_; 
v_tag_4451_ = 1;
struct lean_results_1 _res = {v___y_4447_, v_tag_4451_};
return _res;
}
}
else
{
uint8_t v_tag_4452_; lean_object* v___x_4453_; 
lean_dec(v___y_4442_);
lean_dec_ref(v_arg_4440_);
lean_dec_ref(v_arg_4439_);
lean_dec_ref(v_e_4412_);
v_tag_4452_ = 0;
v___x_4453_ = lean_box(v___x_4438_);
struct lean_results_1 _res = {v___x_4453_, v_tag_4452_};
return _res;
}
}
else
{
uint8_t v_tag_4454_; 
lean_dec_ref(v_arg_4440_);
lean_dec_ref(v_arg_4439_);
lean_dec_ref(v_e_4412_);
v_tag_4454_ = 1;
struct lean_results_1 _res = {v___y_4442_, v_tag_4454_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_4455_; 
lean_dec_ref(v_e_4412_);
v_tag_4455_ = 1;
struct lean_results_1 _res = {v___y_4428_, v_tag_4455_};
return _res;
}
v___jp_4424_:
{
uint8_t v___x_4425_; uint8_t v_tag_4426_; lean_object* v___x_4427_; 
v___x_4425_ = 0;
v_tag_4426_ = 0;
v___x_4427_ = lean_box(v___x_4425_);
struct lean_results_1 _res = {v___x_4427_, v_tag_4426_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv___boxed(lean_object* v_e_4456_, lean_object* v_a_4457_, lean_object* v_a_4458_, lean_object* v_a_4459_, lean_object* v_a_4460_, lean_object* v_a_4461_, lean_object* v_a_4462_, lean_object* v_a_4463_, lean_object* v_a_4464_, lean_object* v_a_4465_, lean_object* v_a_4466_, lean_object* v_a_4467_){
_start:
{
lean_object* v_res_4468_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(v_e_4456_, v_a_4457_, v_a_4458_, v_a_4459_, v_a_4460_, v_a_4461_, v_a_4462_, v_a_4463_, v_a_4464_, v_a_4465_, v_a_4466_);
v_res_4468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4468_, 0, _res.v0);
}
lean_dec(v_a_4466_);
lean_dec_ref(v_a_4465_);
lean_dec(v_a_4464_);
lean_dec_ref(v_a_4463_);
lean_dec(v_a_4462_);
lean_dec_ref(v_a_4461_);
lean_dec(v_a_4460_);
lean_dec_ref(v_a_4459_);
lean_dec(v_a_4458_);
lean_dec(v_a_4457_);
return v_res_4468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0(lean_object* v_e_4469_, lean_object* v_val_4470_, lean_object* v_s_4471_){
_start:
{
lean_object* v_toRingState_4472_; lean_object* v_denoteEntries_4473_; lean_object* v_nextId_4474_; lean_object* v_steps_4475_; lean_object* v_queue_4476_; lean_object* v_basis_4477_; lean_object* v_diseqs_4478_; uint8_t v_recheck_4479_; lean_object* v_invSet_4480_; lean_object* v_powIdentityVarCount_4481_; lean_object* v_numEq0_x3f_4482_; uint8_t v_numEq0Updated_4483_; lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4506_; 
v_toRingState_4472_ = lean_ctor_get(v_s_4471_, 0);
v_denoteEntries_4473_ = lean_ctor_get(v_s_4471_, 1);
v_nextId_4474_ = lean_ctor_get(v_s_4471_, 2);
v_steps_4475_ = lean_ctor_get(v_s_4471_, 3);
v_queue_4476_ = lean_ctor_get(v_s_4471_, 4);
v_basis_4477_ = lean_ctor_get(v_s_4471_, 5);
v_diseqs_4478_ = lean_ctor_get(v_s_4471_, 6);
v_recheck_4479_ = lean_ctor_get_uint8(v_s_4471_, sizeof(void*)*10);
v_invSet_4480_ = lean_ctor_get(v_s_4471_, 7);
v_powIdentityVarCount_4481_ = lean_ctor_get(v_s_4471_, 8);
v_numEq0_x3f_4482_ = lean_ctor_get(v_s_4471_, 9);
v_numEq0Updated_4483_ = lean_ctor_get_uint8(v_s_4471_, sizeof(void*)*10 + 1);
v_isSharedCheck_4506_ = !lean_is_exclusive(v_s_4471_);
if (v_isSharedCheck_4506_ == 0)
{
v___x_4485_ = v_s_4471_;
v_isShared_4486_ = v_isSharedCheck_4506_;
goto v_resetjp_4484_;
}
else
{
lean_inc(v_numEq0_x3f_4482_);
lean_inc(v_powIdentityVarCount_4481_);
lean_inc(v_invSet_4480_);
lean_inc(v_diseqs_4478_);
lean_inc(v_basis_4477_);
lean_inc(v_queue_4476_);
lean_inc(v_steps_4475_);
lean_inc(v_nextId_4474_);
lean_inc(v_denoteEntries_4473_);
lean_inc(v_toRingState_4472_);
lean_dec(v_s_4471_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4506_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v_vars_4487_; lean_object* v_varMap_4488_; lean_object* v_denote_4489_; lean_object* v_natCastSet_4490_; lean_object* v_natCasts_4491_; uint8_t v_hasIntCast_4492_; lean_object* v___x_4494_; uint8_t v_isShared_4495_; uint8_t v_isSharedCheck_4505_; 
v_vars_4487_ = lean_ctor_get(v_toRingState_4472_, 0);
v_varMap_4488_ = lean_ctor_get(v_toRingState_4472_, 1);
v_denote_4489_ = lean_ctor_get(v_toRingState_4472_, 2);
v_natCastSet_4490_ = lean_ctor_get(v_toRingState_4472_, 3);
v_natCasts_4491_ = lean_ctor_get(v_toRingState_4472_, 4);
v_hasIntCast_4492_ = lean_ctor_get_uint8(v_toRingState_4472_, sizeof(void*)*5);
v_isSharedCheck_4505_ = !lean_is_exclusive(v_toRingState_4472_);
if (v_isSharedCheck_4505_ == 0)
{
v___x_4494_ = v_toRingState_4472_;
v_isShared_4495_ = v_isSharedCheck_4505_;
goto v_resetjp_4493_;
}
else
{
lean_inc(v_natCasts_4491_);
lean_inc(v_natCastSet_4490_);
lean_inc(v_denote_4489_);
lean_inc(v_varMap_4488_);
lean_inc(v_vars_4487_);
lean_dec(v_toRingState_4472_);
v___x_4494_ = lean_box(0);
v_isShared_4495_ = v_isSharedCheck_4505_;
goto v_resetjp_4493_;
}
v_resetjp_4493_:
{
lean_object* v___x_4496_; lean_object* v___x_4498_; 
lean_inc_ref(v_val_4470_);
lean_inc_ref(v_e_4469_);
v___x_4496_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_4489_, v_e_4469_, v_val_4470_);
if (v_isShared_4495_ == 0)
{
lean_ctor_set(v___x_4494_, 2, v___x_4496_);
v___x_4498_ = v___x_4494_;
goto v_reusejp_4497_;
}
else
{
lean_object* v_reuseFailAlloc_4504_; 
v_reuseFailAlloc_4504_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4504_, 0, v_vars_4487_);
lean_ctor_set(v_reuseFailAlloc_4504_, 1, v_varMap_4488_);
lean_ctor_set(v_reuseFailAlloc_4504_, 2, v___x_4496_);
lean_ctor_set(v_reuseFailAlloc_4504_, 3, v_natCastSet_4490_);
lean_ctor_set(v_reuseFailAlloc_4504_, 4, v_natCasts_4491_);
lean_ctor_set_uint8(v_reuseFailAlloc_4504_, sizeof(void*)*5, v_hasIntCast_4492_);
v___x_4498_ = v_reuseFailAlloc_4504_;
goto v_reusejp_4497_;
}
v_reusejp_4497_:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4502_; 
v___x_4499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4499_, 0, v_e_4469_);
lean_ctor_set(v___x_4499_, 1, v_val_4470_);
v___x_4500_ = l_Lean_PersistentArray_push___redArg(v_denoteEntries_4473_, v___x_4499_);
if (v_isShared_4486_ == 0)
{
lean_ctor_set(v___x_4485_, 1, v___x_4500_);
lean_ctor_set(v___x_4485_, 0, v___x_4498_);
v___x_4502_ = v___x_4485_;
goto v_reusejp_4501_;
}
else
{
lean_object* v_reuseFailAlloc_4503_; 
v_reuseFailAlloc_4503_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4503_, 0, v___x_4498_);
lean_ctor_set(v_reuseFailAlloc_4503_, 1, v___x_4500_);
lean_ctor_set(v_reuseFailAlloc_4503_, 2, v_nextId_4474_);
lean_ctor_set(v_reuseFailAlloc_4503_, 3, v_steps_4475_);
lean_ctor_set(v_reuseFailAlloc_4503_, 4, v_queue_4476_);
lean_ctor_set(v_reuseFailAlloc_4503_, 5, v_basis_4477_);
lean_ctor_set(v_reuseFailAlloc_4503_, 6, v_diseqs_4478_);
lean_ctor_set(v_reuseFailAlloc_4503_, 7, v_invSet_4480_);
lean_ctor_set(v_reuseFailAlloc_4503_, 8, v_powIdentityVarCount_4481_);
lean_ctor_set(v_reuseFailAlloc_4503_, 9, v_numEq0_x3f_4482_);
lean_ctor_set_uint8(v_reuseFailAlloc_4503_, sizeof(void*)*10, v_recheck_4479_);
lean_ctor_set_uint8(v_reuseFailAlloc_4503_, sizeof(void*)*10 + 1, v_numEq0Updated_4483_);
v___x_4502_ = v_reuseFailAlloc_4503_;
goto v_reusejp_4501_;
}
v_reusejp_4501_:
{
return v___x_4502_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1(lean_object* v_e_4507_, lean_object* v_val_4508_, lean_object* v_s_4509_){
_start:
{
lean_object* v_denote_4510_; lean_object* v_vars_4511_; lean_object* v_varMap_4512_; lean_object* v___x_4514_; uint8_t v_isShared_4515_; uint8_t v_isSharedCheck_4520_; 
v_denote_4510_ = lean_ctor_get(v_s_4509_, 0);
v_vars_4511_ = lean_ctor_get(v_s_4509_, 1);
v_varMap_4512_ = lean_ctor_get(v_s_4509_, 2);
v_isSharedCheck_4520_ = !lean_is_exclusive(v_s_4509_);
if (v_isSharedCheck_4520_ == 0)
{
v___x_4514_ = v_s_4509_;
v_isShared_4515_ = v_isSharedCheck_4520_;
goto v_resetjp_4513_;
}
else
{
lean_inc(v_varMap_4512_);
lean_inc(v_vars_4511_);
lean_inc(v_denote_4510_);
lean_dec(v_s_4509_);
v___x_4514_ = lean_box(0);
v_isShared_4515_ = v_isSharedCheck_4520_;
goto v_resetjp_4513_;
}
v_resetjp_4513_:
{
lean_object* v___x_4516_; lean_object* v___x_4518_; 
v___x_4516_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_4510_, v_e_4507_, v_val_4508_);
if (v_isShared_4515_ == 0)
{
lean_ctor_set(v___x_4514_, 0, v___x_4516_);
v___x_4518_ = v___x_4514_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v___x_4516_);
lean_ctor_set(v_reuseFailAlloc_4519_, 1, v_vars_4511_);
lean_ctor_set(v_reuseFailAlloc_4519_, 2, v_varMap_4512_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2(lean_object* v_e_4521_, lean_object* v_val_4522_, lean_object* v_s_4523_){
_start:
{
lean_object* v_vars_4524_; lean_object* v_varMap_4525_; lean_object* v_denote_4526_; lean_object* v_natCastSet_4527_; lean_object* v_natCasts_4528_; uint8_t v_hasIntCast_4529_; lean_object* v___x_4531_; uint8_t v_isShared_4532_; uint8_t v_isSharedCheck_4537_; 
v_vars_4524_ = lean_ctor_get(v_s_4523_, 0);
v_varMap_4525_ = lean_ctor_get(v_s_4523_, 1);
v_denote_4526_ = lean_ctor_get(v_s_4523_, 2);
v_natCastSet_4527_ = lean_ctor_get(v_s_4523_, 3);
v_natCasts_4528_ = lean_ctor_get(v_s_4523_, 4);
v_hasIntCast_4529_ = lean_ctor_get_uint8(v_s_4523_, sizeof(void*)*5);
v_isSharedCheck_4537_ = !lean_is_exclusive(v_s_4523_);
if (v_isSharedCheck_4537_ == 0)
{
v___x_4531_ = v_s_4523_;
v_isShared_4532_ = v_isSharedCheck_4537_;
goto v_resetjp_4530_;
}
else
{
lean_inc(v_natCasts_4528_);
lean_inc(v_natCastSet_4527_);
lean_inc(v_denote_4526_);
lean_inc(v_varMap_4525_);
lean_inc(v_vars_4524_);
lean_dec(v_s_4523_);
v___x_4531_ = lean_box(0);
v_isShared_4532_ = v_isSharedCheck_4537_;
goto v_resetjp_4530_;
}
v_resetjp_4530_:
{
lean_object* v___x_4533_; lean_object* v___x_4535_; 
v___x_4533_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_4526_, v_e_4521_, v_val_4522_);
if (v_isShared_4532_ == 0)
{
lean_ctor_set(v___x_4531_, 2, v___x_4533_);
v___x_4535_ = v___x_4531_;
goto v_reusejp_4534_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v_vars_4524_);
lean_ctor_set(v_reuseFailAlloc_4536_, 1, v_varMap_4525_);
lean_ctor_set(v_reuseFailAlloc_4536_, 2, v___x_4533_);
lean_ctor_set(v_reuseFailAlloc_4536_, 3, v_natCastSet_4527_);
lean_ctor_set(v_reuseFailAlloc_4536_, 4, v_natCasts_4528_);
lean_ctor_set_uint8(v_reuseFailAlloc_4536_, sizeof(void*)*5, v_hasIntCast_4529_);
v___x_4535_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4534_;
}
v_reusejp_4534_:
{
return v___x_4535_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(lean_object* v_cls_4538_, lean_object* v_msg_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_){
_start:
{
lean_object* v_ref_4545_; lean_object* v___y_4546_; uint8_t v___y_4547_; lean_object* v___x_4548_; lean_object* v_traceState_4549_; lean_object* v_env_4550_; lean_object* v_nextMacroScope_4551_; lean_object* v_ngen_4552_; lean_object* v_auxDeclNGen_4553_; lean_object* v_cache_4554_; lean_object* v_recordedDeps_4555_; lean_object* v_messages_4556_; lean_object* v_infoState_4557_; lean_object* v_snapshotTasks_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4586_; 
v_ref_4545_ = lean_ctor_get(v___y_4542_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_);
v___y_4546_ = _res.v0;
v___y_4547_ = _res.v1;
}
v___x_4548_ = lean_st_ref_take(v___y_4543_);
v_traceState_4549_ = lean_ctor_get(v___x_4548_, 4);
v_env_4550_ = lean_ctor_get(v___x_4548_, 0);
v_nextMacroScope_4551_ = lean_ctor_get(v___x_4548_, 1);
v_ngen_4552_ = lean_ctor_get(v___x_4548_, 2);
v_auxDeclNGen_4553_ = lean_ctor_get(v___x_4548_, 3);
v_cache_4554_ = lean_ctor_get(v___x_4548_, 5);
v_recordedDeps_4555_ = lean_ctor_get(v___x_4548_, 6);
v_messages_4556_ = lean_ctor_get(v___x_4548_, 7);
v_infoState_4557_ = lean_ctor_get(v___x_4548_, 8);
v_snapshotTasks_4558_ = lean_ctor_get(v___x_4548_, 9);
v_isSharedCheck_4586_ = !lean_is_exclusive(v___x_4548_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4560_ = v___x_4548_;
v_isShared_4561_ = v_isSharedCheck_4586_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_snapshotTasks_4558_);
lean_inc(v_infoState_4557_);
lean_inc(v_messages_4556_);
lean_inc(v_recordedDeps_4555_);
lean_inc(v_cache_4554_);
lean_inc(v_traceState_4549_);
lean_inc(v_auxDeclNGen_4553_);
lean_inc(v_ngen_4552_);
lean_inc(v_nextMacroScope_4551_);
lean_inc(v_env_4550_);
lean_dec(v___x_4548_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4586_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
uint64_t v_tid_4562_; lean_object* v_traces_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4585_; 
v_tid_4562_ = lean_ctor_get_uint64(v_traceState_4549_, sizeof(void*)*1);
v_traces_4563_ = lean_ctor_get(v_traceState_4549_, 0);
v_isSharedCheck_4585_ = !lean_is_exclusive(v_traceState_4549_);
if (v_isSharedCheck_4585_ == 0)
{
v___x_4565_ = v_traceState_4549_;
v_isShared_4566_ = v_isSharedCheck_4585_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_traces_4563_);
lean_dec(v_traceState_4549_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4585_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v___x_4567_; lean_object* v___x_4568_; double v___x_4569_; uint8_t v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4578_; 
v___x_4567_ = lean_box(0);
v___x_4568_ = lean_box(0);
v___x_4569_ = lean_float_of_bits(0ULL);
v___x_4570_ = 0;
v___x_4571_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_4572_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4572_, 0, v_cls_4538_);
lean_ctor_set(v___x_4572_, 1, v___x_4568_);
lean_ctor_set(v___x_4572_, 2, v___x_4571_);
lean_ctor_set_float(v___x_4572_, sizeof(void*)*3, v___x_4569_);
lean_ctor_set_float(v___x_4572_, sizeof(void*)*3 + 8, v___x_4569_);
lean_ctor_set_uint8(v___x_4572_, sizeof(void*)*3 + 16, v___x_4570_);
v___x_4573_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_4574_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4574_, 0, v___x_4572_);
lean_ctor_set(v___x_4574_, 1, v___y_4546_);
lean_ctor_set(v___x_4574_, 2, v___x_4573_);
lean_inc(v_ref_4545_);
v___x_4575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4575_, 0, v_ref_4545_);
lean_ctor_set(v___x_4575_, 1, v___x_4574_);
v___x_4576_ = l_Lean_PersistentArray_push___redArg(v_traces_4563_, v___x_4575_);
if (v_isShared_4566_ == 0)
{
lean_ctor_set(v___x_4565_, 0, v___x_4576_);
v___x_4578_ = v___x_4565_;
goto v_reusejp_4577_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v___x_4576_);
lean_ctor_set_uint64(v_reuseFailAlloc_4584_, sizeof(void*)*1, v_tid_4562_);
v___x_4578_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4577_;
}
v_reusejp_4577_:
{
lean_object* v___x_4580_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v___x_4578_);
v___x_4580_ = v___x_4560_;
goto v_reusejp_4579_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v_env_4550_);
lean_ctor_set(v_reuseFailAlloc_4583_, 1, v_nextMacroScope_4551_);
lean_ctor_set(v_reuseFailAlloc_4583_, 2, v_ngen_4552_);
lean_ctor_set(v_reuseFailAlloc_4583_, 3, v_auxDeclNGen_4553_);
lean_ctor_set(v_reuseFailAlloc_4583_, 4, v___x_4578_);
lean_ctor_set(v_reuseFailAlloc_4583_, 5, v_cache_4554_);
lean_ctor_set(v_reuseFailAlloc_4583_, 6, v_recordedDeps_4555_);
lean_ctor_set(v_reuseFailAlloc_4583_, 7, v_messages_4556_);
lean_ctor_set(v_reuseFailAlloc_4583_, 8, v_infoState_4557_);
lean_ctor_set(v_reuseFailAlloc_4583_, 9, v_snapshotTasks_4558_);
v___x_4580_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4579_;
}
v_reusejp_4579_:
{
lean_object* v___x_4581_; uint8_t v_tag_4582_; 
v___x_4581_ = lean_st_ref_put(v___y_4543_, v___x_4580_);
v_tag_4582_ = 0;
struct lean_results_1 _res = {v___x_4567_, v_tag_4582_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg___boxed(lean_object* v_cls_4587_, lean_object* v_msg_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_){
_start:
{
lean_object* v_res_4594_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v_cls_4587_, v_msg_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_);
v_res_4594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4594_, 0, _res.v0);
}
lean_dec(v___y_4592_);
lean_dec_ref(v___y_4591_);
lean_dec(v___y_4590_);
lean_dec_ref(v___y_4589_);
return v_res_4594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(lean_object* v_cls_4595_, lean_object* v_msg_4596_, lean_object* v___y_4597_, lean_object* v___y_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_){
_start:
{
lean_object* v_ref_4602_; lean_object* v___y_4603_; uint8_t v___y_4604_; lean_object* v___x_4605_; lean_object* v_traceState_4606_; lean_object* v_env_4607_; lean_object* v_nextMacroScope_4608_; lean_object* v_ngen_4609_; lean_object* v_auxDeclNGen_4610_; lean_object* v_cache_4611_; lean_object* v_recordedDeps_4612_; lean_object* v_messages_4613_; lean_object* v_infoState_4614_; lean_object* v_snapshotTasks_4615_; lean_object* v___x_4617_; uint8_t v_isShared_4618_; uint8_t v_isSharedCheck_4643_; 
v_ref_4602_ = lean_ctor_get(v___y_4599_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_4596_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_);
v___y_4603_ = _res.v0;
v___y_4604_ = _res.v1;
}
v___x_4605_ = lean_st_ref_take(v___y_4600_);
v_traceState_4606_ = lean_ctor_get(v___x_4605_, 4);
v_env_4607_ = lean_ctor_get(v___x_4605_, 0);
v_nextMacroScope_4608_ = lean_ctor_get(v___x_4605_, 1);
v_ngen_4609_ = lean_ctor_get(v___x_4605_, 2);
v_auxDeclNGen_4610_ = lean_ctor_get(v___x_4605_, 3);
v_cache_4611_ = lean_ctor_get(v___x_4605_, 5);
v_recordedDeps_4612_ = lean_ctor_get(v___x_4605_, 6);
v_messages_4613_ = lean_ctor_get(v___x_4605_, 7);
v_infoState_4614_ = lean_ctor_get(v___x_4605_, 8);
v_snapshotTasks_4615_ = lean_ctor_get(v___x_4605_, 9);
v_isSharedCheck_4643_ = !lean_is_exclusive(v___x_4605_);
if (v_isSharedCheck_4643_ == 0)
{
v___x_4617_ = v___x_4605_;
v_isShared_4618_ = v_isSharedCheck_4643_;
goto v_resetjp_4616_;
}
else
{
lean_inc(v_snapshotTasks_4615_);
lean_inc(v_infoState_4614_);
lean_inc(v_messages_4613_);
lean_inc(v_recordedDeps_4612_);
lean_inc(v_cache_4611_);
lean_inc(v_traceState_4606_);
lean_inc(v_auxDeclNGen_4610_);
lean_inc(v_ngen_4609_);
lean_inc(v_nextMacroScope_4608_);
lean_inc(v_env_4607_);
lean_dec(v___x_4605_);
v___x_4617_ = lean_box(0);
v_isShared_4618_ = v_isSharedCheck_4643_;
goto v_resetjp_4616_;
}
v_resetjp_4616_:
{
uint64_t v_tid_4619_; lean_object* v_traces_4620_; lean_object* v___x_4622_; uint8_t v_isShared_4623_; uint8_t v_isSharedCheck_4642_; 
v_tid_4619_ = lean_ctor_get_uint64(v_traceState_4606_, sizeof(void*)*1);
v_traces_4620_ = lean_ctor_get(v_traceState_4606_, 0);
v_isSharedCheck_4642_ = !lean_is_exclusive(v_traceState_4606_);
if (v_isSharedCheck_4642_ == 0)
{
v___x_4622_ = v_traceState_4606_;
v_isShared_4623_ = v_isSharedCheck_4642_;
goto v_resetjp_4621_;
}
else
{
lean_inc(v_traces_4620_);
lean_dec(v_traceState_4606_);
v___x_4622_ = lean_box(0);
v_isShared_4623_ = v_isSharedCheck_4642_;
goto v_resetjp_4621_;
}
v_resetjp_4621_:
{
lean_object* v___x_4624_; lean_object* v___x_4625_; double v___x_4626_; uint8_t v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4635_; 
v___x_4624_ = lean_box(0);
v___x_4625_ = lean_box(0);
v___x_4626_ = lean_float_of_bits(0ULL);
v___x_4627_ = 0;
v___x_4628_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_4629_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4629_, 0, v_cls_4595_);
lean_ctor_set(v___x_4629_, 1, v___x_4625_);
lean_ctor_set(v___x_4629_, 2, v___x_4628_);
lean_ctor_set_float(v___x_4629_, sizeof(void*)*3, v___x_4626_);
lean_ctor_set_float(v___x_4629_, sizeof(void*)*3 + 8, v___x_4626_);
lean_ctor_set_uint8(v___x_4629_, sizeof(void*)*3 + 16, v___x_4627_);
v___x_4630_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_4631_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4631_, 0, v___x_4629_);
lean_ctor_set(v___x_4631_, 1, v___y_4603_);
lean_ctor_set(v___x_4631_, 2, v___x_4630_);
lean_inc(v_ref_4602_);
v___x_4632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4632_, 0, v_ref_4602_);
lean_ctor_set(v___x_4632_, 1, v___x_4631_);
v___x_4633_ = l_Lean_PersistentArray_push___redArg(v_traces_4620_, v___x_4632_);
if (v_isShared_4623_ == 0)
{
lean_ctor_set(v___x_4622_, 0, v___x_4633_);
v___x_4635_ = v___x_4622_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v___x_4633_);
lean_ctor_set_uint64(v_reuseFailAlloc_4641_, sizeof(void*)*1, v_tid_4619_);
v___x_4635_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
lean_object* v___x_4637_; 
if (v_isShared_4618_ == 0)
{
lean_ctor_set(v___x_4617_, 4, v___x_4635_);
v___x_4637_ = v___x_4617_;
goto v_reusejp_4636_;
}
else
{
lean_object* v_reuseFailAlloc_4640_; 
v_reuseFailAlloc_4640_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4640_, 0, v_env_4607_);
lean_ctor_set(v_reuseFailAlloc_4640_, 1, v_nextMacroScope_4608_);
lean_ctor_set(v_reuseFailAlloc_4640_, 2, v_ngen_4609_);
lean_ctor_set(v_reuseFailAlloc_4640_, 3, v_auxDeclNGen_4610_);
lean_ctor_set(v_reuseFailAlloc_4640_, 4, v___x_4635_);
lean_ctor_set(v_reuseFailAlloc_4640_, 5, v_cache_4611_);
lean_ctor_set(v_reuseFailAlloc_4640_, 6, v_recordedDeps_4612_);
lean_ctor_set(v_reuseFailAlloc_4640_, 7, v_messages_4613_);
lean_ctor_set(v_reuseFailAlloc_4640_, 8, v_infoState_4614_);
lean_ctor_set(v_reuseFailAlloc_4640_, 9, v_snapshotTasks_4615_);
v___x_4637_ = v_reuseFailAlloc_4640_;
goto v_reusejp_4636_;
}
v_reusejp_4636_:
{
lean_object* v___x_4638_; uint8_t v_tag_4639_; 
v___x_4638_ = lean_st_ref_put(v___y_4600_, v___x_4637_);
v_tag_4639_ = 0;
struct lean_results_1 _res = {v___x_4624_, v_tag_4639_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg___boxed(lean_object* v_cls_4644_, lean_object* v_msg_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_){
_start:
{
lean_object* v_res_4651_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v_cls_4644_, v_msg_4645_, v___y_4646_, v___y_4647_, v___y_4648_, v___y_4649_);
v_res_4651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4651_, 0, _res.v0);
}
lean_dec(v___y_4649_);
lean_dec_ref(v___y_4648_);
lean_dec(v___y_4647_);
lean_dec_ref(v___y_4646_);
return v_res_4651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(lean_object* v_cls_4652_, lean_object* v_msg_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_){
_start:
{
lean_object* v_ref_4659_; lean_object* v___y_4660_; uint8_t v___y_4661_; lean_object* v___x_4662_; lean_object* v_traceState_4663_; lean_object* v_env_4664_; lean_object* v_nextMacroScope_4665_; lean_object* v_ngen_4666_; lean_object* v_auxDeclNGen_4667_; lean_object* v_cache_4668_; lean_object* v_recordedDeps_4669_; lean_object* v_messages_4670_; lean_object* v_infoState_4671_; lean_object* v_snapshotTasks_4672_; lean_object* v___x_4674_; uint8_t v_isShared_4675_; uint8_t v_isSharedCheck_4700_; 
v_ref_4659_ = lean_ctor_get(v___y_4656_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_);
v___y_4660_ = _res.v0;
v___y_4661_ = _res.v1;
}
v___x_4662_ = lean_st_ref_take(v___y_4657_);
v_traceState_4663_ = lean_ctor_get(v___x_4662_, 4);
v_env_4664_ = lean_ctor_get(v___x_4662_, 0);
v_nextMacroScope_4665_ = lean_ctor_get(v___x_4662_, 1);
v_ngen_4666_ = lean_ctor_get(v___x_4662_, 2);
v_auxDeclNGen_4667_ = lean_ctor_get(v___x_4662_, 3);
v_cache_4668_ = lean_ctor_get(v___x_4662_, 5);
v_recordedDeps_4669_ = lean_ctor_get(v___x_4662_, 6);
v_messages_4670_ = lean_ctor_get(v___x_4662_, 7);
v_infoState_4671_ = lean_ctor_get(v___x_4662_, 8);
v_snapshotTasks_4672_ = lean_ctor_get(v___x_4662_, 9);
v_isSharedCheck_4700_ = !lean_is_exclusive(v___x_4662_);
if (v_isSharedCheck_4700_ == 0)
{
v___x_4674_ = v___x_4662_;
v_isShared_4675_ = v_isSharedCheck_4700_;
goto v_resetjp_4673_;
}
else
{
lean_inc(v_snapshotTasks_4672_);
lean_inc(v_infoState_4671_);
lean_inc(v_messages_4670_);
lean_inc(v_recordedDeps_4669_);
lean_inc(v_cache_4668_);
lean_inc(v_traceState_4663_);
lean_inc(v_auxDeclNGen_4667_);
lean_inc(v_ngen_4666_);
lean_inc(v_nextMacroScope_4665_);
lean_inc(v_env_4664_);
lean_dec(v___x_4662_);
v___x_4674_ = lean_box(0);
v_isShared_4675_ = v_isSharedCheck_4700_;
goto v_resetjp_4673_;
}
v_resetjp_4673_:
{
uint64_t v_tid_4676_; lean_object* v_traces_4677_; lean_object* v___x_4679_; uint8_t v_isShared_4680_; uint8_t v_isSharedCheck_4699_; 
v_tid_4676_ = lean_ctor_get_uint64(v_traceState_4663_, sizeof(void*)*1);
v_traces_4677_ = lean_ctor_get(v_traceState_4663_, 0);
v_isSharedCheck_4699_ = !lean_is_exclusive(v_traceState_4663_);
if (v_isSharedCheck_4699_ == 0)
{
v___x_4679_ = v_traceState_4663_;
v_isShared_4680_ = v_isSharedCheck_4699_;
goto v_resetjp_4678_;
}
else
{
lean_inc(v_traces_4677_);
lean_dec(v_traceState_4663_);
v___x_4679_ = lean_box(0);
v_isShared_4680_ = v_isSharedCheck_4699_;
goto v_resetjp_4678_;
}
v_resetjp_4678_:
{
lean_object* v___x_4681_; lean_object* v___x_4682_; double v___x_4683_; uint8_t v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4692_; 
v___x_4681_ = lean_box(0);
v___x_4682_ = lean_box(0);
v___x_4683_ = lean_float_of_bits(0ULL);
v___x_4684_ = 0;
v___x_4685_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_4686_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4686_, 0, v_cls_4652_);
lean_ctor_set(v___x_4686_, 1, v___x_4682_);
lean_ctor_set(v___x_4686_, 2, v___x_4685_);
lean_ctor_set_float(v___x_4686_, sizeof(void*)*3, v___x_4683_);
lean_ctor_set_float(v___x_4686_, sizeof(void*)*3 + 8, v___x_4683_);
lean_ctor_set_uint8(v___x_4686_, sizeof(void*)*3 + 16, v___x_4684_);
v___x_4687_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_4688_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4688_, 0, v___x_4686_);
lean_ctor_set(v___x_4688_, 1, v___y_4660_);
lean_ctor_set(v___x_4688_, 2, v___x_4687_);
lean_inc(v_ref_4659_);
v___x_4689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4689_, 0, v_ref_4659_);
lean_ctor_set(v___x_4689_, 1, v___x_4688_);
v___x_4690_ = l_Lean_PersistentArray_push___redArg(v_traces_4677_, v___x_4689_);
if (v_isShared_4680_ == 0)
{
lean_ctor_set(v___x_4679_, 0, v___x_4690_);
v___x_4692_ = v___x_4679_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4698_; 
v_reuseFailAlloc_4698_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4698_, 0, v___x_4690_);
lean_ctor_set_uint64(v_reuseFailAlloc_4698_, sizeof(void*)*1, v_tid_4676_);
v___x_4692_ = v_reuseFailAlloc_4698_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
lean_object* v___x_4694_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set(v___x_4674_, 4, v___x_4692_);
v___x_4694_ = v___x_4674_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4697_; 
v_reuseFailAlloc_4697_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4697_, 0, v_env_4664_);
lean_ctor_set(v_reuseFailAlloc_4697_, 1, v_nextMacroScope_4665_);
lean_ctor_set(v_reuseFailAlloc_4697_, 2, v_ngen_4666_);
lean_ctor_set(v_reuseFailAlloc_4697_, 3, v_auxDeclNGen_4667_);
lean_ctor_set(v_reuseFailAlloc_4697_, 4, v___x_4692_);
lean_ctor_set(v_reuseFailAlloc_4697_, 5, v_cache_4668_);
lean_ctor_set(v_reuseFailAlloc_4697_, 6, v_recordedDeps_4669_);
lean_ctor_set(v_reuseFailAlloc_4697_, 7, v_messages_4670_);
lean_ctor_set(v_reuseFailAlloc_4697_, 8, v_infoState_4671_);
lean_ctor_set(v_reuseFailAlloc_4697_, 9, v_snapshotTasks_4672_);
v___x_4694_ = v_reuseFailAlloc_4697_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
lean_object* v___x_4695_; uint8_t v_tag_4696_; 
v___x_4695_ = lean_st_ref_put(v___y_4657_, v___x_4694_);
v_tag_4696_ = 0;
struct lean_results_1 _res = {v___x_4681_, v_tag_4696_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg___boxed(lean_object* v_cls_4701_, lean_object* v_msg_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_){
_start:
{
lean_object* v_res_4708_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v_cls_4701_, v_msg_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_);
v_res_4708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4708_, 0, _res.v0);
}
lean_dec(v___y_4706_);
lean_dec_ref(v___y_4705_);
lean_dec(v___y_4704_);
lean_dec_ref(v___y_4703_);
return v_res_4708_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2(void){
_start:
{
lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; 
v___x_4714_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_4715_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7));
v___x_4716_ = l_Lean_Name_append(v___x_4715_, v___x_4714_);
return v___x_4716_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4(void){
_start:
{
lean_object* v___x_4718_; lean_object* v___x_4719_; 
v___x_4718_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__3));
v___x_4719_ = l_Lean_stringToMessageData(v___x_4718_);
return v___x_4719_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6(void){
_start:
{
lean_object* v___x_4721_; lean_object* v___x_4722_; 
v___x_4721_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__5));
v___x_4722_ = l_Lean_stringToMessageData(v___x_4721_);
return v___x_4722_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8(void){
_start:
{
lean_object* v___x_4724_; lean_object* v___x_4725_; 
v___x_4724_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__7));
v___x_4725_ = l_Lean_stringToMessageData(v___x_4724_);
return v___x_4725_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10(void){
_start:
{
lean_object* v___x_4727_; lean_object* v___x_4728_; 
v___x_4727_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__9));
v___x_4728_ = l_Lean_stringToMessageData(v___x_4727_);
return v___x_4728_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12(void){
_start:
{
lean_object* v___x_4730_; lean_object* v___x_4731_; 
v___x_4730_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__11));
v___x_4731_ = l_Lean_stringToMessageData(v___x_4730_);
return v___x_4731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_internalize(lean_object* v_e_4732_, lean_object* v_parent_x3f_4733_, lean_object* v_a_4734_, lean_object* v_a_4735_, lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_, lean_object* v_a_4739_, lean_object* v_a_4740_, lean_object* v_a_4741_, lean_object* v_a_4742_, lean_object* v_a_4743_){
_start:
{
lean_object* v___y_4746_; lean_object* v___y_4747_; lean_object* v___y_4748_; lean_object* v___y_4749_; lean_object* v___y_4750_; lean_object* v___y_4751_; lean_object* v___y_4752_; lean_object* v___y_4753_; lean_object* v___y_4754_; lean_object* v___y_4755_; lean_object* v___y_4756_; lean_object* v___y_4757_; lean_object* v___y_4766_; lean_object* v___y_4767_; lean_object* v___y_4768_; lean_object* v___y_4769_; lean_object* v___y_4770_; lean_object* v___y_4771_; lean_object* v___y_4772_; lean_object* v___y_4773_; lean_object* v___y_4774_; lean_object* v___y_4775_; lean_object* v___y_4776_; lean_object* v___y_4777_; lean_object* v___y_4786_; lean_object* v___y_4787_; lean_object* v___y_4788_; lean_object* v___y_4789_; lean_object* v___y_4790_; lean_object* v___y_4791_; lean_object* v___y_4792_; lean_object* v___y_4793_; lean_object* v___y_4794_; lean_object* v___y_4795_; lean_object* v___y_4796_; lean_object* v___y_4797_; lean_object* v___y_4808_; lean_object* v___y_4809_; lean_object* v___y_4810_; lean_object* v___y_4811_; lean_object* v___y_4812_; lean_object* v___y_4813_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v___y_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; lean_object* v___y_4827_; uint8_t v___y_4828_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_4736_);
v___y_4827_ = _res.v0;
v___y_4828_ = _res.v1;
}
if (v___y_4828_ == 0)
{
uint8_t v_ring_4829_; 
v_ring_4829_ = lean_ctor_get_uint8(v___y_4827_, sizeof(void*)*19 + 23);
lean_dec(v___y_4827_);
if (v_ring_4829_ == 0)
{
lean_object* v___x_4830_; uint8_t v_tag_4831_; 
lean_dec_ref(v_e_4732_);
v___x_4830_ = lean_box(0);
v_tag_4831_ = 0;
struct lean_results_1 _res = {v___x_4830_, v_tag_4831_};
return _res;
}
else
{
uint8_t v___x_4832_; 
v___x_4832_ = l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent(v_parent_x3f_4733_);
if (v___x_4832_ == 0)
{
lean_object* v___y_4833_; uint8_t v___y_4834_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(v_e_4732_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4833_ = _res.v0;
v___y_4834_ = _res.v1;
}
if (v___y_4834_ == 0)
{
uint8_t v___x_4835_; 
v___x_4835_ = lean_unbox(v___y_4833_);
lean_dec(v___y_4833_);
if (v___x_4835_ == 0)
{
lean_object* v___y_4836_; uint8_t v___y_4837_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(v_e_4732_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4836_ = _res.v0;
v___y_4837_ = _res.v1;
}
if (v___y_4837_ == 0)
{
lean_object* v___x_4838_; 
lean_dec(v___y_4836_);
v___x_4838_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(v_e_4732_);
if (lean_obj_tag(v___x_4838_) == 1)
{
lean_object* v_val_4839_; uint8_t v_a_4841_; uint8_t v___x_5017_; 
v_val_4839_ = lean_ctor_get(v___x_4838_, 0);
lean_inc(v_val_4839_);
lean_dec_ref_known(v___x_4838_, 1);
v___x_5017_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent(v_parent_x3f_4733_);
if (v___x_5017_ == 0)
{
uint8_t v___x_5018_; 
v___x_5018_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(v_parent_x3f_4733_);
if (v___x_5018_ == 0)
{
v_a_4841_ = v___x_5018_;
goto v___jp_4840_;
}
else
{
lean_object* v___y_5019_; uint8_t v___y_5020_; 
lean_inc(v_val_4839_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_val_4839_, v_a_4736_, v_a_4741_);
v___y_5019_ = _res.v0;
v___y_5020_ = _res.v1;
}
if (v___y_5020_ == 0)
{
uint8_t v___x_5021_; 
v___x_5021_ = lean_unbox(v___y_5019_);
if (v___x_5021_ == 0)
{
uint8_t v___x_5022_; 
v___x_5022_ = lean_unbox(v___y_5019_);
lean_dec(v___y_5019_);
v_a_4841_ = v___x_5022_;
goto v___jp_4840_;
}
else
{
lean_object* v___x_5023_; uint8_t v_tag_5024_; 
lean_dec(v___y_5019_);
lean_dec(v_val_4839_);
lean_dec_ref(v_e_4732_);
v___x_5023_ = lean_box(0);
v_tag_5024_ = 0;
struct lean_results_1 _res = {v___x_5023_, v_tag_5024_};
return _res;
}
}
else
{
uint8_t v_tag_5025_; 
lean_dec(v_val_4839_);
lean_dec_ref(v_e_4732_);
v_tag_5025_ = 1;
struct lean_results_1 _res = {v___y_5019_, v_tag_5025_};
return _res;
}
}
}
else
{
lean_object* v___x_5026_; uint8_t v_tag_5027_; 
lean_dec(v_val_4839_);
lean_dec_ref(v_e_4732_);
v___x_5026_ = lean_box(0);
v_tag_5027_ = 0;
struct lean_results_1 _res = {v___x_5026_, v_tag_5027_};
return _res;
}
v___jp_4840_:
{
lean_object* v___y_4842_; uint8_t v___y_4843_; 
lean_inc(v_val_4839_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_val_4839_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4842_ = _res.v0;
v___y_4843_ = _res.v1;
}
if (v___y_4843_ == 0)
{
if (lean_obj_tag(v___y_4842_) == 1)
{
lean_object* v_val_4844_; lean_object* v___x_4846_; uint8_t v_isShared_4847_; uint8_t v_isSharedCheck_4884_; 
lean_dec(v_val_4839_);
v_val_4844_ = lean_ctor_get(v___y_4842_, 0);
v_isSharedCheck_4884_ = !lean_is_exclusive(v___y_4842_);
if (v_isSharedCheck_4884_ == 0)
{
v___x_4846_ = v___y_4842_;
v_isShared_4847_ = v_isSharedCheck_4884_;
goto v_resetjp_4845_;
}
else
{
lean_inc(v_val_4844_);
lean_dec(v___y_4842_);
v___x_4846_ = lean_box(0);
v_isShared_4847_ = v_isSharedCheck_4884_;
goto v_resetjp_4845_;
}
v_resetjp_4845_:
{
lean_object* v___x_4848_; lean_object* v___y_4849_; uint8_t v___y_4850_; 
lean_inc(v_val_4844_);
v___x_4848_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4848_, 0, v_val_4844_);
lean_ctor_set_uint8(v___x_4848_, sizeof(void*)*1, v_a_4841_);
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(v_e_4732_, v_ring_4829_, v___x_4848_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4849_ = _res.v0;
v___y_4850_ = _res.v1;
}
if (v___y_4850_ == 0)
{
if (lean_obj_tag(v___y_4849_) == 1)
{
lean_object* v_toCold_4851_; lean_object* v_options_4852_; lean_object* v_val_4853_; lean_object* v___x_4855_; uint8_t v_isShared_4856_; uint8_t v_isSharedCheck_4880_; 
v_toCold_4851_ = lean_ctor_get(v_a_4742_, 0);
v_options_4852_ = lean_ctor_get(v_toCold_4851_, 2);
v_val_4853_ = lean_ctor_get(v___y_4849_, 0);
v_isSharedCheck_4880_ = !lean_is_exclusive(v___y_4849_);
if (v_isSharedCheck_4880_ == 0)
{
v___x_4855_ = v___y_4849_;
v_isShared_4856_ = v_isSharedCheck_4880_;
goto v_resetjp_4854_;
}
else
{
lean_inc(v_val_4853_);
lean_dec(v___y_4849_);
v___x_4855_ = lean_box(0);
v_isShared_4856_ = v_isSharedCheck_4880_;
goto v_resetjp_4854_;
}
v_resetjp_4854_:
{
lean_object* v_inheritedTraceOptions_4857_; uint8_t v_hasTrace_4858_; lean_object* v___f_4859_; 
v_inheritedTraceOptions_4857_ = lean_ctor_get(v_toCold_4851_, 11);
v_hasTrace_4858_ = lean_ctor_get_uint8(v_options_4852_, sizeof(void*)*1);
lean_inc_ref(v_e_4732_);
v___f_4859_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0), 3, 2);
lean_closure_set(v___f_4859_, 0, v_e_4732_);
lean_closure_set(v___f_4859_, 1, v_val_4853_);
if (v_hasTrace_4858_ == 0)
{
lean_del_object(v___x_4855_);
lean_del_object(v___x_4846_);
lean_dec(v_val_4844_);
v___y_4786_ = v___f_4859_;
v___y_4787_ = v___x_4848_;
v___y_4788_ = v_a_4734_;
v___y_4789_ = v_a_4735_;
v___y_4790_ = v_a_4736_;
v___y_4791_ = v_a_4737_;
v___y_4792_ = v_a_4738_;
v___y_4793_ = v_a_4739_;
v___y_4794_ = v_a_4740_;
v___y_4795_ = v_a_4741_;
v___y_4796_ = v_a_4742_;
v___y_4797_ = v_a_4743_;
goto v___jp_4785_;
}
else
{
lean_object* v___x_4860_; lean_object* v___x_4861_; uint8_t v___x_4862_; 
v___x_4860_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_4861_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_4862_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4857_, v_options_4852_, v___x_4861_);
if (v___x_4862_ == 0)
{
lean_del_object(v___x_4855_);
lean_del_object(v___x_4846_);
lean_dec(v_val_4844_);
v___y_4786_ = v___f_4859_;
v___y_4787_ = v___x_4848_;
v___y_4788_ = v_a_4734_;
v___y_4789_ = v_a_4735_;
v___y_4790_ = v_a_4736_;
v___y_4791_ = v_a_4737_;
v___y_4792_ = v_a_4738_;
v___y_4793_ = v_a_4739_;
v___y_4794_ = v_a_4740_;
v___y_4795_ = v_a_4741_;
v___y_4796_ = v_a_4742_;
v___y_4797_ = v_a_4743_;
goto v___jp_4785_;
}
else
{
lean_object* v___y_4863_; uint8_t v___y_4864_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4863_ = _res.v0;
v___y_4864_ = _res.v1;
}
if (v___y_4864_ == 0)
{
lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4868_; 
lean_dec(v___y_4863_);
v___x_4865_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4);
v___x_4866_ = l_Nat_reprFast(v_val_4844_);
lean_dec(v_val_4844_);
if (v_isShared_4856_ == 0)
{
lean_ctor_set_tag(v___x_4855_, 3);
lean_ctor_set(v___x_4855_, 0, v___x_4866_);
v___x_4868_ = v___x_4855_;
goto v_reusejp_4867_;
}
else
{
lean_object* v_reuseFailAlloc_4879_; 
v_reuseFailAlloc_4879_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4879_, 0, v___x_4866_);
v___x_4868_ = v_reuseFailAlloc_4879_;
goto v_reusejp_4867_;
}
v_reusejp_4867_:
{
lean_object* v___x_4870_; 
if (v_isShared_4847_ == 0)
{
lean_ctor_set_tag(v___x_4846_, 0);
lean_ctor_set(v___x_4846_, 0, v___x_4868_);
v___x_4870_ = v___x_4846_;
goto v_reusejp_4869_;
}
else
{
lean_object* v_reuseFailAlloc_4878_; 
v_reuseFailAlloc_4878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4878_, 0, v___x_4868_);
v___x_4870_ = v_reuseFailAlloc_4878_;
goto v_reusejp_4869_;
}
v_reusejp_4869_:
{
lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___y_4876_; uint8_t v___y_4877_; 
v___x_4871_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4871_, 0, v___x_4865_);
lean_ctor_set(v___x_4871_, 1, v___x_4870_);
v___x_4872_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_4873_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4873_, 0, v___x_4871_);
lean_ctor_set(v___x_4873_, 1, v___x_4872_);
lean_inc_ref(v_e_4732_);
v___x_4874_ = l_Lean_MessageData_ofExpr(v_e_4732_);
v___x_4875_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4875_, 0, v___x_4873_);
lean_ctor_set(v___x_4875_, 1, v___x_4874_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v___x_4860_, v___x_4875_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4876_ = _res.v0;
v___y_4877_ = _res.v1;
}
if (v___y_4877_ == 0)
{
lean_dec(v___y_4876_);
v___y_4786_ = v___f_4859_;
v___y_4787_ = v___x_4848_;
v___y_4788_ = v_a_4734_;
v___y_4789_ = v_a_4735_;
v___y_4790_ = v_a_4736_;
v___y_4791_ = v_a_4737_;
v___y_4792_ = v_a_4738_;
v___y_4793_ = v_a_4739_;
v___y_4794_ = v_a_4740_;
v___y_4795_ = v_a_4741_;
v___y_4796_ = v_a_4742_;
v___y_4797_ = v_a_4743_;
goto v___jp_4785_;
}
else
{
lean_dec_ref(v___f_4859_);
lean_dec_ref_known(v___x_4848_, 1);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4876_, v___y_4877_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___f_4859_);
lean_del_object(v___x_4855_);
lean_dec_ref_known(v___x_4848_, 1);
lean_del_object(v___x_4846_);
lean_dec(v_val_4844_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4863_, v___y_4864_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4881_; uint8_t v_tag_4882_; 
lean_dec(v___y_4849_);
lean_dec_ref_known(v___x_4848_, 1);
lean_del_object(v___x_4846_);
lean_dec(v_val_4844_);
lean_dec_ref(v_e_4732_);
v___x_4881_ = lean_box(0);
v_tag_4882_ = 0;
struct lean_results_1 _res = {v___x_4881_, v_tag_4882_};
return _res;
}
}
else
{
uint8_t v_tag_4883_; 
lean_dec_ref_known(v___x_4848_, 1);
lean_del_object(v___x_4846_);
lean_dec(v_val_4844_);
lean_dec_ref(v_e_4732_);
v_tag_4883_ = 1;
struct lean_results_1 _res = {v___y_4849_, v_tag_4883_};
return _res;
}
}
}
else
{
lean_object* v___y_4885_; uint8_t v___y_4886_; 
lean_dec(v___y_4842_);
lean_inc(v_val_4839_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(v_val_4839_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4885_ = _res.v0;
v___y_4886_ = _res.v1;
}
if (v___y_4886_ == 0)
{
if (lean_obj_tag(v___y_4885_) == 1)
{
lean_object* v_val_4887_; lean_object* v___x_4889_; uint8_t v_isShared_4890_; uint8_t v_isSharedCheck_4926_; 
lean_dec(v_val_4839_);
v_val_4887_ = lean_ctor_get(v___y_4885_, 0);
v_isSharedCheck_4926_ = !lean_is_exclusive(v___y_4885_);
if (v_isSharedCheck_4926_ == 0)
{
v___x_4889_ = v___y_4885_;
v_isShared_4890_ = v_isSharedCheck_4926_;
goto v_resetjp_4888_;
}
else
{
lean_inc(v_val_4887_);
lean_dec(v___y_4885_);
v___x_4889_ = lean_box(0);
v_isShared_4890_ = v_isSharedCheck_4926_;
goto v_resetjp_4888_;
}
v_resetjp_4888_:
{
lean_object* v___y_4891_; uint8_t v___y_4892_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_sreify_x3f(v_e_4732_, v_val_4887_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4891_ = _res.v0;
v___y_4892_ = _res.v1;
}
if (v___y_4892_ == 0)
{
if (lean_obj_tag(v___y_4891_) == 1)
{
lean_object* v_toCold_4893_; lean_object* v_options_4894_; lean_object* v_val_4895_; lean_object* v___x_4897_; uint8_t v_isShared_4898_; uint8_t v_isSharedCheck_4922_; 
v_toCold_4893_ = lean_ctor_get(v_a_4742_, 0);
v_options_4894_ = lean_ctor_get(v_toCold_4893_, 2);
v_val_4895_ = lean_ctor_get(v___y_4891_, 0);
v_isSharedCheck_4922_ = !lean_is_exclusive(v___y_4891_);
if (v_isSharedCheck_4922_ == 0)
{
v___x_4897_ = v___y_4891_;
v_isShared_4898_ = v_isSharedCheck_4922_;
goto v_resetjp_4896_;
}
else
{
lean_inc(v_val_4895_);
lean_dec(v___y_4891_);
v___x_4897_ = lean_box(0);
v_isShared_4898_ = v_isSharedCheck_4922_;
goto v_resetjp_4896_;
}
v_resetjp_4896_:
{
lean_object* v_inheritedTraceOptions_4899_; uint8_t v_hasTrace_4900_; lean_object* v___f_4901_; 
v_inheritedTraceOptions_4899_ = lean_ctor_get(v_toCold_4893_, 11);
v_hasTrace_4900_ = lean_ctor_get_uint8(v_options_4894_, sizeof(void*)*1);
lean_inc_ref(v_e_4732_);
v___f_4901_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1), 3, 2);
lean_closure_set(v___f_4901_, 0, v_e_4732_);
lean_closure_set(v___f_4901_, 1, v_val_4895_);
if (v_hasTrace_4900_ == 0)
{
lean_del_object(v___x_4897_);
lean_del_object(v___x_4889_);
v___y_4766_ = v___f_4901_;
v___y_4767_ = v_val_4887_;
v___y_4768_ = v_a_4734_;
v___y_4769_ = v_a_4735_;
v___y_4770_ = v_a_4736_;
v___y_4771_ = v_a_4737_;
v___y_4772_ = v_a_4738_;
v___y_4773_ = v_a_4739_;
v___y_4774_ = v_a_4740_;
v___y_4775_ = v_a_4741_;
v___y_4776_ = v_a_4742_;
v___y_4777_ = v_a_4743_;
goto v___jp_4765_;
}
else
{
lean_object* v___x_4902_; lean_object* v___x_4903_; uint8_t v___x_4904_; 
v___x_4902_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_4903_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_4904_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4899_, v_options_4894_, v___x_4903_);
if (v___x_4904_ == 0)
{
lean_del_object(v___x_4897_);
lean_del_object(v___x_4889_);
v___y_4766_ = v___f_4901_;
v___y_4767_ = v_val_4887_;
v___y_4768_ = v_a_4734_;
v___y_4769_ = v_a_4735_;
v___y_4770_ = v_a_4736_;
v___y_4771_ = v_a_4737_;
v___y_4772_ = v_a_4738_;
v___y_4773_ = v_a_4739_;
v___y_4774_ = v_a_4740_;
v___y_4775_ = v_a_4741_;
v___y_4776_ = v_a_4742_;
v___y_4777_ = v_a_4743_;
goto v___jp_4765_;
}
else
{
lean_object* v___y_4905_; uint8_t v___y_4906_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4905_ = _res.v0;
v___y_4906_ = _res.v1;
}
if (v___y_4906_ == 0)
{
lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4910_; 
lean_dec(v___y_4905_);
v___x_4907_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8);
v___x_4908_ = l_Nat_reprFast(v_val_4887_);
if (v_isShared_4898_ == 0)
{
lean_ctor_set_tag(v___x_4897_, 3);
lean_ctor_set(v___x_4897_, 0, v___x_4908_);
v___x_4910_ = v___x_4897_;
goto v_reusejp_4909_;
}
else
{
lean_object* v_reuseFailAlloc_4921_; 
v_reuseFailAlloc_4921_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4921_, 0, v___x_4908_);
v___x_4910_ = v_reuseFailAlloc_4921_;
goto v_reusejp_4909_;
}
v_reusejp_4909_:
{
lean_object* v___x_4912_; 
if (v_isShared_4890_ == 0)
{
lean_ctor_set_tag(v___x_4889_, 0);
lean_ctor_set(v___x_4889_, 0, v___x_4910_);
v___x_4912_ = v___x_4889_;
goto v_reusejp_4911_;
}
else
{
lean_object* v_reuseFailAlloc_4920_; 
v_reuseFailAlloc_4920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4920_, 0, v___x_4910_);
v___x_4912_ = v_reuseFailAlloc_4920_;
goto v_reusejp_4911_;
}
v_reusejp_4911_:
{
lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___y_4918_; uint8_t v___y_4919_; 
v___x_4913_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4913_, 0, v___x_4907_);
lean_ctor_set(v___x_4913_, 1, v___x_4912_);
v___x_4914_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_4915_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4915_, 0, v___x_4913_);
lean_ctor_set(v___x_4915_, 1, v___x_4914_);
lean_inc_ref(v_e_4732_);
v___x_4916_ = l_Lean_MessageData_ofExpr(v_e_4732_);
v___x_4917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4917_, 0, v___x_4915_);
lean_ctor_set(v___x_4917_, 1, v___x_4916_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v___x_4902_, v___x_4917_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4918_ = _res.v0;
v___y_4919_ = _res.v1;
}
if (v___y_4919_ == 0)
{
lean_dec(v___y_4918_);
v___y_4766_ = v___f_4901_;
v___y_4767_ = v_val_4887_;
v___y_4768_ = v_a_4734_;
v___y_4769_ = v_a_4735_;
v___y_4770_ = v_a_4736_;
v___y_4771_ = v_a_4737_;
v___y_4772_ = v_a_4738_;
v___y_4773_ = v_a_4739_;
v___y_4774_ = v_a_4740_;
v___y_4775_ = v_a_4741_;
v___y_4776_ = v_a_4742_;
v___y_4777_ = v_a_4743_;
goto v___jp_4765_;
}
else
{
lean_dec_ref(v___f_4901_);
lean_dec(v_val_4887_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4918_, v___y_4919_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___f_4901_);
lean_del_object(v___x_4897_);
lean_del_object(v___x_4889_);
lean_dec(v_val_4887_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4905_, v___y_4906_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4923_; uint8_t v_tag_4924_; 
lean_dec(v___y_4891_);
lean_del_object(v___x_4889_);
lean_dec(v_val_4887_);
lean_dec_ref(v_e_4732_);
v___x_4923_ = lean_box(0);
v_tag_4924_ = 0;
struct lean_results_1 _res = {v___x_4923_, v_tag_4924_};
return _res;
}
}
else
{
uint8_t v_tag_4925_; 
lean_del_object(v___x_4889_);
lean_dec(v_val_4887_);
lean_dec_ref(v_e_4732_);
v_tag_4925_ = 1;
struct lean_results_1 _res = {v___y_4891_, v_tag_4925_};
return _res;
}
}
}
else
{
lean_object* v___y_4927_; uint8_t v___y_4928_; 
lean_dec(v___y_4885_);
lean_inc(v_val_4839_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(v_val_4839_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4927_ = _res.v0;
v___y_4928_ = _res.v1;
}
if (v___y_4928_ == 0)
{
if (lean_obj_tag(v___y_4927_) == 1)
{
lean_object* v_val_4929_; lean_object* v___x_4931_; uint8_t v_isShared_4932_; uint8_t v_isSharedCheck_4968_; 
lean_dec(v_val_4839_);
v_val_4929_ = lean_ctor_get(v___y_4927_, 0);
v_isSharedCheck_4968_ = !lean_is_exclusive(v___y_4927_);
if (v_isSharedCheck_4968_ == 0)
{
v___x_4931_ = v___y_4927_;
v_isShared_4932_ = v_isSharedCheck_4968_;
goto v_resetjp_4930_;
}
else
{
lean_inc(v_val_4929_);
lean_dec(v___y_4927_);
v___x_4931_ = lean_box(0);
v_isShared_4932_ = v_isSharedCheck_4968_;
goto v_resetjp_4930_;
}
v_resetjp_4930_:
{
lean_object* v___y_4933_; uint8_t v___y_4934_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_ncreify_x3f(v_e_4732_, v_ring_4829_, v_val_4929_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4933_ = _res.v0;
v___y_4934_ = _res.v1;
}
if (v___y_4934_ == 0)
{
if (lean_obj_tag(v___y_4933_) == 1)
{
lean_object* v_toCold_4935_; lean_object* v_options_4936_; lean_object* v_val_4937_; lean_object* v___x_4939_; uint8_t v_isShared_4940_; uint8_t v_isSharedCheck_4964_; 
v_toCold_4935_ = lean_ctor_get(v_a_4742_, 0);
v_options_4936_ = lean_ctor_get(v_toCold_4935_, 2);
v_val_4937_ = lean_ctor_get(v___y_4933_, 0);
v_isSharedCheck_4964_ = !lean_is_exclusive(v___y_4933_);
if (v_isSharedCheck_4964_ == 0)
{
v___x_4939_ = v___y_4933_;
v_isShared_4940_ = v_isSharedCheck_4964_;
goto v_resetjp_4938_;
}
else
{
lean_inc(v_val_4937_);
lean_dec(v___y_4933_);
v___x_4939_ = lean_box(0);
v_isShared_4940_ = v_isSharedCheck_4964_;
goto v_resetjp_4938_;
}
v_resetjp_4938_:
{
lean_object* v_inheritedTraceOptions_4941_; uint8_t v_hasTrace_4942_; lean_object* v___f_4943_; 
v_inheritedTraceOptions_4941_ = lean_ctor_get(v_toCold_4935_, 11);
v_hasTrace_4942_ = lean_ctor_get_uint8(v_options_4936_, sizeof(void*)*1);
lean_inc_ref(v_e_4732_);
v___f_4943_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2), 3, 2);
lean_closure_set(v___f_4943_, 0, v_e_4732_);
lean_closure_set(v___f_4943_, 1, v_val_4937_);
if (v_hasTrace_4942_ == 0)
{
lean_del_object(v___x_4939_);
lean_del_object(v___x_4931_);
v___y_4808_ = v___f_4943_;
v___y_4809_ = v_val_4929_;
v___y_4810_ = v_a_4734_;
v___y_4811_ = v_a_4735_;
v___y_4812_ = v_a_4736_;
v___y_4813_ = v_a_4737_;
v___y_4814_ = v_a_4738_;
v___y_4815_ = v_a_4739_;
v___y_4816_ = v_a_4740_;
v___y_4817_ = v_a_4741_;
v___y_4818_ = v_a_4742_;
v___y_4819_ = v_a_4743_;
goto v___jp_4807_;
}
else
{
lean_object* v___x_4944_; lean_object* v___x_4945_; uint8_t v___x_4946_; 
v___x_4944_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_4945_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_4946_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4941_, v_options_4936_, v___x_4945_);
if (v___x_4946_ == 0)
{
lean_del_object(v___x_4939_);
lean_del_object(v___x_4931_);
v___y_4808_ = v___f_4943_;
v___y_4809_ = v_val_4929_;
v___y_4810_ = v_a_4734_;
v___y_4811_ = v_a_4735_;
v___y_4812_ = v_a_4736_;
v___y_4813_ = v_a_4737_;
v___y_4814_ = v_a_4738_;
v___y_4815_ = v_a_4739_;
v___y_4816_ = v_a_4740_;
v___y_4817_ = v_a_4741_;
v___y_4818_ = v_a_4742_;
v___y_4819_ = v_a_4743_;
goto v___jp_4807_;
}
else
{
lean_object* v___y_4947_; uint8_t v___y_4948_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4947_ = _res.v0;
v___y_4948_ = _res.v1;
}
if (v___y_4948_ == 0)
{
lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4952_; 
lean_dec(v___y_4947_);
v___x_4949_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10);
v___x_4950_ = l_Nat_reprFast(v_val_4929_);
if (v_isShared_4940_ == 0)
{
lean_ctor_set_tag(v___x_4939_, 3);
lean_ctor_set(v___x_4939_, 0, v___x_4950_);
v___x_4952_ = v___x_4939_;
goto v_reusejp_4951_;
}
else
{
lean_object* v_reuseFailAlloc_4963_; 
v_reuseFailAlloc_4963_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4963_, 0, v___x_4950_);
v___x_4952_ = v_reuseFailAlloc_4963_;
goto v_reusejp_4951_;
}
v_reusejp_4951_:
{
lean_object* v___x_4954_; 
if (v_isShared_4932_ == 0)
{
lean_ctor_set_tag(v___x_4931_, 0);
lean_ctor_set(v___x_4931_, 0, v___x_4952_);
v___x_4954_ = v___x_4931_;
goto v_reusejp_4953_;
}
else
{
lean_object* v_reuseFailAlloc_4962_; 
v_reuseFailAlloc_4962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4962_, 0, v___x_4952_);
v___x_4954_ = v_reuseFailAlloc_4962_;
goto v_reusejp_4953_;
}
v_reusejp_4953_:
{
lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___y_4960_; uint8_t v___y_4961_; 
v___x_4955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4949_);
lean_ctor_set(v___x_4955_, 1, v___x_4954_);
v___x_4956_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_4957_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4957_, 0, v___x_4955_);
lean_ctor_set(v___x_4957_, 1, v___x_4956_);
lean_inc_ref(v_e_4732_);
v___x_4958_ = l_Lean_MessageData_ofExpr(v_e_4732_);
v___x_4959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4959_, 0, v___x_4957_);
lean_ctor_set(v___x_4959_, 1, v___x_4958_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v___x_4944_, v___x_4959_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4960_ = _res.v0;
v___y_4961_ = _res.v1;
}
if (v___y_4961_ == 0)
{
lean_dec(v___y_4960_);
v___y_4808_ = v___f_4943_;
v___y_4809_ = v_val_4929_;
v___y_4810_ = v_a_4734_;
v___y_4811_ = v_a_4735_;
v___y_4812_ = v_a_4736_;
v___y_4813_ = v_a_4737_;
v___y_4814_ = v_a_4738_;
v___y_4815_ = v_a_4739_;
v___y_4816_ = v_a_4740_;
v___y_4817_ = v_a_4741_;
v___y_4818_ = v_a_4742_;
v___y_4819_ = v_a_4743_;
goto v___jp_4807_;
}
else
{
lean_dec_ref(v___f_4943_);
lean_dec(v_val_4929_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4960_, v___y_4961_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___f_4943_);
lean_del_object(v___x_4939_);
lean_del_object(v___x_4931_);
lean_dec(v_val_4929_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4947_, v___y_4948_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4965_; uint8_t v_tag_4966_; 
lean_dec(v___y_4933_);
lean_del_object(v___x_4931_);
lean_dec(v_val_4929_);
lean_dec_ref(v_e_4732_);
v___x_4965_ = lean_box(0);
v_tag_4966_ = 0;
struct lean_results_1 _res = {v___x_4965_, v_tag_4966_};
return _res;
}
}
else
{
uint8_t v_tag_4967_; 
lean_del_object(v___x_4931_);
lean_dec(v_val_4929_);
lean_dec_ref(v_e_4732_);
v_tag_4967_ = 1;
struct lean_results_1 _res = {v___y_4933_, v_tag_4967_};
return _res;
}
}
}
else
{
lean_object* v___y_4969_; uint8_t v___y_4970_; 
lean_dec(v___y_4927_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg(v_val_4839_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4969_ = _res.v0;
v___y_4970_ = _res.v1;
}
if (v___y_4970_ == 0)
{
if (lean_obj_tag(v___y_4969_) == 1)
{
lean_object* v_val_4971_; lean_object* v___x_4973_; uint8_t v_isShared_4974_; uint8_t v_isSharedCheck_5010_; 
v_val_4971_ = lean_ctor_get(v___y_4969_, 0);
v_isSharedCheck_5010_ = !lean_is_exclusive(v___y_4969_);
if (v_isSharedCheck_5010_ == 0)
{
v___x_4973_ = v___y_4969_;
v_isShared_4974_ = v_isSharedCheck_5010_;
goto v_resetjp_4972_;
}
else
{
lean_inc(v_val_4971_);
lean_dec(v___y_4969_);
v___x_4973_ = lean_box(0);
v_isShared_4974_ = v_isSharedCheck_5010_;
goto v_resetjp_4972_;
}
v_resetjp_4972_:
{
lean_object* v___y_4975_; uint8_t v___y_4976_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_ncsreify_x3f(v_e_4732_, v_val_4971_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4975_ = _res.v0;
v___y_4976_ = _res.v1;
}
if (v___y_4976_ == 0)
{
if (lean_obj_tag(v___y_4975_) == 1)
{
lean_object* v_toCold_4977_; lean_object* v_options_4978_; lean_object* v_val_4979_; lean_object* v___x_4981_; uint8_t v_isShared_4982_; uint8_t v_isSharedCheck_5006_; 
v_toCold_4977_ = lean_ctor_get(v_a_4742_, 0);
v_options_4978_ = lean_ctor_get(v_toCold_4977_, 2);
v_val_4979_ = lean_ctor_get(v___y_4975_, 0);
v_isSharedCheck_5006_ = !lean_is_exclusive(v___y_4975_);
if (v_isSharedCheck_5006_ == 0)
{
v___x_4981_ = v___y_4975_;
v_isShared_4982_ = v_isSharedCheck_5006_;
goto v_resetjp_4980_;
}
else
{
lean_inc(v_val_4979_);
lean_dec(v___y_4975_);
v___x_4981_ = lean_box(0);
v_isShared_4982_ = v_isSharedCheck_5006_;
goto v_resetjp_4980_;
}
v_resetjp_4980_:
{
lean_object* v_inheritedTraceOptions_4983_; uint8_t v_hasTrace_4984_; lean_object* v___f_4985_; 
v_inheritedTraceOptions_4983_ = lean_ctor_get(v_toCold_4977_, 11);
v_hasTrace_4984_ = lean_ctor_get_uint8(v_options_4978_, sizeof(void*)*1);
lean_inc_ref(v_e_4732_);
v___f_4985_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1), 3, 2);
lean_closure_set(v___f_4985_, 0, v_e_4732_);
lean_closure_set(v___f_4985_, 1, v_val_4979_);
if (v_hasTrace_4984_ == 0)
{
lean_del_object(v___x_4981_);
lean_del_object(v___x_4973_);
v___y_4746_ = v___f_4985_;
v___y_4747_ = v_val_4971_;
v___y_4748_ = v_a_4734_;
v___y_4749_ = v_a_4735_;
v___y_4750_ = v_a_4736_;
v___y_4751_ = v_a_4737_;
v___y_4752_ = v_a_4738_;
v___y_4753_ = v_a_4739_;
v___y_4754_ = v_a_4740_;
v___y_4755_ = v_a_4741_;
v___y_4756_ = v_a_4742_;
v___y_4757_ = v_a_4743_;
goto v___jp_4745_;
}
else
{
lean_object* v___x_4986_; lean_object* v___x_4987_; uint8_t v___x_4988_; 
v___x_4986_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_4987_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_4988_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4983_, v_options_4978_, v___x_4987_);
if (v___x_4988_ == 0)
{
lean_del_object(v___x_4981_);
lean_del_object(v___x_4973_);
v___y_4746_ = v___f_4985_;
v___y_4747_ = v_val_4971_;
v___y_4748_ = v_a_4734_;
v___y_4749_ = v_a_4735_;
v___y_4750_ = v_a_4736_;
v___y_4751_ = v_a_4737_;
v___y_4752_ = v_a_4738_;
v___y_4753_ = v_a_4739_;
v___y_4754_ = v_a_4740_;
v___y_4755_ = v_a_4741_;
v___y_4756_ = v_a_4742_;
v___y_4757_ = v_a_4743_;
goto v___jp_4745_;
}
else
{
lean_object* v___y_4989_; uint8_t v___y_4990_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_4989_ = _res.v0;
v___y_4990_ = _res.v1;
}
if (v___y_4990_ == 0)
{
lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4994_; 
lean_dec(v___y_4989_);
v___x_4991_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12);
v___x_4992_ = l_Nat_reprFast(v_val_4971_);
if (v_isShared_4982_ == 0)
{
lean_ctor_set_tag(v___x_4981_, 3);
lean_ctor_set(v___x_4981_, 0, v___x_4992_);
v___x_4994_ = v___x_4981_;
goto v_reusejp_4993_;
}
else
{
lean_object* v_reuseFailAlloc_5005_; 
v_reuseFailAlloc_5005_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5005_, 0, v___x_4992_);
v___x_4994_ = v_reuseFailAlloc_5005_;
goto v_reusejp_4993_;
}
v_reusejp_4993_:
{
lean_object* v___x_4996_; 
if (v_isShared_4974_ == 0)
{
lean_ctor_set_tag(v___x_4973_, 0);
lean_ctor_set(v___x_4973_, 0, v___x_4994_);
v___x_4996_ = v___x_4973_;
goto v_reusejp_4995_;
}
else
{
lean_object* v_reuseFailAlloc_5004_; 
v_reuseFailAlloc_5004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5004_, 0, v___x_4994_);
v___x_4996_ = v_reuseFailAlloc_5004_;
goto v_reusejp_4995_;
}
v_reusejp_4995_:
{
lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___y_5002_; uint8_t v___y_5003_; 
v___x_4997_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4997_, 0, v___x_4991_);
lean_ctor_set(v___x_4997_, 1, v___x_4996_);
v___x_4998_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_4999_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4999_, 0, v___x_4997_);
lean_ctor_set(v___x_4999_, 1, v___x_4998_);
lean_inc_ref(v_e_4732_);
v___x_5000_ = l_Lean_MessageData_ofExpr(v_e_4732_);
v___x_5001_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5001_, 0, v___x_4999_);
lean_ctor_set(v___x_5001_, 1, v___x_5000_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v___x_4986_, v___x_5001_, v_a_4740_, v_a_4741_, v_a_4742_, v_a_4743_);
v___y_5002_ = _res.v0;
v___y_5003_ = _res.v1;
}
if (v___y_5003_ == 0)
{
lean_dec(v___y_5002_);
v___y_4746_ = v___f_4985_;
v___y_4747_ = v_val_4971_;
v___y_4748_ = v_a_4734_;
v___y_4749_ = v_a_4735_;
v___y_4750_ = v_a_4736_;
v___y_4751_ = v_a_4737_;
v___y_4752_ = v_a_4738_;
v___y_4753_ = v_a_4739_;
v___y_4754_ = v_a_4740_;
v___y_4755_ = v_a_4741_;
v___y_4756_ = v_a_4742_;
v___y_4757_ = v_a_4743_;
goto v___jp_4745_;
}
else
{
lean_dec_ref(v___f_4985_);
lean_dec(v_val_4971_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_5002_, v___y_5003_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___f_4985_);
lean_del_object(v___x_4981_);
lean_del_object(v___x_4973_);
lean_dec(v_val_4971_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4989_, v___y_4990_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_5007_; uint8_t v_tag_5008_; 
lean_dec(v___y_4975_);
lean_del_object(v___x_4973_);
lean_dec(v_val_4971_);
lean_dec_ref(v_e_4732_);
v___x_5007_ = lean_box(0);
v_tag_5008_ = 0;
struct lean_results_1 _res = {v___x_5007_, v_tag_5008_};
return _res;
}
}
else
{
uint8_t v_tag_5009_; 
lean_del_object(v___x_4973_);
lean_dec(v_val_4971_);
lean_dec_ref(v_e_4732_);
v_tag_5009_ = 1;
struct lean_results_1 _res = {v___y_4975_, v_tag_5009_};
return _res;
}
}
}
else
{
lean_object* v___x_5011_; uint8_t v_tag_5012_; 
lean_dec(v___y_4969_);
lean_dec_ref(v_e_4732_);
v___x_5011_ = lean_box(0);
v_tag_5012_ = 0;
struct lean_results_1 _res = {v___x_5011_, v_tag_5012_};
return _res;
}
}
else
{
uint8_t v_tag_5013_; 
lean_dec_ref(v_e_4732_);
v_tag_5013_ = 1;
struct lean_results_1 _res = {v___y_4969_, v_tag_5013_};
return _res;
}
}
}
else
{
uint8_t v_tag_5014_; 
lean_dec(v_val_4839_);
lean_dec_ref(v_e_4732_);
v_tag_5014_ = 1;
struct lean_results_1 _res = {v___y_4927_, v_tag_5014_};
return _res;
}
}
}
else
{
uint8_t v_tag_5015_; 
lean_dec(v_val_4839_);
lean_dec_ref(v_e_4732_);
v_tag_5015_ = 1;
struct lean_results_1 _res = {v___y_4885_, v_tag_5015_};
return _res;
}
}
}
else
{
uint8_t v_tag_5016_; 
lean_dec(v_val_4839_);
lean_dec_ref(v_e_4732_);
v_tag_5016_ = 1;
struct lean_results_1 _res = {v___y_4842_, v_tag_5016_};
return _res;
}
}
}
else
{
lean_object* v___x_5028_; uint8_t v_tag_5029_; 
lean_dec(v___x_4838_);
lean_dec_ref(v_e_4732_);
v___x_5028_ = lean_box(0);
v_tag_5029_ = 0;
struct lean_results_1 _res = {v___x_5028_, v_tag_5029_};
return _res;
}
}
else
{
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4836_, v___y_4837_};
return _res;
}
}
else
{
lean_object* v___x_5030_; uint8_t v_tag_5031_; 
lean_dec_ref(v_e_4732_);
v___x_5030_ = lean_box(0);
v_tag_5031_ = 0;
struct lean_results_1 _res = {v___x_5030_, v_tag_5031_};
return _res;
}
}
else
{
uint8_t v_tag_5032_; 
lean_dec_ref(v_e_4732_);
v_tag_5032_ = 1;
struct lean_results_1 _res = {v___y_4833_, v_tag_5032_};
return _res;
}
}
else
{
lean_object* v___x_5033_; uint8_t v_tag_5034_; 
lean_dec_ref(v_e_4732_);
v___x_5033_ = lean_box(0);
v_tag_5034_ = 0;
struct lean_results_1 _res = {v___x_5033_, v_tag_5034_};
return _res;
}
}
}
else
{
uint8_t v_tag_5035_; 
lean_dec_ref(v_e_4732_);
v_tag_5035_ = 1;
struct lean_results_1 _res = {v___y_4827_, v_tag_5035_};
return _res;
}
v___jp_4745_:
{
lean_object* v___y_4758_; uint8_t v___y_4759_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(v_e_4732_, v___y_4747_, v___y_4748_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_);
v___y_4758_ = _res.v0;
v___y_4759_ = _res.v1;
}
if (v___y_4759_ == 0)
{
lean_object* v___x_4760_; lean_object* v___y_4761_; uint8_t v___y_4762_; 
lean_dec(v___y_4758_);
v___x_4760_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_4760_, v_e_4732_, v___y_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_, v___y_4753_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_);
v___y_4761_ = _res.v0;
v___y_4762_ = _res.v1;
}
if (v___y_4762_ == 0)
{
lean_object* v___y_4763_; uint8_t v___y_4764_; 
lean_dec(v___y_4761_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(v___y_4746_, v___y_4747_, v___y_4748_);
v___y_4763_ = _res.v0;
v___y_4764_ = _res.v1;
}
lean_dec(v___y_4747_);
struct lean_results_1 _res = {v___y_4763_, v___y_4764_};
return _res;
}
else
{
lean_dec(v___y_4747_);
lean_dec_ref(v___y_4746_);
struct lean_results_1 _res = {v___y_4761_, v___y_4762_};
return _res;
}
}
else
{
lean_dec(v___y_4747_);
lean_dec_ref(v___y_4746_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4758_, v___y_4759_};
return _res;
}
}
v___jp_4765_:
{
lean_object* v___y_4778_; uint8_t v___y_4779_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermSemiringId___redArg(v_e_4732_, v___y_4767_, v___y_4768_, v___y_4772_, v___y_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_);
v___y_4778_ = _res.v0;
v___y_4779_ = _res.v1;
}
if (v___y_4779_ == 0)
{
lean_object* v___x_4780_; lean_object* v___y_4781_; uint8_t v___y_4782_; 
lean_dec(v___y_4778_);
v___x_4780_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_4780_, v_e_4732_, v___y_4768_, v___y_4769_, v___y_4770_, v___y_4771_, v___y_4772_, v___y_4773_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_);
v___y_4781_ = _res.v0;
v___y_4782_ = _res.v1;
}
if (v___y_4782_ == 0)
{
lean_object* v___y_4783_; uint8_t v___y_4784_; 
lean_dec(v___y_4781_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___redArg(v___y_4766_, v___y_4767_, v___y_4768_);
v___y_4783_ = _res.v0;
v___y_4784_ = _res.v1;
}
lean_dec(v___y_4767_);
struct lean_results_1 _res = {v___y_4783_, v___y_4784_};
return _res;
}
else
{
lean_dec(v___y_4767_);
lean_dec_ref(v___y_4766_);
struct lean_results_1 _res = {v___y_4781_, v___y_4782_};
return _res;
}
}
else
{
lean_dec(v___y_4767_);
lean_dec_ref(v___y_4766_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4778_, v___y_4779_};
return _res;
}
}
v___jp_4785_:
{
lean_object* v___y_4798_; uint8_t v___y_4799_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_4732_, v___y_4787_, v___y_4788_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_, v___y_4796_, v___y_4797_);
v___y_4798_ = _res.v0;
v___y_4799_ = _res.v1;
}
if (v___y_4799_ == 0)
{
lean_object* v___x_4800_; lean_object* v___y_4801_; uint8_t v___y_4802_; 
lean_dec(v___y_4798_);
v___x_4800_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_4800_, v_e_4732_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_, v___y_4796_, v___y_4797_);
v___y_4801_ = _res.v0;
v___y_4802_ = _res.v1;
}
if (v___y_4802_ == 0)
{
lean_object* v___y_4803_; uint8_t v___y_4804_; 
lean_dec(v___y_4801_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___y_4786_, v___y_4787_, v___y_4788_);
v___y_4803_ = _res.v0;
v___y_4804_ = _res.v1;
}
if (v___y_4804_ == 0)
{
lean_object* v___y_4805_; uint8_t v___y_4806_; 
lean_dec(v___y_4803_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_, v___y_4796_, v___y_4797_);
v___y_4805_ = _res.v0;
v___y_4806_ = _res.v1;
}
lean_dec_ref(v___y_4787_);
struct lean_results_1 _res = {v___y_4805_, v___y_4806_};
return _res;
}
else
{
lean_dec_ref(v___y_4787_);
struct lean_results_1 _res = {v___y_4803_, v___y_4804_};
return _res;
}
}
else
{
lean_dec_ref(v___y_4787_);
lean_dec_ref(v___y_4786_);
struct lean_results_1 _res = {v___y_4801_, v___y_4802_};
return _res;
}
}
else
{
lean_dec_ref(v___y_4787_);
lean_dec_ref(v___y_4786_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4798_, v___y_4799_};
return _res;
}
}
v___jp_4807_:
{
lean_object* v___y_4820_; uint8_t v___y_4821_; 
lean_inc_ref(v_e_4732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommRingId___redArg(v_e_4732_, v___y_4809_, v___y_4810_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_);
v___y_4820_ = _res.v0;
v___y_4821_ = _res.v1;
}
if (v___y_4821_ == 0)
{
lean_object* v___x_4822_; lean_object* v___y_4823_; uint8_t v___y_4824_; 
lean_dec(v___y_4820_);
v___x_4822_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_4822_, v_e_4732_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_);
v___y_4823_ = _res.v0;
v___y_4824_ = _res.v1;
}
if (v___y_4824_ == 0)
{
lean_object* v___y_4825_; uint8_t v___y_4826_; 
lean_dec(v___y_4823_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___y_4808_, v___y_4809_, v___y_4810_);
v___y_4825_ = _res.v0;
v___y_4826_ = _res.v1;
}
lean_dec(v___y_4809_);
struct lean_results_1 _res = {v___y_4825_, v___y_4826_};
return _res;
}
else
{
lean_dec(v___y_4809_);
lean_dec_ref(v___y_4808_);
struct lean_results_1 _res = {v___y_4823_, v___y_4824_};
return _res;
}
}
else
{
lean_dec(v___y_4809_);
lean_dec_ref(v___y_4808_);
lean_dec_ref(v_e_4732_);
struct lean_results_1 _res = {v___y_4820_, v___y_4821_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed(lean_object* v_e_5036_, lean_object* v_parent_x3f_5037_, lean_object* v_a_5038_, lean_object* v_a_5039_, lean_object* v_a_5040_, lean_object* v_a_5041_, lean_object* v_a_5042_, lean_object* v_a_5043_, lean_object* v_a_5044_, lean_object* v_a_5045_, lean_object* v_a_5046_, lean_object* v_a_5047_, lean_object* v_a_5048_){
_start:
{
lean_object* v_res_5049_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_internalize(v_e_5036_, v_parent_x3f_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_, v_a_5045_, v_a_5046_, v_a_5047_);
v_res_5049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5049_, 0, _res.v0);
}
lean_dec(v_a_5047_);
lean_dec_ref(v_a_5046_);
lean_dec(v_a_5045_);
lean_dec_ref(v_a_5044_);
lean_dec(v_a_5043_);
lean_dec_ref(v_a_5042_);
lean_dec(v_a_5041_);
lean_dec_ref(v_a_5040_);
lean_dec(v_a_5039_);
lean_dec(v_a_5038_);
lean_dec(v_parent_x3f_5037_);
return v_res_5049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(lean_object* v_cls_5050_, lean_object* v_msg_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_, lean_object* v___y_5056_, lean_object* v___y_5057_, lean_object* v___y_5058_, lean_object* v___y_5059_, lean_object* v___y_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v_cls_5050_, v_msg_5051_, v___y_5059_, v___y_5060_, v___y_5061_, v___y_5062_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___boxed(lean_object* v_cls_5066_, lean_object* v_msg_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_, lean_object* v___y_5075_, lean_object* v___y_5076_, lean_object* v___y_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_){
_start:
{
lean_object* v_res_5080_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(v_cls_5066_, v_msg_5067_, v___y_5068_, v___y_5069_, v___y_5070_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_, v___y_5075_, v___y_5076_, v___y_5077_, v___y_5078_);
v_res_5080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5080_, 0, _res.v0);
}
lean_dec(v___y_5078_);
lean_dec_ref(v___y_5077_);
lean_dec(v___y_5076_);
lean_dec_ref(v___y_5075_);
lean_dec(v___y_5074_);
lean_dec_ref(v___y_5073_);
lean_dec(v___y_5072_);
lean_dec_ref(v___y_5071_);
lean_dec(v___y_5070_);
lean_dec(v___y_5069_);
lean_dec(v___y_5068_);
return v_res_5080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(lean_object* v_cls_5081_, lean_object* v_msg_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_, lean_object* v___y_5092_, lean_object* v___y_5093_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v_cls_5081_, v_msg_5082_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___boxed(lean_object* v_cls_5097_, lean_object* v_msg_5098_, lean_object* v___y_5099_, lean_object* v___y_5100_, lean_object* v___y_5101_, lean_object* v___y_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_, lean_object* v___y_5105_, lean_object* v___y_5106_, lean_object* v___y_5107_, lean_object* v___y_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_){
_start:
{
lean_object* v_res_5111_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(v_cls_5097_, v_msg_5098_, v___y_5099_, v___y_5100_, v___y_5101_, v___y_5102_, v___y_5103_, v___y_5104_, v___y_5105_, v___y_5106_, v___y_5107_, v___y_5108_, v___y_5109_);
v_res_5111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5111_, 0, _res.v0);
}
lean_dec(v___y_5109_);
lean_dec_ref(v___y_5108_);
lean_dec(v___y_5107_);
lean_dec_ref(v___y_5106_);
lean_dec(v___y_5105_);
lean_dec_ref(v___y_5104_);
lean_dec(v___y_5103_);
lean_dec_ref(v___y_5102_);
lean_dec(v___y_5101_);
lean_dec(v___y_5100_);
lean_dec(v___y_5099_);
return v_res_5111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(lean_object* v_cls_5112_, lean_object* v_msg_5113_, lean_object* v___y_5114_, lean_object* v___y_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_, lean_object* v___y_5119_, lean_object* v___y_5120_, lean_object* v___y_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v_cls_5112_, v_msg_5113_, v___y_5121_, v___y_5122_, v___y_5123_, v___y_5124_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___boxed(lean_object* v_cls_5128_, lean_object* v_msg_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_, lean_object* v___y_5141_){
_start:
{
lean_object* v_res_5142_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(v_cls_5128_, v_msg_5129_, v___y_5130_, v___y_5131_, v___y_5132_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_);
v_res_5142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5142_, 0, _res.v0);
}
lean_dec(v___y_5140_);
lean_dec_ref(v___y_5139_);
lean_dec(v___y_5138_);
lean_dec_ref(v___y_5137_);
lean_dec(v___y_5136_);
lean_dec_ref(v___y_5135_);
lean_dec(v___y_5134_);
lean_dec_ref(v___y_5133_);
lean_dec(v___y_5132_);
lean_dec(v___y_5131_);
lean_dec(v___y_5130_);
return v_res_5142_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Classify(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Classify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Classify(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Classify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize(builtin);
}
#ifdef __cplusplus
}
#endif
