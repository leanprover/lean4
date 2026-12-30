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
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushNewFactCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_hasChar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCharInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_ringExt;
lean_object* l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermSemiringId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommRingId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_sreify_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_ncreify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_ncsreify_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to find instance"};
static const lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(84, 97, 73, 37, 143, 22, 233, 204)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___boxed(lean_object**);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msgData_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v___x_190_; lean_object* v_env_191_; uint8_t v___x_192_; lean_object* v_env_193_; lean_object* v___x_194_; lean_object* v_toCold_195_; lean_object* v_mctx_196_; lean_object* v_lctx_197_; lean_object* v_options_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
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
v___x_201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msgData_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msgData_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_msg_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_ref_215_; lean_object* v___x_216_; lean_object* v_a_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_225_; 
v_ref_215_ = lean_ctor_get(v___y_212_, 2);
v___x_216_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v_a_217_ = lean_ctor_get(v___x_216_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v___x_216_);
if (v_isSharedCheck_225_ == 0)
{
v___x_219_ = v___x_216_;
v_isShared_220_ = v_isSharedCheck_225_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_a_217_);
lean_dec(v___x_216_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_225_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v___x_221_; lean_object* v___x_223_; 
lean_inc(v_ref_215_);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v_ref_215_);
lean_ctor_set(v___x_221_, 1, v_a_217_);
if (v_isShared_220_ == 0)
{
lean_ctor_set_tag(v___x_219_, 1);
lean_ctor_set(v___x_219_, 0, v___x_221_);
v___x_223_ = v___x_219_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_221_);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msg_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_msg_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
lean_dec(v___y_230_);
lean_dec_ref(v___y_229_);
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
return v_res_232_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0));
v___x_235_ = l_Lean_stringToMessageData(v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_type_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v___x_249_; 
lean_inc_ref(v_type_236_);
v___x_249_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_236_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
if (lean_ptr_tag(v___x_249_) == 0)
{
lean_object* v_a_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_262_; 
v_a_250_ = lean_ctor_get(v___x_249_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_249_);
if (v_isSharedCheck_262_ == 0)
{
v___x_252_ = v___x_249_;
v_isShared_253_ = v_isSharedCheck_262_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_a_250_);
lean_dec(v___x_249_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_262_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
if (lean_obj_tag(v_a_250_) == 1)
{
lean_object* v_val_254_; lean_object* v___x_256_; 
lean_dec_ref(v_type_236_);
v_val_254_ = lean_ctor_get(v_a_250_, 0);
lean_inc(v_val_254_);
lean_dec_ref_known(v_a_250_, 1);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 0, v_val_254_);
v___x_256_ = v___x_252_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_val_254_);
v___x_256_ = v_reuseFailAlloc_257_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
return v___x_256_;
}
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
lean_del_object(v___x_252_);
lean_dec(v_a_250_);
v___x_258_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1);
v___x_259_ = l_Lean_indentExpr(v_type_236_);
v___x_260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_258_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___x_261_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v___x_260_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
return v___x_261_;
}
}
}
else
{
lean_object* v_a_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_270_; 
lean_dec_ref(v_type_236_);
v_a_263_ = lean_ctor_get(v___x_249_, 0);
v_isSharedCheck_270_ = !lean_is_exclusive(v___x_249_);
if (v_isSharedCheck_270_ == 0)
{
v___x_265_ = v___x_249_;
v_isShared_266_ = v_isSharedCheck_270_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_a_263_);
lean_dec(v___x_249_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_270_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_268_; 
if (v_isShared_266_ == 0)
{
v___x_268_ = v___x_265_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_a_263_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
return v___x_268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_type_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v_type_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec(v___y_274_);
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(lean_object* v_type_285_, lean_object* v_u_286_, lean_object* v_instDeclName_287_, lean_object* v_declName_288_, lean_object* v_expectedInst_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_302_ = lean_box(0);
v___x_303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_303_, 0, v_u_286_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
lean_inc_ref(v___x_303_);
v___x_304_ = l_Lean_mkConst(v_instDeclName_287_, v___x_303_);
lean_inc_ref(v_type_285_);
v___x_305_ = l_Lean_Expr_app___override(v___x_304_, v_type_285_);
v___x_306_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v___x_305_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
if (lean_ptr_tag(v___x_306_) == 0)
{
lean_object* v_a_307_; lean_object* v___x_308_; 
v_a_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc_n(v_a_307_, 2);
lean_dec_ref_known(v___x_306_, 1);
lean_inc(v_declName_288_);
v___x_308_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_288_, v_a_307_, v_expectedInst_289_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
if (lean_ptr_tag(v___x_308_) == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
lean_dec_ref_known(v___x_308_, 1);
v___x_309_ = l_Lean_mkConst(v_declName_288_, v___x_303_);
v___x_310_ = l_Lean_mkAppB(v___x_309_, v_type_285_, v_a_307_);
v___x_311_ = l_Lean_Meta_Sym_canon(v___x_310_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
if (lean_ptr_tag(v___x_311_) == 0)
{
lean_object* v_a_312_; lean_object* v___x_313_; 
v_a_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_312_);
lean_dec_ref_known(v___x_311_, 1);
v___x_313_ = l_Lean_Meta_Sym_shareCommon(v_a_312_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
return v___x_313_;
}
else
{
return v___x_311_;
}
}
else
{
lean_object* v_a_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_321_; 
lean_dec(v_a_307_);
lean_dec_ref_known(v___x_303_, 2);
lean_dec(v_declName_288_);
lean_dec_ref(v_type_285_);
v_a_314_ = lean_ctor_get(v___x_308_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_321_ == 0)
{
v___x_316_ = v___x_308_;
v_isShared_317_ = v_isSharedCheck_321_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_a_314_);
lean_dec(v___x_308_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_321_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_319_; 
if (v_isShared_317_ == 0)
{
v___x_319_ = v___x_316_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_a_314_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_303_, 2);
lean_dec_ref(v_expectedInst_289_);
lean_dec(v_declName_288_);
lean_dec_ref(v_type_285_);
return v___x_306_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_type_322_ = _args[0];
lean_object* v_u_323_ = _args[1];
lean_object* v_instDeclName_324_ = _args[2];
lean_object* v_declName_325_ = _args[3];
lean_object* v_expectedInst_326_ = _args[4];
lean_object* v___y_327_ = _args[5];
lean_object* v___y_328_ = _args[6];
lean_object* v___y_329_ = _args[7];
lean_object* v___y_330_ = _args[8];
lean_object* v___y_331_ = _args[9];
lean_object* v___y_332_ = _args[10];
lean_object* v___y_333_ = _args[11];
lean_object* v___y_334_ = _args[12];
lean_object* v___y_335_ = _args[13];
lean_object* v___y_336_ = _args[14];
lean_object* v___y_337_ = _args[15];
lean_object* v___y_338_ = _args[16];
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_322_, v_u_323_, v_instDeclName_324_, v_declName_325_, v_expectedInst_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0(lean_object* v_a_340_, lean_object* v_s_341_){
_start:
{
lean_object* v_toRing_342_; lean_object* v_invFn_x3f_343_; lean_object* v_divFn_x3f_344_; lean_object* v_zpowFn_x3f_345_; lean_object* v_semiringId_x3f_346_; lean_object* v_commSemiringInst_347_; lean_object* v_commRingInst_348_; lean_object* v_noZeroDivInst_x3f_349_; lean_object* v_fieldInst_x3f_350_; lean_object* v_powIdentityInst_x3f_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_383_; 
v_toRing_342_ = lean_ctor_get(v_s_341_, 0);
v_invFn_x3f_343_ = lean_ctor_get(v_s_341_, 1);
v_divFn_x3f_344_ = lean_ctor_get(v_s_341_, 2);
v_zpowFn_x3f_345_ = lean_ctor_get(v_s_341_, 3);
v_semiringId_x3f_346_ = lean_ctor_get(v_s_341_, 4);
v_commSemiringInst_347_ = lean_ctor_get(v_s_341_, 5);
v_commRingInst_348_ = lean_ctor_get(v_s_341_, 6);
v_noZeroDivInst_x3f_349_ = lean_ctor_get(v_s_341_, 7);
v_fieldInst_x3f_350_ = lean_ctor_get(v_s_341_, 8);
v_powIdentityInst_x3f_351_ = lean_ctor_get(v_s_341_, 9);
v_isSharedCheck_383_ = !lean_is_exclusive(v_s_341_);
if (v_isSharedCheck_383_ == 0)
{
v___x_353_ = v_s_341_;
v_isShared_354_ = v_isSharedCheck_383_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_powIdentityInst_x3f_351_);
lean_inc(v_fieldInst_x3f_350_);
lean_inc(v_noZeroDivInst_x3f_349_);
lean_inc(v_commRingInst_348_);
lean_inc(v_commSemiringInst_347_);
lean_inc(v_semiringId_x3f_346_);
lean_inc(v_zpowFn_x3f_345_);
lean_inc(v_divFn_x3f_344_);
lean_inc(v_invFn_x3f_343_);
lean_inc(v_toRing_342_);
lean_dec(v_s_341_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_383_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v_id_355_; lean_object* v_type_356_; lean_object* v_u_357_; lean_object* v_ringInst_358_; lean_object* v_semiringInst_359_; lean_object* v_charInst_x3f_360_; uint8_t v_symbolicChar_361_; lean_object* v_addFn_x3f_362_; lean_object* v_mulFn_x3f_363_; lean_object* v_subFn_x3f_364_; lean_object* v_powFn_x3f_365_; lean_object* v_intCastFn_x3f_366_; lean_object* v_natCastFn_x3f_367_; lean_object* v_natSMulFn_x3f_368_; lean_object* v_intSMulFn_x3f_369_; lean_object* v_one_x3f_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_381_; 
v_id_355_ = lean_ctor_get(v_toRing_342_, 0);
v_type_356_ = lean_ctor_get(v_toRing_342_, 1);
v_u_357_ = lean_ctor_get(v_toRing_342_, 2);
v_ringInst_358_ = lean_ctor_get(v_toRing_342_, 3);
v_semiringInst_359_ = lean_ctor_get(v_toRing_342_, 4);
v_charInst_x3f_360_ = lean_ctor_get(v_toRing_342_, 5);
v_symbolicChar_361_ = lean_ctor_get_uint8(v_toRing_342_, sizeof(void*)*16);
v_addFn_x3f_362_ = lean_ctor_get(v_toRing_342_, 6);
v_mulFn_x3f_363_ = lean_ctor_get(v_toRing_342_, 7);
v_subFn_x3f_364_ = lean_ctor_get(v_toRing_342_, 8);
v_powFn_x3f_365_ = lean_ctor_get(v_toRing_342_, 10);
v_intCastFn_x3f_366_ = lean_ctor_get(v_toRing_342_, 11);
v_natCastFn_x3f_367_ = lean_ctor_get(v_toRing_342_, 12);
v_natSMulFn_x3f_368_ = lean_ctor_get(v_toRing_342_, 13);
v_intSMulFn_x3f_369_ = lean_ctor_get(v_toRing_342_, 14);
v_one_x3f_370_ = lean_ctor_get(v_toRing_342_, 15);
v_isSharedCheck_381_ = !lean_is_exclusive(v_toRing_342_);
if (v_isSharedCheck_381_ == 0)
{
lean_object* v_unused_382_; 
v_unused_382_ = lean_ctor_get(v_toRing_342_, 9);
lean_dec(v_unused_382_);
v___x_372_ = v_toRing_342_;
v_isShared_373_ = v_isSharedCheck_381_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_one_x3f_370_);
lean_inc(v_intSMulFn_x3f_369_);
lean_inc(v_natSMulFn_x3f_368_);
lean_inc(v_natCastFn_x3f_367_);
lean_inc(v_intCastFn_x3f_366_);
lean_inc(v_powFn_x3f_365_);
lean_inc(v_subFn_x3f_364_);
lean_inc(v_mulFn_x3f_363_);
lean_inc(v_addFn_x3f_362_);
lean_inc(v_charInst_x3f_360_);
lean_inc(v_semiringInst_359_);
lean_inc(v_ringInst_358_);
lean_inc(v_u_357_);
lean_inc(v_type_356_);
lean_inc(v_id_355_);
lean_dec(v_toRing_342_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_381_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_374_, 0, v_a_340_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 9, v___x_374_);
v___x_376_ = v___x_372_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_id_355_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_type_356_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_u_357_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v_ringInst_358_);
lean_ctor_set(v_reuseFailAlloc_380_, 4, v_semiringInst_359_);
lean_ctor_set(v_reuseFailAlloc_380_, 5, v_charInst_x3f_360_);
lean_ctor_set(v_reuseFailAlloc_380_, 6, v_addFn_x3f_362_);
lean_ctor_set(v_reuseFailAlloc_380_, 7, v_mulFn_x3f_363_);
lean_ctor_set(v_reuseFailAlloc_380_, 8, v_subFn_x3f_364_);
lean_ctor_set(v_reuseFailAlloc_380_, 9, v___x_374_);
lean_ctor_set(v_reuseFailAlloc_380_, 10, v_powFn_x3f_365_);
lean_ctor_set(v_reuseFailAlloc_380_, 11, v_intCastFn_x3f_366_);
lean_ctor_set(v_reuseFailAlloc_380_, 12, v_natCastFn_x3f_367_);
lean_ctor_set(v_reuseFailAlloc_380_, 13, v_natSMulFn_x3f_368_);
lean_ctor_set(v_reuseFailAlloc_380_, 14, v_intSMulFn_x3f_369_);
lean_ctor_set(v_reuseFailAlloc_380_, 15, v_one_x3f_370_);
lean_ctor_set_uint8(v_reuseFailAlloc_380_, sizeof(void*)*16, v_symbolicChar_361_);
v___x_376_ = v_reuseFailAlloc_380_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
lean_object* v___x_378_; 
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 0, v___x_376_);
v___x_378_ = v___x_353_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_379_, 1, v_invFn_x3f_343_);
lean_ctor_set(v_reuseFailAlloc_379_, 2, v_divFn_x3f_344_);
lean_ctor_set(v_reuseFailAlloc_379_, 3, v_zpowFn_x3f_345_);
lean_ctor_set(v_reuseFailAlloc_379_, 4, v_semiringId_x3f_346_);
lean_ctor_set(v_reuseFailAlloc_379_, 5, v_commSemiringInst_347_);
lean_ctor_set(v_reuseFailAlloc_379_, 6, v_commRingInst_348_);
lean_ctor_set(v_reuseFailAlloc_379_, 7, v_noZeroDivInst_x3f_349_);
lean_ctor_set(v_reuseFailAlloc_379_, 8, v_fieldInst_x3f_350_);
lean_ctor_set(v_reuseFailAlloc_379_, 9, v_powIdentityInst_x3f_351_);
v___x_378_ = v_reuseFailAlloc_379_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
return v___x_378_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
if (lean_ptr_tag(v___x_407_) == 0)
{
lean_object* v_a_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_448_; 
v_a_408_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_448_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_448_ == 0)
{
v___x_410_ = v___x_407_;
v_isShared_411_ = v_isSharedCheck_448_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_a_408_);
lean_dec(v___x_407_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_448_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v_toRing_412_; lean_object* v_negFn_x3f_413_; 
v_toRing_412_ = lean_ctor_get(v_a_408_, 0);
lean_inc_ref(v_toRing_412_);
lean_dec(v_a_408_);
v_negFn_x3f_413_ = lean_ctor_get(v_toRing_412_, 9);
if (lean_obj_tag(v_negFn_x3f_413_) == 1)
{
lean_object* v_val_414_; lean_object* v___x_416_; 
lean_inc_ref(v_negFn_x3f_413_);
lean_dec_ref(v_toRing_412_);
v_val_414_ = lean_ctor_get(v_negFn_x3f_413_, 0);
lean_inc(v_val_414_);
lean_dec_ref_known(v_negFn_x3f_413_, 1);
if (v_isShared_411_ == 0)
{
lean_ctor_set(v___x_410_, 0, v_val_414_);
v___x_416_ = v___x_410_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_val_414_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
else
{
lean_object* v_type_418_; lean_object* v_u_419_; lean_object* v_ringInst_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v_expectedInst_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
lean_del_object(v___x_410_);
v_type_418_ = lean_ctor_get(v_toRing_412_, 1);
lean_inc_ref_n(v_type_418_, 2);
v_u_419_ = lean_ctor_get(v_toRing_412_, 2);
lean_inc_n(v_u_419_, 2);
v_ringInst_420_ = lean_ctor_get(v_toRing_412_, 3);
lean_inc_ref(v_ringInst_420_);
lean_dec_ref(v_toRing_412_);
v___x_421_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4));
v___x_422_ = lean_box(0);
v___x_423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_423_, 0, v_u_419_);
lean_ctor_set(v___x_423_, 1, v___x_422_);
v___x_424_ = l_Lean_mkConst(v___x_421_, v___x_423_);
v_expectedInst_425_ = l_Lean_mkAppB(v___x_424_, v_type_418_, v_ringInst_420_);
v___x_426_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__5));
v___x_427_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
v___x_428_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_418_, v_u_419_, v___x_426_, v___x_427_, v_expectedInst_425_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; lean_object* v___f_430_; lean_object* v___x_431_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc_n(v_a_429_, 2);
lean_dec_ref_known(v___x_428_, 1);
v___f_430_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0), 2, 1);
lean_closure_set(v___f_430_, 0, v_a_429_);
v___x_431_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_430_, v___y_395_, v___y_401_);
if (lean_ptr_tag(v___x_431_) == 0)
{
lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_438_; 
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_438_ == 0)
{
lean_object* v_unused_439_; 
v_unused_439_ = lean_ctor_get(v___x_431_, 0);
lean_dec(v_unused_439_);
v___x_433_ = v___x_431_;
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
else
{
lean_dec(v___x_431_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_436_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v_a_429_);
v___x_436_ = v___x_433_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_a_429_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
else
{
lean_object* v_a_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_447_; 
lean_dec(v_a_429_);
v_a_440_ = lean_ctor_get(v___x_431_, 0);
v_isSharedCheck_447_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_447_ == 0)
{
v___x_442_ = v___x_431_;
v_isShared_443_ = v_isSharedCheck_447_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_a_440_);
lean_dec(v___x_431_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_447_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_445_; 
if (v_isShared_443_ == 0)
{
v___x_445_ = v___x_442_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v_a_440_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
}
}
else
{
return v___x_428_;
}
}
}
}
else
{
lean_object* v_a_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_456_; 
v_a_449_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_456_ == 0)
{
v___x_451_ = v___x_407_;
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_a_449_);
lean_dec(v___x_407_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_454_; 
if (v_isShared_452_ == 0)
{
v___x_454_ = v___x_451_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_a_449_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___boxed(lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec(v___y_458_);
lean_dec_ref(v___y_457_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(lean_object* v_inst_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
if (lean_ptr_tag(v___x_483_) == 0)
{
lean_object* v_a_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_496_; 
v_a_484_ = lean_ctor_get(v___x_483_, 0);
v_isSharedCheck_496_ = !lean_is_exclusive(v___x_483_);
if (v_isSharedCheck_496_ == 0)
{
v___x_486_ = v___x_483_;
v_isShared_487_ = v_isSharedCheck_496_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_a_484_);
lean_dec(v___x_483_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_496_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_488_; size_t v___x_489_; size_t v___x_490_; uint8_t v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_488_ = l_Lean_Expr_appArg_x21(v_a_484_);
lean_dec(v_a_484_);
v___x_489_ = lean_ptr_addr(v___x_488_);
lean_dec_ref(v___x_488_);
v___x_490_ = lean_ptr_addr(v_inst_470_);
v___x_491_ = lean_usize_dec_eq(v___x_489_, v___x_490_);
v___x_492_ = lean_box(v___x_491_);
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 0, v___x_492_);
v___x_494_ = v___x_486_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v___x_492_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
return v___x_494_;
}
}
}
else
{
lean_object* v_a_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_504_; 
v_a_497_ = lean_ctor_get(v___x_483_, 0);
v_isSharedCheck_504_ = !lean_is_exclusive(v___x_483_);
if (v_isSharedCheck_504_ == 0)
{
v___x_499_ = v___x_483_;
v_isShared_500_ = v_isSharedCheck_504_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_a_497_);
lean_dec(v___x_483_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_504_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_502_; 
if (v_isShared_500_ == 0)
{
v___x_502_ = v___x_499_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_a_497_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0___boxed(lean_object* v_inst_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(v_inst_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
lean_dec(v___y_508_);
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec_ref(v_inst_505_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(lean_object* v_e_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
lean_object* v___x_538_; 
v___x_538_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_519_, v_a_528_);
if (lean_ptr_tag(v___x_538_) == 0)
{
lean_object* v_a_539_; lean_object* v___x_540_; uint8_t v___x_541_; 
v_a_539_ = lean_ctor_get(v___x_538_, 0);
lean_inc(v_a_539_);
lean_dec_ref_known(v___x_538_, 1);
v___x_540_ = l_Lean_Expr_cleanupAnnotations(v_a_539_);
lean_dec(v_a_539_);
v___x_541_ = l_Lean_Expr_isApp(v___x_540_);
if (v___x_541_ == 0)
{
lean_dec_ref(v___x_540_);
goto v___jp_532_;
}
else
{
lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_542_ = l_Lean_Expr_appFnCleanup___redArg(v___x_540_);
v___x_543_ = l_Lean_Expr_isApp(v___x_542_);
if (v___x_543_ == 0)
{
lean_dec_ref(v___x_542_);
lean_dec_ref(v___x_540_);
goto v___jp_532_;
}
else
{
lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_544_ = l_Lean_Expr_appFnCleanup___redArg(v___x_542_);
v___x_545_ = l_Lean_Expr_isApp(v___x_544_);
if (v___x_545_ == 0)
{
lean_dec_ref(v___x_544_);
lean_dec_ref(v___x_542_);
lean_dec_ref(v___x_540_);
goto v___jp_532_;
}
else
{
lean_object* v_arg_546_; lean_object* v___x_547_; lean_object* v___x_548_; uint8_t v___x_549_; 
v_arg_546_ = lean_ctor_get(v___x_542_, 1);
lean_inc_ref(v_arg_546_);
lean_dec_ref(v___x_542_);
v___x_547_ = l_Lean_Expr_appFnCleanup___redArg(v___x_544_);
lean_dec_ref(v___x_544_);
v___x_548_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_549_ = l_Lean_Expr_isConstOf(v___x_547_, v___x_548_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_550_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
v___x_551_ = l_Lean_Expr_isConstOf(v___x_547_, v___x_550_);
lean_dec_ref(v___x_547_);
if (v___x_551_ == 0)
{
lean_dec_ref(v_arg_546_);
lean_dec_ref(v___x_540_);
goto v___jp_532_;
}
else
{
lean_object* v_arg_552_; lean_object* v___x_553_; 
v_arg_552_ = lean_ctor_get(v___x_540_, 1);
lean_inc_ref(v_arg_552_);
lean_dec_ref(v___x_540_);
v___x_553_ = l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(v_arg_546_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
lean_dec_ref(v_arg_546_);
if (lean_ptr_tag(v___x_553_) == 0)
{
lean_object* v_a_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_609_; 
v_a_554_ = lean_ctor_get(v___x_553_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_553_);
if (v_isSharedCheck_609_ == 0)
{
v___x_556_ = v___x_553_;
v_isShared_557_ = v_isSharedCheck_609_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_a_554_);
lean_dec(v___x_553_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_609_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
uint8_t v___x_558_; 
v___x_558_ = lean_unbox(v_a_554_);
lean_dec(v_a_554_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; lean_object* v___x_561_; 
lean_dec_ref(v_arg_552_);
v___x_559_ = lean_box(0);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v___x_559_);
v___x_561_ = v___x_556_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_559_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
else
{
lean_object* v___x_563_; uint8_t v___x_564_; 
lean_del_object(v___x_556_);
v___x_563_ = l_Lean_Expr_cleanupAnnotations(v_arg_552_);
lean_dec_ref(v_arg_552_);
v___x_564_ = l_Lean_Expr_isApp(v___x_563_);
if (v___x_564_ == 0)
{
lean_dec_ref(v___x_563_);
goto v___jp_535_;
}
else
{
lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_565_ = l_Lean_Expr_appFnCleanup___redArg(v___x_563_);
lean_dec_ref(v___x_563_);
v___x_566_ = l_Lean_Expr_isApp(v___x_565_);
if (v___x_566_ == 0)
{
lean_dec_ref(v___x_565_);
goto v___jp_535_;
}
else
{
lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_567_ = l_Lean_Expr_appFnCleanup___redArg(v___x_565_);
v___x_568_ = l_Lean_Expr_isApp(v___x_567_);
if (v___x_568_ == 0)
{
lean_dec_ref(v___x_567_);
lean_dec_ref(v___x_565_);
goto v___jp_535_;
}
else
{
lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_569_ = l_Lean_Expr_appFnCleanup___redArg(v___x_567_);
lean_dec_ref(v___x_567_);
v___x_570_ = l_Lean_Expr_isConstOf(v___x_569_, v___x_548_);
lean_dec_ref(v___x_569_);
if (v___x_570_ == 0)
{
lean_dec_ref(v___x_565_);
goto v___jp_535_;
}
else
{
lean_object* v_arg_571_; lean_object* v___x_572_; 
v_arg_571_ = lean_ctor_get(v___x_565_, 1);
lean_inc_ref(v_arg_571_);
lean_dec_ref(v___x_565_);
v___x_572_ = l_Lean_Meta_getNatValue_x3f(v_arg_571_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
lean_dec_ref(v_arg_571_);
if (lean_ptr_tag(v___x_572_) == 0)
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_600_; 
v_a_573_ = lean_ctor_get(v___x_572_, 0);
v_isSharedCheck_600_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_600_ == 0)
{
v___x_575_ = v___x_572_;
v_isShared_576_ = v_isSharedCheck_600_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v___x_572_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_600_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
if (lean_obj_tag(v_a_573_) == 1)
{
lean_object* v_val_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_595_; 
v_val_577_ = lean_ctor_get(v_a_573_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v_a_573_);
if (v_isSharedCheck_595_ == 0)
{
v___x_579_ = v_a_573_;
v_isShared_580_ = v_isSharedCheck_595_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_val_577_);
lean_dec(v_a_573_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_595_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_581_; uint8_t v___x_582_; 
v___x_581_ = lean_unsigned_to_nat(0u);
v___x_582_ = lean_nat_dec_eq(v_val_577_, v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_586_; 
v___x_583_ = lean_nat_to_int(v_val_577_);
v___x_584_ = lean_int_neg(v___x_583_);
lean_dec(v___x_583_);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 0, v___x_584_);
v___x_586_ = v___x_579_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_584_);
v___x_586_ = v_reuseFailAlloc_590_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_588_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_586_);
v___x_588_ = v___x_575_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v___x_586_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
else
{
lean_object* v___x_591_; lean_object* v___x_593_; 
lean_del_object(v___x_579_);
lean_dec(v_val_577_);
v___x_591_ = lean_box(0);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_591_);
v___x_593_ = v___x_575_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___x_591_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
else
{
lean_object* v___x_596_; lean_object* v___x_598_; 
lean_dec(v_a_573_);
v___x_596_ = lean_box(0);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_596_);
v___x_598_ = v___x_575_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v___x_596_);
v___x_598_ = v_reuseFailAlloc_599_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
return v___x_598_;
}
}
}
}
else
{
lean_object* v_a_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_608_; 
v_a_601_ = lean_ctor_get(v___x_572_, 0);
v_isSharedCheck_608_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_608_ == 0)
{
v___x_603_ = v___x_572_;
v_isShared_604_ = v_isSharedCheck_608_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_a_601_);
lean_dec(v___x_572_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_608_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_606_; 
if (v_isShared_604_ == 0)
{
v___x_606_ = v___x_603_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_a_601_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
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
lean_object* v_a_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_617_; 
lean_dec_ref(v_arg_552_);
v_a_610_ = lean_ctor_get(v___x_553_, 0);
v_isSharedCheck_617_ = !lean_is_exclusive(v___x_553_);
if (v_isSharedCheck_617_ == 0)
{
v___x_612_ = v___x_553_;
v_isShared_613_ = v_isSharedCheck_617_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_a_610_);
lean_dec(v___x_553_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_617_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v___x_615_; 
if (v_isShared_613_ == 0)
{
v___x_615_ = v___x_612_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v_a_610_);
v___x_615_ = v_reuseFailAlloc_616_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
return v___x_615_;
}
}
}
}
}
else
{
lean_object* v___x_618_; 
lean_dec_ref(v___x_547_);
lean_dec_ref(v___x_540_);
v___x_618_ = l_Lean_Meta_getNatValue_x3f(v_arg_546_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
lean_dec_ref(v_arg_546_);
if (lean_ptr_tag(v___x_618_) == 0)
{
lean_object* v_a_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_639_; 
v_a_619_ = lean_ctor_get(v___x_618_, 0);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_639_ == 0)
{
v___x_621_ = v___x_618_;
v_isShared_622_ = v_isSharedCheck_639_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_a_619_);
lean_dec(v___x_618_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_639_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
if (lean_obj_tag(v_a_619_) == 1)
{
lean_object* v_val_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_634_; 
v_val_623_ = lean_ctor_get(v_a_619_, 0);
v_isSharedCheck_634_ = !lean_is_exclusive(v_a_619_);
if (v_isSharedCheck_634_ == 0)
{
v___x_625_ = v_a_619_;
v_isShared_626_ = v_isSharedCheck_634_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_val_623_);
lean_dec(v_a_619_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_634_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_627_; lean_object* v___x_629_; 
v___x_627_ = lean_nat_to_int(v_val_623_);
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 0, v___x_627_);
v___x_629_ = v___x_625_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_627_);
v___x_629_ = v_reuseFailAlloc_633_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
lean_object* v___x_631_; 
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 0, v___x_629_);
v___x_631_ = v___x_621_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_629_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
else
{
lean_object* v___x_635_; lean_object* v___x_637_; 
lean_dec(v_a_619_);
v___x_635_ = lean_box(0);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 0, v___x_635_);
v___x_637_ = v___x_621_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
else
{
lean_object* v_a_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_647_; 
v_a_640_ = lean_ctor_get(v___x_618_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_647_ == 0)
{
v___x_642_ = v___x_618_;
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_a_640_);
lean_dec(v___x_618_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_645_; 
if (v_isShared_643_ == 0)
{
v___x_645_ = v___x_642_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_a_640_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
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
lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_655_; 
v_a_648_ = lean_ctor_get(v___x_538_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_655_ == 0)
{
v___x_650_ = v___x_538_;
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_dec(v___x_538_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_a_648_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
v___jp_532_:
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = lean_box(0);
v___x_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_534_, 0, v___x_533_);
return v___x_534_;
}
v___jp_535_:
{
lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_536_ = lean_box(0);
v___x_537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_537_, 0, v___x_536_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f___boxed(lean_object* v_e_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(v_e_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_);
lean_dec(v_a_667_);
lean_dec_ref(v_a_666_);
lean_dec(v_a_665_);
lean_dec_ref(v_a_664_);
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec(v_a_658_);
lean_dec_ref(v_a_657_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_670_, lean_object* v_msg_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_msg_671_, v___y_679_, v___y_680_, v___y_681_, v___y_682_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_685_, lean_object* v_msg_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(v_00_u03b1_685_, v_msg_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
lean_dec(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0(lean_object* v_a_700_, lean_object* v_s_701_){
_start:
{
lean_object* v_toRing_702_; lean_object* v_divFn_x3f_703_; lean_object* v_zpowFn_x3f_704_; lean_object* v_semiringId_x3f_705_; lean_object* v_commSemiringInst_706_; lean_object* v_commRingInst_707_; lean_object* v_noZeroDivInst_x3f_708_; lean_object* v_fieldInst_x3f_709_; lean_object* v_powIdentityInst_x3f_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_718_; 
v_toRing_702_ = lean_ctor_get(v_s_701_, 0);
v_divFn_x3f_703_ = lean_ctor_get(v_s_701_, 2);
v_zpowFn_x3f_704_ = lean_ctor_get(v_s_701_, 3);
v_semiringId_x3f_705_ = lean_ctor_get(v_s_701_, 4);
v_commSemiringInst_706_ = lean_ctor_get(v_s_701_, 5);
v_commRingInst_707_ = lean_ctor_get(v_s_701_, 6);
v_noZeroDivInst_x3f_708_ = lean_ctor_get(v_s_701_, 7);
v_fieldInst_x3f_709_ = lean_ctor_get(v_s_701_, 8);
v_powIdentityInst_x3f_710_ = lean_ctor_get(v_s_701_, 9);
v_isSharedCheck_718_ = !lean_is_exclusive(v_s_701_);
if (v_isSharedCheck_718_ == 0)
{
lean_object* v_unused_719_; 
v_unused_719_ = lean_ctor_get(v_s_701_, 1);
lean_dec(v_unused_719_);
v___x_712_ = v_s_701_;
v_isShared_713_ = v_isSharedCheck_718_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_powIdentityInst_x3f_710_);
lean_inc(v_fieldInst_x3f_709_);
lean_inc(v_noZeroDivInst_x3f_708_);
lean_inc(v_commRingInst_707_);
lean_inc(v_commSemiringInst_706_);
lean_inc(v_semiringId_x3f_705_);
lean_inc(v_zpowFn_x3f_704_);
lean_inc(v_divFn_x3f_703_);
lean_inc(v_toRing_702_);
lean_dec(v_s_701_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_718_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_714_; lean_object* v___x_716_; 
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v_a_700_);
if (v_isShared_713_ == 0)
{
lean_ctor_set(v___x_712_, 1, v___x_714_);
v___x_716_ = v___x_712_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_toRing_702_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_717_, 2, v_divFn_x3f_703_);
lean_ctor_set(v_reuseFailAlloc_717_, 3, v_zpowFn_x3f_704_);
lean_ctor_set(v_reuseFailAlloc_717_, 4, v_semiringId_x3f_705_);
lean_ctor_set(v_reuseFailAlloc_717_, 5, v_commSemiringInst_706_);
lean_ctor_set(v_reuseFailAlloc_717_, 6, v_commRingInst_707_);
lean_ctor_set(v_reuseFailAlloc_717_, 7, v_noZeroDivInst_x3f_708_);
lean_ctor_set(v_reuseFailAlloc_717_, 8, v_fieldInst_x3f_709_);
lean_ctor_set(v_reuseFailAlloc_717_, 9, v_powIdentityInst_x3f_710_);
v___x_716_ = v_reuseFailAlloc_717_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
return v___x_716_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__7));
v___x_736_ = l_Lean_stringToMessageData(v___x_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
if (lean_ptr_tag(v___x_749_) == 0)
{
lean_object* v_a_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_797_; 
v_a_750_ = lean_ctor_get(v___x_749_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_797_ == 0)
{
v___x_752_ = v___x_749_;
v_isShared_753_ = v_isSharedCheck_797_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_a_750_);
lean_dec(v___x_749_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_797_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v_fieldInst_x3f_754_; 
v_fieldInst_x3f_754_ = lean_ctor_get(v_a_750_, 8);
if (lean_obj_tag(v_fieldInst_x3f_754_) == 1)
{
lean_object* v_invFn_x3f_755_; 
lean_inc_ref(v_fieldInst_x3f_754_);
v_invFn_x3f_755_ = lean_ctor_get(v_a_750_, 1);
if (lean_obj_tag(v_invFn_x3f_755_) == 1)
{
lean_object* v_val_756_; lean_object* v___x_758_; 
lean_inc_ref(v_invFn_x3f_755_);
lean_dec_ref_known(v_fieldInst_x3f_754_, 1);
lean_dec(v_a_750_);
v_val_756_ = lean_ctor_get(v_invFn_x3f_755_, 0);
lean_inc(v_val_756_);
lean_dec_ref_known(v_invFn_x3f_755_, 1);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 0, v_val_756_);
v___x_758_ = v___x_752_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_val_756_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
else
{
lean_object* v_toRing_760_; lean_object* v_val_761_; lean_object* v_type_762_; lean_object* v_u_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v_expectedInst_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
lean_del_object(v___x_752_);
v_toRing_760_ = lean_ctor_get(v_a_750_, 0);
lean_inc_ref(v_toRing_760_);
lean_dec(v_a_750_);
v_val_761_ = lean_ctor_get(v_fieldInst_x3f_754_, 0);
lean_inc(v_val_761_);
lean_dec_ref_known(v_fieldInst_x3f_754_, 1);
v_type_762_ = lean_ctor_get(v_toRing_760_, 1);
lean_inc_ref_n(v_type_762_, 2);
v_u_763_ = lean_ctor_get(v_toRing_760_, 2);
lean_inc_n(v_u_763_, 2);
lean_dec_ref(v_toRing_760_);
v___x_764_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2));
v___x_765_ = lean_box(0);
v___x_766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_766_, 0, v_u_763_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v___x_767_ = l_Lean_mkConst(v___x_764_, v___x_766_);
v_expectedInst_768_ = l_Lean_mkAppB(v___x_767_, v_type_762_, v_val_761_);
v___x_769_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__4));
v___x_770_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6));
v___x_771_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_762_, v_u_763_, v___x_769_, v___x_770_, v_expectedInst_768_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
if (lean_ptr_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; lean_object* v___f_773_; lean_object* v___x_774_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc_n(v_a_772_, 2);
lean_dec_ref_known(v___x_771_, 1);
v___f_773_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0), 2, 1);
lean_closure_set(v___f_773_, 0, v_a_772_);
v___x_774_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_773_, v___y_737_, v___y_743_);
if (lean_ptr_tag(v___x_774_) == 0)
{
lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_781_; 
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_781_ == 0)
{
lean_object* v_unused_782_; 
v_unused_782_ = lean_ctor_get(v___x_774_, 0);
lean_dec(v_unused_782_);
v___x_776_ = v___x_774_;
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
else
{
lean_dec(v___x_774_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_779_; 
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 0, v_a_772_);
v___x_779_ = v___x_776_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_a_772_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
else
{
lean_object* v_a_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_790_; 
lean_dec(v_a_772_);
v_a_783_ = lean_ctor_get(v___x_774_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_790_ == 0)
{
v___x_785_ = v___x_774_;
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_a_783_);
lean_dec(v___x_774_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_788_; 
if (v_isShared_786_ == 0)
{
v___x_788_ = v___x_785_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_a_783_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
}
else
{
return v___x_771_;
}
}
}
else
{
lean_object* v_toRing_791_; lean_object* v_type_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
lean_del_object(v___x_752_);
v_toRing_791_ = lean_ctor_get(v_a_750_, 0);
lean_inc_ref(v_toRing_791_);
lean_dec(v_a_750_);
v_type_792_ = lean_ctor_get(v_toRing_791_, 1);
lean_inc_ref(v_type_792_);
lean_dec_ref(v_toRing_791_);
v___x_793_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8);
v___x_794_ = l_Lean_indentExpr(v_type_792_);
v___x_795_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_793_);
lean_ctor_set(v___x_795_, 1, v___x_794_);
v___x_796_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v___x_795_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
return v___x_796_;
}
}
}
else
{
lean_object* v_a_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_805_; 
v_a_798_ = lean_ctor_get(v___x_749_, 0);
v_isSharedCheck_805_ = !lean_is_exclusive(v___x_749_);
if (v_isSharedCheck_805_ == 0)
{
v___x_800_ = v___x_749_;
v_isShared_801_ = v_isSharedCheck_805_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_a_798_);
lean_dec(v___x_749_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_805_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v___x_803_; 
if (v_isShared_801_ == 0)
{
v___x_803_ = v___x_800_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_a_798_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___boxed(lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
lean_object* v_res_818_; 
v_res_818_ = l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(lean_object* v_inst_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_);
if (lean_ptr_tag(v___x_832_) == 0)
{
lean_object* v_a_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_865_; 
v_a_833_ = lean_ctor_get(v___x_832_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_865_ == 0)
{
v___x_835_ = v___x_832_;
v_isShared_836_ = v_isSharedCheck_865_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_a_833_);
lean_dec(v___x_832_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_865_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v_fieldInst_x3f_837_; 
v_fieldInst_x3f_837_ = lean_ctor_get(v_a_833_, 8);
lean_inc(v_fieldInst_x3f_837_);
lean_dec(v_a_833_);
if (!lean_is_scalar(v_fieldInst_x3f_837_))
{
lean_object* v___x_843_; 
lean_dec_ref_known(v_fieldInst_x3f_837_, 1);
lean_del_object(v___x_835_);
v___x_843_ = l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_);
if (lean_ptr_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_856_; 
v_a_844_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_856_ == 0)
{
v___x_846_ = v___x_843_;
v_isShared_847_ = v_isSharedCheck_856_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_a_844_);
lean_dec(v___x_843_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_856_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_848_; size_t v___x_849_; size_t v___x_850_; uint8_t v___x_851_; lean_object* v___x_852_; lean_object* v___x_854_; 
v___x_848_ = l_Lean_Expr_appArg_x21(v_a_844_);
lean_dec(v_a_844_);
v___x_849_ = lean_ptr_addr(v___x_848_);
lean_dec_ref(v___x_848_);
v___x_850_ = lean_ptr_addr(v_inst_819_);
v___x_851_ = lean_usize_dec_eq(v___x_849_, v___x_850_);
v___x_852_ = lean_box(v___x_851_);
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 0, v___x_852_);
v___x_854_ = v___x_846_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___x_852_);
v___x_854_ = v_reuseFailAlloc_855_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
return v___x_854_;
}
}
}
else
{
lean_object* v_a_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_864_; 
v_a_857_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_864_ == 0)
{
v___x_859_ = v___x_843_;
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_a_857_);
lean_dec(v___x_843_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_862_; 
if (v_isShared_860_ == 0)
{
v___x_862_ = v___x_859_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_a_857_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
}
else
{
uint8_t v___x_838_; lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_838_ = 0;
v___x_839_ = lean_box(v___x_838_);
if (v_isShared_836_ == 0)
{
lean_ctor_set(v___x_835_, 0, v___x_839_);
v___x_841_ = v___x_835_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___x_839_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
}
else
{
lean_object* v_a_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_873_; 
v_a_866_ = lean_ctor_get(v___x_832_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_873_ == 0)
{
v___x_868_ = v___x_832_;
v_isShared_869_ = v_isSharedCheck_873_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_a_866_);
lean_dec(v___x_832_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_873_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_871_; 
if (v_isShared_869_ == 0)
{
v___x_871_ = v___x_868_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_a_866_);
v___x_871_ = v_reuseFailAlloc_872_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
return v___x_871_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst___boxed(lean_object* v_inst_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(v_inst_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec(v_a_883_);
lean_dec_ref(v_a_882_);
lean_dec(v_a_881_);
lean_dec_ref(v_a_880_);
lean_dec(v_a_879_);
lean_dec_ref(v_a_878_);
lean_dec(v_a_877_);
lean_dec(v_a_876_);
lean_dec_ref(v_a_875_);
lean_dec_ref(v_inst_874_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(lean_object* v_expected_888_, lean_object* v_proof_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = l_Lean_Meta_Sym_canon(v_expected_888_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
if (lean_ptr_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; lean_object* v___x_900_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_a_899_);
lean_dec_ref_known(v___x_898_, 1);
v___x_900_ = l_Lean_Meta_Sym_shareCommon(v_a_899_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
if (lean_ptr_tag(v___x_900_) == 0)
{
lean_object* v_a_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
v_a_901_ = lean_ctor_get(v___x_900_, 0);
lean_inc_n(v_a_901_, 2);
lean_dec_ref_known(v___x_900_, 1);
v___x_902_ = l_Lean_Meta_mkExpectedPropHint(v_proof_889_, v_a_901_);
v___x_903_ = lean_unsigned_to_nat(0u);
v___x_904_ = l_Lean_Meta_Grind_pushNewFactCore___redArg(v_a_901_, v___x_902_, v___x_903_, v_a_890_);
return v___x_904_;
}
else
{
lean_object* v_a_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_912_; 
lean_dec_ref(v_proof_889_);
v_a_905_ = lean_ctor_get(v___x_900_, 0);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_900_);
if (v_isSharedCheck_912_ == 0)
{
v___x_907_ = v___x_900_;
v_isShared_908_ = v_isSharedCheck_912_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_a_905_);
lean_dec(v___x_900_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_912_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_910_; 
if (v_isShared_908_ == 0)
{
v___x_910_ = v___x_907_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_a_905_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
}
else
{
lean_object* v_a_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_920_; 
lean_dec_ref(v_proof_889_);
v_a_913_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_920_ == 0)
{
v___x_915_ = v___x_898_;
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_a_913_);
lean_dec(v___x_898_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_918_; 
if (v_isShared_916_ == 0)
{
v___x_918_ = v___x_915_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_a_913_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg___boxed(lean_object* v_expected_921_, lean_object* v_proof_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_){
_start:
{
lean_object* v_res_931_; 
v_res_931_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_expected_921_, v_proof_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_);
lean_dec(v_a_929_);
lean_dec_ref(v_a_928_);
lean_dec(v_a_927_);
lean_dec_ref(v_a_926_);
lean_dec(v_a_925_);
lean_dec_ref(v_a_924_);
lean_dec(v_a_923_);
return v_res_931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(lean_object* v_expected_932_, lean_object* v_proof_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_){
_start:
{
lean_object* v___x_946_; 
v___x_946_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_expected_932_, v_proof_933_, v_a_935_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___boxed(lean_object* v_expected_947_, lean_object* v_proof_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(v_expected_947_, v_proof_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec(v_a_950_);
lean_dec_ref(v_a_949_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_962_, lean_object* v_x_963_, lean_object* v_x_964_, lean_object* v_x_965_){
_start:
{
lean_object* v_ks_966_; lean_object* v_vs_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_991_; 
v_ks_966_ = lean_ctor_get(v_x_962_, 0);
v_vs_967_ = lean_ctor_get(v_x_962_, 1);
v_isSharedCheck_991_ = !lean_is_exclusive(v_x_962_);
if (v_isSharedCheck_991_ == 0)
{
v___x_969_ = v_x_962_;
v_isShared_970_ = v_isSharedCheck_991_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_vs_967_);
lean_inc(v_ks_966_);
lean_dec(v_x_962_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_991_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_971_ = lean_array_get_size(v_ks_966_);
v___x_972_ = lean_nat_dec_lt(v_x_963_, v___x_971_);
if (v___x_972_ == 0)
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_976_; 
lean_dec(v_x_963_);
v___x_973_ = lean_array_push(v_ks_966_, v_x_964_);
v___x_974_ = lean_array_push(v_vs_967_, v_x_965_);
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 1, v___x_974_);
lean_ctor_set(v___x_969_, 0, v___x_973_);
v___x_976_ = v___x_969_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v___x_974_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
else
{
lean_object* v_k_x27_978_; uint8_t v___x_979_; 
v_k_x27_978_ = lean_array_fget_borrowed(v_ks_966_, v_x_963_);
v___x_979_ = lean_expr_eqv(v_x_964_, v_k_x27_978_);
if (v___x_979_ == 0)
{
lean_object* v___x_981_; 
if (v_isShared_970_ == 0)
{
v___x_981_ = v___x_969_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_ks_966_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_vs_967_);
v___x_981_ = v_reuseFailAlloc_985_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_unsigned_to_nat(1u);
v___x_983_ = lean_nat_add(v_x_963_, v___x_982_);
lean_dec(v_x_963_);
v_x_962_ = v___x_981_;
v_x_963_ = v___x_983_;
goto _start;
}
}
else
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_989_; 
v___x_986_ = lean_array_fset(v_ks_966_, v_x_963_, v_x_964_);
v___x_987_ = lean_array_fset(v_vs_967_, v_x_963_, v_x_965_);
lean_dec(v_x_963_);
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 1, v___x_987_);
lean_ctor_set(v___x_969_, 0, v___x_986_);
v___x_989_ = v___x_969_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v___x_987_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(lean_object* v_n_992_, lean_object* v_k_993_, lean_object* v_v_994_){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(v_n_992_, v___x_995_, v_k_993_, v_v_994_);
return v___x_996_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(lean_object* v_x_998_, size_t v_x_999_, size_t v_x_1000_, lean_object* v_x_1001_, lean_object* v_x_1002_){
_start:
{
if (lean_ptr_tag(v_x_998_) == 0)
{
lean_object* v_es_1003_; size_t v___x_1004_; size_t v___x_1005_; lean_object* v_j_1006_; lean_object* v___x_1007_; uint8_t v___x_1008_; 
v_es_1003_ = lean_ctor_get(v_x_998_, 0);
v___x_1004_ = ((size_t)31ULL);
v___x_1005_ = lean_usize_land(v_x_999_, v___x_1004_);
v_j_1006_ = lean_usize_to_nat(v___x_1005_);
v___x_1007_ = lean_array_get_size(v_es_1003_);
v___x_1008_ = lean_nat_dec_lt(v_j_1006_, v___x_1007_);
if (v___x_1008_ == 0)
{
lean_dec(v_j_1006_);
lean_dec(v_x_1002_);
lean_dec_ref(v_x_1001_);
return v_x_998_;
}
else
{
lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1048_; 
lean_inc_ref(v_es_1003_);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1048_ == 0)
{
lean_object* v_unused_1049_; 
v_unused_1049_ = lean_ctor_get(v_x_998_, 0);
lean_dec(v_unused_1049_);
v___x_1010_ = v_x_998_;
v_isShared_1011_ = v_isSharedCheck_1048_;
goto v_resetjp_1009_;
}
else
{
lean_dec(v_x_998_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1048_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
lean_object* v_xs_1012_; lean_object* v_v_1013_; lean_object* v___x_1014_; lean_object* v_xs_x27_1015_; lean_object* v___y_1017_; 
v_xs_1012_ = lean_ensure_exclusive_array(v_es_1003_);
v_v_1013_ = lean_array_fget_borrowed(v_xs_1012_, v_j_1006_);
v___x_1014_ = lean_box(0);
v_xs_x27_1015_ = lean_array_fset_exclusive_no_dec(v_xs_1012_, v_j_1006_, v___x_1014_);
switch(lean_obj_tag(v_v_1013_))
{
case 0:
{
lean_object* v_key_1022_; lean_object* v_val_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1033_; 
v_key_1022_ = lean_ctor_get(v_v_1013_, 0);
v_val_1023_ = lean_ctor_get(v_v_1013_, 1);
v_isSharedCheck_1033_ = !lean_is_exclusive(v_v_1013_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_1025_ = v_v_1013_;
v_isShared_1026_ = v_isSharedCheck_1033_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_val_1023_);
lean_inc(v_key_1022_);
lean_dec(v_v_1013_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1033_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
uint8_t v___x_1027_; 
v___x_1027_ = lean_expr_eqv(v_x_1001_, v_key_1022_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
lean_del_object(v___x_1025_);
v___x_1028_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1022_, v_val_1023_, v_x_1001_, v_x_1002_);
v___x_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
v___y_1017_ = v___x_1029_;
goto v___jp_1016_;
}
else
{
lean_object* v___x_1031_; 
lean_dec(v_val_1023_);
lean_dec(v_key_1022_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 1, v_x_1002_);
lean_ctor_set(v___x_1025_, 0, v_x_1001_);
v___x_1031_ = v___x_1025_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_x_1001_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v_x_1002_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
v___y_1017_ = v___x_1031_;
goto v___jp_1016_;
}
}
}
}
case 1:
{
lean_object* v_node_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1046_; 
v_node_1034_ = lean_ctor_get(v_v_1013_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v_v_1013_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1036_ = v_v_1013_;
v_isShared_1037_ = v_isSharedCheck_1046_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_node_1034_);
lean_dec(v_v_1013_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1046_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
size_t v___x_1038_; size_t v___x_1039_; size_t v___x_1040_; size_t v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1044_; 
v___x_1038_ = ((size_t)5ULL);
v___x_1039_ = lean_usize_shift_right(v_x_999_, v___x_1038_);
v___x_1040_ = ((size_t)1ULL);
v___x_1041_ = lean_usize_add(v_x_1000_, v___x_1040_);
v___x_1042_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_node_1034_, v___x_1039_, v___x_1041_, v_x_1001_, v_x_1002_);
if (v_isShared_1037_ == 0)
{
lean_ctor_set(v___x_1036_, 0, v___x_1042_);
v___x_1044_ = v___x_1036_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1042_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
v___y_1017_ = v___x_1044_;
goto v___jp_1016_;
}
}
}
case 2:
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1047_, 0, v_x_1001_);
lean_ctor_set(v___x_1047_, 1, v_x_1002_);
v___y_1017_ = v___x_1047_;
goto v___jp_1016_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1016_:
{
lean_object* v___x_1018_; lean_object* v___x_1020_; 
v___x_1018_ = lean_array_fset(v_xs_x27_1015_, v_j_1006_, v___y_1017_);
lean_dec(v_j_1006_);
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 0, v___x_1018_);
v___x_1020_ = v___x_1010_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1018_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
return v___x_1020_;
}
}
}
}
}
else
{
lean_object* v_ks_1050_; lean_object* v_vs_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1069_; 
v_ks_1050_ = lean_ctor_get(v_x_998_, 0);
v_vs_1051_ = lean_ctor_get(v_x_998_, 1);
v_isSharedCheck_1069_ = !lean_is_exclusive(v_x_998_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1053_ = v_x_998_;
v_isShared_1054_ = v_isSharedCheck_1069_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_vs_1051_);
lean_inc(v_ks_1050_);
lean_dec(v_x_998_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1069_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1056_; 
if (v_isShared_1054_ == 0)
{
v___x_1056_ = v___x_1053_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_ks_1050_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_vs_1051_);
v___x_1056_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v_newNode_1057_; size_t v___x_1058_; uint8_t v___x_1059_; 
v_newNode_1057_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(v___x_1056_, v_x_1001_, v_x_1002_);
v___x_1058_ = ((size_t)7ULL);
v___x_1059_ = lean_usize_dec_le(v___x_1058_, v_x_1000_);
if (v___x_1059_ == 0)
{
lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1060_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1057_);
v___x_1061_ = lean_unsigned_to_nat(4u);
v___x_1062_ = lean_nat_dec_lt(v___x_1060_, v___x_1061_);
lean_dec(v___x_1060_);
if (v___x_1062_ == 0)
{
lean_object* v_ks_1063_; lean_object* v_vs_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_ks_1063_ = lean_ctor_get(v_newNode_1057_, 0);
lean_inc_ref(v_ks_1063_);
v_vs_1064_ = lean_ctor_get(v_newNode_1057_, 1);
lean_inc_ref(v_vs_1064_);
lean_dec_ref(v_newNode_1057_);
v___x_1065_ = lean_unsigned_to_nat(0u);
v___x_1066_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0);
v___x_1067_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_x_1000_, v_ks_1063_, v_vs_1064_, v___x_1065_, v___x_1066_);
lean_dec_ref(v_vs_1064_);
lean_dec_ref(v_ks_1063_);
return v___x_1067_;
}
else
{
return v_newNode_1057_;
}
}
else
{
return v_newNode_1057_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(size_t v_depth_1070_, lean_object* v_keys_1071_, lean_object* v_vals_1072_, lean_object* v_i_1073_, lean_object* v_entries_1074_){
_start:
{
lean_object* v___x_1075_; uint8_t v___x_1076_; 
v___x_1075_ = lean_array_get_size(v_keys_1071_);
v___x_1076_ = lean_nat_dec_lt(v_i_1073_, v___x_1075_);
if (v___x_1076_ == 0)
{
lean_dec(v_i_1073_);
return v_entries_1074_;
}
else
{
lean_object* v_k_1077_; lean_object* v_v_1078_; uint64_t v___x_1079_; size_t v_h_1080_; size_t v___x_1081_; lean_object* v___x_1082_; size_t v___x_1083_; size_t v___x_1084_; size_t v___x_1085_; size_t v_h_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v_k_1077_ = lean_array_fget_borrowed(v_keys_1071_, v_i_1073_);
v_v_1078_ = lean_array_fget_borrowed(v_vals_1072_, v_i_1073_);
v___x_1079_ = l_Lean_Expr_hash(v_k_1077_);
v_h_1080_ = lean_uint64_to_usize(v___x_1079_);
v___x_1081_ = ((size_t)5ULL);
v___x_1082_ = lean_unsigned_to_nat(1u);
v___x_1083_ = ((size_t)1ULL);
v___x_1084_ = lean_usize_sub(v_depth_1070_, v___x_1083_);
v___x_1085_ = lean_usize_mul(v___x_1081_, v___x_1084_);
v_h_1086_ = lean_usize_shift_right(v_h_1080_, v___x_1085_);
v___x_1087_ = lean_nat_add(v_i_1073_, v___x_1082_);
lean_dec(v_i_1073_);
lean_inc(v_v_1078_);
lean_inc(v_k_1077_);
v___x_1088_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_entries_1074_, v_h_1086_, v_depth_1070_, v_k_1077_, v_v_1078_);
v_i_1073_ = v___x_1087_;
v_entries_1074_ = v___x_1088_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1090_, lean_object* v_keys_1091_, lean_object* v_vals_1092_, lean_object* v_i_1093_, lean_object* v_entries_1094_){
_start:
{
size_t v_depth_boxed_1095_; lean_object* v_res_1096_; 
v_depth_boxed_1095_ = lean_unbox_usize(v_depth_1090_);
lean_dec(v_depth_1090_);
v_res_1096_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1095_, v_keys_1091_, v_vals_1092_, v_i_1093_, v_entries_1094_);
lean_dec_ref(v_vals_1092_);
lean_dec_ref(v_keys_1091_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___boxed(lean_object* v_x_1097_, lean_object* v_x_1098_, lean_object* v_x_1099_, lean_object* v_x_1100_, lean_object* v_x_1101_){
_start:
{
size_t v_x_73465__boxed_1102_; size_t v_x_73466__boxed_1103_; lean_object* v_res_1104_; 
v_x_73465__boxed_1102_ = lean_unbox_usize(v_x_1098_);
lean_dec(v_x_1098_);
v_x_73466__boxed_1103_ = lean_unbox_usize(v_x_1099_);
lean_dec(v_x_1099_);
v_res_1104_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_1097_, v_x_73465__boxed_1102_, v_x_73466__boxed_1103_, v_x_1100_, v_x_1101_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(lean_object* v_x_1105_, lean_object* v_x_1106_, lean_object* v_x_1107_){
_start:
{
uint64_t v___x_1108_; size_t v___x_1109_; size_t v___x_1110_; lean_object* v___x_1111_; 
v___x_1108_ = l_Lean_Expr_hash(v_x_1106_);
v___x_1109_ = lean_uint64_to_usize(v___x_1108_);
v___x_1110_ = ((size_t)1ULL);
v___x_1111_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_1105_, v___x_1109_, v___x_1110_, v_x_1106_, v_x_1107_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___lam__0(lean_object* v_a_1112_, lean_object* v_s_1113_){
_start:
{
lean_object* v_toRingState_1114_; lean_object* v_denoteEntries_1115_; lean_object* v_nextId_1116_; lean_object* v_steps_1117_; lean_object* v_queue_1118_; lean_object* v_basis_1119_; lean_object* v_diseqs_1120_; uint8_t v_recheck_1121_; lean_object* v_invSet_1122_; lean_object* v_powIdentityVarCount_1123_; lean_object* v_numEq0_x3f_1124_; uint8_t v_numEq0Updated_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1134_; 
v_toRingState_1114_ = lean_ctor_get(v_s_1113_, 0);
v_denoteEntries_1115_ = lean_ctor_get(v_s_1113_, 1);
v_nextId_1116_ = lean_ctor_get(v_s_1113_, 2);
v_steps_1117_ = lean_ctor_get(v_s_1113_, 3);
v_queue_1118_ = lean_ctor_get(v_s_1113_, 4);
v_basis_1119_ = lean_ctor_get(v_s_1113_, 5);
v_diseqs_1120_ = lean_ctor_get(v_s_1113_, 6);
v_recheck_1121_ = lean_ctor_get_uint8(v_s_1113_, sizeof(void*)*10);
v_invSet_1122_ = lean_ctor_get(v_s_1113_, 7);
v_powIdentityVarCount_1123_ = lean_ctor_get(v_s_1113_, 8);
v_numEq0_x3f_1124_ = lean_ctor_get(v_s_1113_, 9);
v_numEq0Updated_1125_ = lean_ctor_get_uint8(v_s_1113_, sizeof(void*)*10 + 1);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_s_1113_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1127_ = v_s_1113_;
v_isShared_1128_ = v_isSharedCheck_1134_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_numEq0_x3f_1124_);
lean_inc(v_powIdentityVarCount_1123_);
lean_inc(v_invSet_1122_);
lean_inc(v_diseqs_1120_);
lean_inc(v_basis_1119_);
lean_inc(v_queue_1118_);
lean_inc(v_steps_1117_);
lean_inc(v_nextId_1116_);
lean_inc(v_denoteEntries_1115_);
lean_inc(v_toRingState_1114_);
lean_dec(v_s_1113_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1134_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
v___x_1129_ = lean_box(0);
v___x_1130_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(v_invSet_1122_, v_a_1112_, v___x_1129_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 7, v___x_1130_);
v___x_1132_ = v___x_1127_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_toRingState_1114_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_denoteEntries_1115_);
lean_ctor_set(v_reuseFailAlloc_1133_, 2, v_nextId_1116_);
lean_ctor_set(v_reuseFailAlloc_1133_, 3, v_steps_1117_);
lean_ctor_set(v_reuseFailAlloc_1133_, 4, v_queue_1118_);
lean_ctor_set(v_reuseFailAlloc_1133_, 5, v_basis_1119_);
lean_ctor_set(v_reuseFailAlloc_1133_, 6, v_diseqs_1120_);
lean_ctor_set(v_reuseFailAlloc_1133_, 7, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1133_, 8, v_powIdentityVarCount_1123_);
lean_ctor_set(v_reuseFailAlloc_1133_, 9, v_numEq0_x3f_1124_);
lean_ctor_set_uint8(v_reuseFailAlloc_1133_, sizeof(void*)*10, v_recheck_1121_);
lean_ctor_set_uint8(v_reuseFailAlloc_1133_, sizeof(void*)*10 + 1, v_numEq0Updated_1125_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(lean_object* v_keys_1135_, lean_object* v_k_1136_, uint8_t v_miss_1137_, size_t v_i_1138_){
_start:
{
size_t v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_array_size(v_keys_1135_);
v___x_1140_ = lean_usize_dec_lt(v_i_1138_, v___x_1139_);
if (v___x_1140_ == 0)
{
return v_miss_1137_;
}
else
{
lean_object* v_key_1141_; uint8_t v___x_1142_; 
v_key_1141_ = lean_array_uget_borrowed(v_keys_1135_, v_i_1138_);
v___x_1142_ = lean_expr_eqv(v_k_1136_, v_key_1141_);
if (v___x_1142_ == 0)
{
size_t v___x_1143_; size_t v___x_1144_; 
v___x_1143_ = ((size_t)1ULL);
v___x_1144_ = lean_usize_add(v_i_1138_, v___x_1143_);
v_i_1138_ = v___x_1144_;
goto _start;
}
else
{
return v___x_1142_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_keys_1146_, lean_object* v_k_1147_, lean_object* v_miss_1148_, lean_object* v_i_1149_){
_start:
{
uint8_t v_miss_boxed_1150_; size_t v_i_boxed_1151_; uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_miss_boxed_1150_ = lean_unbox(v_miss_1148_);
v_i_boxed_1151_ = lean_unbox_usize(v_i_1149_);
lean_dec(v_i_1149_);
v_res_1152_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_keys_1146_, v_k_1147_, v_miss_boxed_1150_, v_i_boxed_1151_);
lean_dec_ref(v_k_1147_);
lean_dec_ref(v_keys_1146_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(lean_object* v_x_1154_, size_t v_x_1155_, lean_object* v_x_1156_){
_start:
{
if (lean_ptr_tag(v_x_1154_) == 0)
{
lean_object* v_es_1157_; lean_object* v___x_1158_; size_t v___x_1159_; size_t v___x_1160_; lean_object* v_j_1161_; lean_object* v___x_1162_; 
v_es_1157_ = lean_ctor_get(v_x_1154_, 0);
v___x_1158_ = lean_box(2);
v___x_1159_ = ((size_t)31ULL);
v___x_1160_ = lean_usize_land(v_x_1155_, v___x_1159_);
v_j_1161_ = lean_usize_to_nat(v___x_1160_);
v___x_1162_ = lean_array_get_borrowed(v___x_1158_, v_es_1157_, v_j_1161_);
lean_dec(v_j_1161_);
switch(lean_obj_tag(v___x_1162_))
{
case 0:
{
lean_object* v_key_1163_; uint8_t v___x_1164_; 
v_key_1163_ = lean_ctor_get(v___x_1162_, 0);
v___x_1164_ = lean_expr_eqv(v_x_1156_, v_key_1163_);
return v___x_1164_;
}
case 1:
{
lean_object* v_node_1165_; size_t v___x_1166_; size_t v___x_1167_; 
v_node_1165_ = lean_ctor_get(v___x_1162_, 0);
v___x_1166_ = ((size_t)5ULL);
v___x_1167_ = lean_usize_shift_right(v_x_1155_, v___x_1166_);
v_x_1154_ = v_node_1165_;
v_x_1155_ = v___x_1167_;
goto _start;
}
case 2:
{
uint8_t v___x_1169_; 
v___x_1169_ = 0;
return v___x_1169_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1170_; uint8_t v___x_1171_; size_t v_i_1172_; uint8_t v___x_1173_; 
v_ks_1170_ = lean_ctor_get(v_x_1154_, 0);
v___x_1171_ = 0;
v_i_1172_ = ((size_t)0ULL);
v___x_1173_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_ks_1170_, v_x_1156_, v___x_1171_, v_i_1172_);
return v___x_1173_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg___boxed(lean_object* v_x_1174_, lean_object* v_x_1175_, lean_object* v_x_1176_){
_start:
{
size_t v_x_73663__boxed_1177_; uint8_t v_res_1178_; lean_object* v_r_1179_; 
v_x_73663__boxed_1177_ = lean_unbox_usize(v_x_1175_);
lean_dec(v_x_1175_);
v_res_1178_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1174_, v_x_73663__boxed_1177_, v_x_1176_);
lean_dec_ref(v_x_1176_);
lean_dec_ref(v_x_1174_);
v_r_1179_ = lean_box(v_res_1178_);
return v_r_1179_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(lean_object* v_x_1180_, lean_object* v_x_1181_){
_start:
{
uint64_t v___x_1182_; size_t v___x_1183_; uint8_t v___x_1184_; 
v___x_1182_ = l_Lean_Expr_hash(v_x_1181_);
v___x_1183_ = lean_uint64_to_usize(v___x_1182_);
v___x_1184_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1180_, v___x_1183_, v_x_1181_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg___boxed(lean_object* v_x_1185_, lean_object* v_x_1186_){
_start:
{
uint8_t v_res_1187_; lean_object* v_r_1188_; 
v_res_1187_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_x_1185_, v_x_1186_);
lean_dec_ref(v_x_1186_);
lean_dec_ref(v_x_1185_);
v_r_1188_ = lean_box(v_res_1187_);
return v_r_1188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(lean_object* v_type_1189_, lean_object* v_u_1190_, lean_object* v_instDeclName_1191_, lean_object* v_declName_1192_, lean_object* v_expectedInst_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1206_ = lean_box(0);
lean_inc_n(v_u_1190_, 2);
v___x_1207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1207_, 0, v_u_1190_);
lean_ctor_set(v___x_1207_, 1, v___x_1206_);
v___x_1208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1208_, 0, v_u_1190_);
lean_ctor_set(v___x_1208_, 1, v___x_1207_);
v___x_1209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1209_, 0, v_u_1190_);
lean_ctor_set(v___x_1209_, 1, v___x_1208_);
lean_inc_ref(v___x_1209_);
v___x_1210_ = l_Lean_mkConst(v_instDeclName_1191_, v___x_1209_);
lean_inc_ref_n(v_type_1189_, 3);
v___x_1211_ = l_Lean_mkApp3(v___x_1210_, v_type_1189_, v_type_1189_, v_type_1189_);
v___x_1212_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v___x_1211_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
if (lean_ptr_tag(v___x_1212_) == 0)
{
lean_object* v_a_1213_; lean_object* v___x_1214_; 
v_a_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc_n(v_a_1213_, 2);
lean_dec_ref_known(v___x_1212_, 1);
lean_inc(v_declName_1192_);
v___x_1214_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_1192_, v_a_1213_, v_expectedInst_1193_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
if (lean_ptr_tag(v___x_1214_) == 0)
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
lean_dec_ref_known(v___x_1214_, 1);
v___x_1215_ = l_Lean_mkConst(v_declName_1192_, v___x_1209_);
lean_inc_ref_n(v_type_1189_, 2);
v___x_1216_ = l_Lean_mkApp4(v___x_1215_, v_type_1189_, v_type_1189_, v_type_1189_, v_a_1213_);
v___x_1217_ = l_Lean_Meta_Sym_canon(v___x_1216_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
if (lean_ptr_tag(v___x_1217_) == 0)
{
lean_object* v_a_1218_; lean_object* v___x_1219_; 
v_a_1218_ = lean_ctor_get(v___x_1217_, 0);
lean_inc(v_a_1218_);
lean_dec_ref_known(v___x_1217_, 1);
v___x_1219_ = l_Lean_Meta_Sym_shareCommon(v_a_1218_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
return v___x_1219_;
}
else
{
return v___x_1217_;
}
}
else
{
lean_object* v_a_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1227_; 
lean_dec(v_a_1213_);
lean_dec_ref_known(v___x_1209_, 2);
lean_dec(v_declName_1192_);
lean_dec_ref(v_type_1189_);
v_a_1220_ = lean_ctor_get(v___x_1214_, 0);
v_isSharedCheck_1227_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1222_ = v___x_1214_;
v_isShared_1223_ = v_isSharedCheck_1227_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_a_1220_);
lean_dec(v___x_1214_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1227_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___x_1225_; 
if (v_isShared_1223_ == 0)
{
v___x_1225_ = v___x_1222_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_a_1220_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
return v___x_1225_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_1209_, 2);
lean_dec_ref(v_expectedInst_1193_);
lean_dec(v_declName_1192_);
lean_dec_ref(v_type_1189_);
return v___x_1212_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4___boxed(lean_object** _args){
lean_object* v_type_1228_ = _args[0];
lean_object* v_u_1229_ = _args[1];
lean_object* v_instDeclName_1230_ = _args[2];
lean_object* v_declName_1231_ = _args[3];
lean_object* v_expectedInst_1232_ = _args[4];
lean_object* v___y_1233_ = _args[5];
lean_object* v___y_1234_ = _args[6];
lean_object* v___y_1235_ = _args[7];
lean_object* v___y_1236_ = _args[8];
lean_object* v___y_1237_ = _args[9];
lean_object* v___y_1238_ = _args[10];
lean_object* v___y_1239_ = _args[11];
lean_object* v___y_1240_ = _args[12];
lean_object* v___y_1241_ = _args[13];
lean_object* v___y_1242_ = _args[14];
lean_object* v___y_1243_ = _args[15];
lean_object* v___y_1244_ = _args[16];
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(v_type_1228_, v_u_1229_, v_instDeclName_1230_, v_declName_1231_, v_expectedInst_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0(lean_object* v_a_1246_, lean_object* v_s_1247_){
_start:
{
lean_object* v_toRing_1248_; lean_object* v_invFn_x3f_1249_; lean_object* v_divFn_x3f_1250_; lean_object* v_zpowFn_x3f_1251_; lean_object* v_semiringId_x3f_1252_; lean_object* v_commSemiringInst_1253_; lean_object* v_commRingInst_1254_; lean_object* v_noZeroDivInst_x3f_1255_; lean_object* v_fieldInst_x3f_1256_; lean_object* v_powIdentityInst_x3f_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1289_; 
v_toRing_1248_ = lean_ctor_get(v_s_1247_, 0);
v_invFn_x3f_1249_ = lean_ctor_get(v_s_1247_, 1);
v_divFn_x3f_1250_ = lean_ctor_get(v_s_1247_, 2);
v_zpowFn_x3f_1251_ = lean_ctor_get(v_s_1247_, 3);
v_semiringId_x3f_1252_ = lean_ctor_get(v_s_1247_, 4);
v_commSemiringInst_1253_ = lean_ctor_get(v_s_1247_, 5);
v_commRingInst_1254_ = lean_ctor_get(v_s_1247_, 6);
v_noZeroDivInst_x3f_1255_ = lean_ctor_get(v_s_1247_, 7);
v_fieldInst_x3f_1256_ = lean_ctor_get(v_s_1247_, 8);
v_powIdentityInst_x3f_1257_ = lean_ctor_get(v_s_1247_, 9);
v_isSharedCheck_1289_ = !lean_is_exclusive(v_s_1247_);
if (v_isSharedCheck_1289_ == 0)
{
v___x_1259_ = v_s_1247_;
v_isShared_1260_ = v_isSharedCheck_1289_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_powIdentityInst_x3f_1257_);
lean_inc(v_fieldInst_x3f_1256_);
lean_inc(v_noZeroDivInst_x3f_1255_);
lean_inc(v_commRingInst_1254_);
lean_inc(v_commSemiringInst_1253_);
lean_inc(v_semiringId_x3f_1252_);
lean_inc(v_zpowFn_x3f_1251_);
lean_inc(v_divFn_x3f_1250_);
lean_inc(v_invFn_x3f_1249_);
lean_inc(v_toRing_1248_);
lean_dec(v_s_1247_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1289_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v_id_1261_; lean_object* v_type_1262_; lean_object* v_u_1263_; lean_object* v_ringInst_1264_; lean_object* v_semiringInst_1265_; lean_object* v_charInst_x3f_1266_; uint8_t v_symbolicChar_1267_; lean_object* v_addFn_x3f_1268_; lean_object* v_subFn_x3f_1269_; lean_object* v_negFn_x3f_1270_; lean_object* v_powFn_x3f_1271_; lean_object* v_intCastFn_x3f_1272_; lean_object* v_natCastFn_x3f_1273_; lean_object* v_natSMulFn_x3f_1274_; lean_object* v_intSMulFn_x3f_1275_; lean_object* v_one_x3f_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1287_; 
v_id_1261_ = lean_ctor_get(v_toRing_1248_, 0);
v_type_1262_ = lean_ctor_get(v_toRing_1248_, 1);
v_u_1263_ = lean_ctor_get(v_toRing_1248_, 2);
v_ringInst_1264_ = lean_ctor_get(v_toRing_1248_, 3);
v_semiringInst_1265_ = lean_ctor_get(v_toRing_1248_, 4);
v_charInst_x3f_1266_ = lean_ctor_get(v_toRing_1248_, 5);
v_symbolicChar_1267_ = lean_ctor_get_uint8(v_toRing_1248_, sizeof(void*)*16);
v_addFn_x3f_1268_ = lean_ctor_get(v_toRing_1248_, 6);
v_subFn_x3f_1269_ = lean_ctor_get(v_toRing_1248_, 8);
v_negFn_x3f_1270_ = lean_ctor_get(v_toRing_1248_, 9);
v_powFn_x3f_1271_ = lean_ctor_get(v_toRing_1248_, 10);
v_intCastFn_x3f_1272_ = lean_ctor_get(v_toRing_1248_, 11);
v_natCastFn_x3f_1273_ = lean_ctor_get(v_toRing_1248_, 12);
v_natSMulFn_x3f_1274_ = lean_ctor_get(v_toRing_1248_, 13);
v_intSMulFn_x3f_1275_ = lean_ctor_get(v_toRing_1248_, 14);
v_one_x3f_1276_ = lean_ctor_get(v_toRing_1248_, 15);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_toRing_1248_);
if (v_isSharedCheck_1287_ == 0)
{
lean_object* v_unused_1288_; 
v_unused_1288_ = lean_ctor_get(v_toRing_1248_, 7);
lean_dec(v_unused_1288_);
v___x_1278_ = v_toRing_1248_;
v_isShared_1279_ = v_isSharedCheck_1287_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_one_x3f_1276_);
lean_inc(v_intSMulFn_x3f_1275_);
lean_inc(v_natSMulFn_x3f_1274_);
lean_inc(v_natCastFn_x3f_1273_);
lean_inc(v_intCastFn_x3f_1272_);
lean_inc(v_powFn_x3f_1271_);
lean_inc(v_negFn_x3f_1270_);
lean_inc(v_subFn_x3f_1269_);
lean_inc(v_addFn_x3f_1268_);
lean_inc(v_charInst_x3f_1266_);
lean_inc(v_semiringInst_1265_);
lean_inc(v_ringInst_1264_);
lean_inc(v_u_1263_);
lean_inc(v_type_1262_);
lean_inc(v_id_1261_);
lean_dec(v_toRing_1248_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1287_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1280_; lean_object* v___x_1282_; 
v___x_1280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1280_, 0, v_a_1246_);
if (v_isShared_1279_ == 0)
{
lean_ctor_set(v___x_1278_, 7, v___x_1280_);
v___x_1282_ = v___x_1278_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_id_1261_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v_type_1262_);
lean_ctor_set(v_reuseFailAlloc_1286_, 2, v_u_1263_);
lean_ctor_set(v_reuseFailAlloc_1286_, 3, v_ringInst_1264_);
lean_ctor_set(v_reuseFailAlloc_1286_, 4, v_semiringInst_1265_);
lean_ctor_set(v_reuseFailAlloc_1286_, 5, v_charInst_x3f_1266_);
lean_ctor_set(v_reuseFailAlloc_1286_, 6, v_addFn_x3f_1268_);
lean_ctor_set(v_reuseFailAlloc_1286_, 7, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1286_, 8, v_subFn_x3f_1269_);
lean_ctor_set(v_reuseFailAlloc_1286_, 9, v_negFn_x3f_1270_);
lean_ctor_set(v_reuseFailAlloc_1286_, 10, v_powFn_x3f_1271_);
lean_ctor_set(v_reuseFailAlloc_1286_, 11, v_intCastFn_x3f_1272_);
lean_ctor_set(v_reuseFailAlloc_1286_, 12, v_natCastFn_x3f_1273_);
lean_ctor_set(v_reuseFailAlloc_1286_, 13, v_natSMulFn_x3f_1274_);
lean_ctor_set(v_reuseFailAlloc_1286_, 14, v_intSMulFn_x3f_1275_);
lean_ctor_set(v_reuseFailAlloc_1286_, 15, v_one_x3f_1276_);
lean_ctor_set_uint8(v_reuseFailAlloc_1286_, sizeof(void*)*16, v_symbolicChar_1267_);
v___x_1282_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___x_1284_; 
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 0, v___x_1282_);
v___x_1284_ = v___x_1259_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v_invFn_x3f_1249_);
lean_ctor_set(v_reuseFailAlloc_1285_, 2, v_divFn_x3f_1250_);
lean_ctor_set(v_reuseFailAlloc_1285_, 3, v_zpowFn_x3f_1251_);
lean_ctor_set(v_reuseFailAlloc_1285_, 4, v_semiringId_x3f_1252_);
lean_ctor_set(v_reuseFailAlloc_1285_, 5, v_commSemiringInst_1253_);
lean_ctor_set(v_reuseFailAlloc_1285_, 6, v_commRingInst_1254_);
lean_ctor_set(v_reuseFailAlloc_1285_, 7, v_noZeroDivInst_x3f_1255_);
lean_ctor_set(v_reuseFailAlloc_1285_, 8, v_fieldInst_x3f_1256_);
lean_ctor_set(v_reuseFailAlloc_1285_, 9, v_powIdentityInst_x3f_1257_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v___x_1314_; 
v___x_1314_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1314_) == 0)
{
lean_object* v_a_1315_; lean_object* v___x_1317_; uint8_t v_isShared_1318_; uint8_t v_isSharedCheck_1358_; 
v_a_1315_ = lean_ctor_get(v___x_1314_, 0);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1314_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1317_ = v___x_1314_;
v_isShared_1318_ = v_isSharedCheck_1358_;
goto v_resetjp_1316_;
}
else
{
lean_inc(v_a_1315_);
lean_dec(v___x_1314_);
v___x_1317_ = lean_box(0);
v_isShared_1318_ = v_isSharedCheck_1358_;
goto v_resetjp_1316_;
}
v_resetjp_1316_:
{
lean_object* v_toRing_1319_; lean_object* v_mulFn_x3f_1320_; 
v_toRing_1319_ = lean_ctor_get(v_a_1315_, 0);
lean_inc_ref(v_toRing_1319_);
lean_dec(v_a_1315_);
v_mulFn_x3f_1320_ = lean_ctor_get(v_toRing_1319_, 7);
if (lean_obj_tag(v_mulFn_x3f_1320_) == 1)
{
lean_object* v_val_1321_; lean_object* v___x_1323_; 
lean_inc_ref(v_mulFn_x3f_1320_);
lean_dec_ref(v_toRing_1319_);
v_val_1321_ = lean_ctor_get(v_mulFn_x3f_1320_, 0);
lean_inc(v_val_1321_);
lean_dec_ref_known(v_mulFn_x3f_1320_, 1);
if (v_isShared_1318_ == 0)
{
lean_ctor_set(v___x_1317_, 0, v_val_1321_);
v___x_1323_ = v___x_1317_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_val_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
else
{
lean_object* v_type_1325_; lean_object* v_u_1326_; lean_object* v_semiringInst_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v_expectedInst_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
lean_del_object(v___x_1317_);
v_type_1325_ = lean_ctor_get(v_toRing_1319_, 1);
lean_inc_ref_n(v_type_1325_, 3);
v_u_1326_ = lean_ctor_get(v_toRing_1319_, 2);
lean_inc_n(v_u_1326_, 2);
v_semiringInst_1327_ = lean_ctor_get(v_toRing_1319_, 4);
lean_inc_ref(v_semiringInst_1327_);
lean_dec_ref(v_toRing_1319_);
v___x_1328_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__1));
v___x_1329_ = lean_box(0);
v___x_1330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1330_, 0, v_u_1326_);
lean_ctor_set(v___x_1330_, 1, v___x_1329_);
lean_inc_ref(v___x_1330_);
v___x_1331_ = l_Lean_mkConst(v___x_1328_, v___x_1330_);
v___x_1332_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4));
v___x_1333_ = l_Lean_mkConst(v___x_1332_, v___x_1330_);
v___x_1334_ = l_Lean_mkAppB(v___x_1333_, v_type_1325_, v_semiringInst_1327_);
v_expectedInst_1335_ = l_Lean_mkAppB(v___x_1331_, v_type_1325_, v___x_1334_);
v___x_1336_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__5));
v___x_1337_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20));
v___x_1338_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(v_type_1325_, v_u_1326_, v___x_1336_, v___x_1337_, v_expectedInst_1335_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1338_) == 0)
{
lean_object* v_a_1339_; lean_object* v___f_1340_; lean_object* v___x_1341_; 
v_a_1339_ = lean_ctor_get(v___x_1338_, 0);
lean_inc_n(v_a_1339_, 2);
lean_dec_ref_known(v___x_1338_, 1);
v___f_1340_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0), 2, 1);
lean_closure_set(v___f_1340_, 0, v_a_1339_);
v___x_1341_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_1340_, v___y_1302_, v___y_1308_);
if (lean_ptr_tag(v___x_1341_) == 0)
{
lean_object* v___x_1343_; uint8_t v_isShared_1344_; uint8_t v_isSharedCheck_1348_; 
v_isSharedCheck_1348_ = !lean_is_exclusive(v___x_1341_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; 
v_unused_1349_ = lean_ctor_get(v___x_1341_, 0);
lean_dec(v_unused_1349_);
v___x_1343_ = v___x_1341_;
v_isShared_1344_ = v_isSharedCheck_1348_;
goto v_resetjp_1342_;
}
else
{
lean_dec(v___x_1341_);
v___x_1343_ = lean_box(0);
v_isShared_1344_ = v_isSharedCheck_1348_;
goto v_resetjp_1342_;
}
v_resetjp_1342_:
{
lean_object* v___x_1346_; 
if (v_isShared_1344_ == 0)
{
lean_ctor_set(v___x_1343_, 0, v_a_1339_);
v___x_1346_ = v___x_1343_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_a_1339_);
v___x_1346_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
return v___x_1346_;
}
}
}
else
{
lean_object* v_a_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1357_; 
lean_dec(v_a_1339_);
v_a_1350_ = lean_ctor_get(v___x_1341_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v___x_1341_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1352_ = v___x_1341_;
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_a_1350_);
lean_dec(v___x_1341_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1355_; 
if (v_isShared_1353_ == 0)
{
v___x_1355_ = v___x_1352_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_a_1350_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
}
else
{
return v___x_1338_;
}
}
}
}
else
{
lean_object* v_a_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1366_; 
v_a_1359_ = lean_ctor_get(v___x_1314_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___x_1314_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1361_ = v___x_1314_;
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_a_1359_);
lean_dec(v___x_1314_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1364_; 
if (v_isShared_1362_ == 0)
{
v___x_1364_ = v___x_1361_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_a_1359_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___boxed(lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
lean_object* v_res_1379_; 
v_res_1379_ = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1367_);
return v_res_1379_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = lean_unsigned_to_nat(0u);
v___x_1383_ = lean_nat_to_int(v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(lean_object* v_k_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v___x_1402_; 
v___x_1402_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
if (lean_ptr_tag(v___x_1402_) == 0)
{
lean_object* v_a_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1463_; 
v_a_1403_ = lean_ctor_get(v___x_1402_, 0);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1402_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1405_ = v___x_1402_;
v_isShared_1406_ = v_isSharedCheck_1463_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_a_1403_);
lean_dec(v___x_1402_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1463_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v_toRing_1407_; lean_object* v_type_1408_; lean_object* v_u_1409_; lean_object* v_semiringInst_1410_; lean_object* v___x_1411_; lean_object* v_n_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v_ofNatInst_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
v_toRing_1407_ = lean_ctor_get(v_a_1403_, 0);
lean_inc_ref(v_toRing_1407_);
lean_dec(v_a_1403_);
v_type_1408_ = lean_ctor_get(v_toRing_1407_, 1);
lean_inc_ref_n(v_type_1408_, 2);
v_u_1409_ = lean_ctor_get(v_toRing_1407_, 2);
lean_inc(v_u_1409_);
v_semiringInst_1410_ = lean_ctor_get(v_toRing_1407_, 4);
lean_inc_ref(v_semiringInst_1410_);
lean_dec_ref(v_toRing_1407_);
v___x_1411_ = lean_nat_abs(v_k_1389_);
v_n_1412_ = l_Lean_mkRawNatLit(v___x_1411_);
v___x_1413_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__0));
v___x_1414_ = lean_box(0);
v___x_1415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1415_, 0, v_u_1409_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
lean_inc_ref(v___x_1415_);
v___x_1447_ = l_Lean_mkConst(v___x_1413_, v___x_1415_);
lean_inc_ref(v_n_1412_);
v___x_1448_ = l_Lean_mkAppB(v___x_1447_, v_type_1408_, v_n_1412_);
v___x_1449_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1448_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
if (lean_ptr_tag(v___x_1449_) == 0)
{
lean_object* v_a_1450_; 
v_a_1450_ = lean_ctor_get(v___x_1449_, 0);
lean_inc(v_a_1450_);
lean_dec_ref_known(v___x_1449_, 1);
if (lean_obj_tag(v_a_1450_) == 1)
{
lean_object* v_val_1451_; 
lean_dec_ref(v_semiringInst_1410_);
v_val_1451_ = lean_ctor_get(v_a_1450_, 0);
lean_inc(v_val_1451_);
lean_dec_ref_known(v_a_1450_, 1);
v_ofNatInst_1417_ = v_val_1451_;
v___y_1418_ = v___y_1390_;
v___y_1419_ = v___y_1391_;
v___y_1420_ = v___y_1392_;
v___y_1421_ = v___y_1393_;
v___y_1422_ = v___y_1394_;
v___y_1423_ = v___y_1395_;
v___y_1424_ = v___y_1396_;
v___y_1425_ = v___y_1397_;
v___y_1426_ = v___y_1398_;
v___y_1427_ = v___y_1399_;
v___y_1428_ = v___y_1400_;
goto v___jp_1416_;
}
else
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; 
lean_dec(v_a_1450_);
v___x_1452_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2));
lean_inc_ref(v___x_1415_);
v___x_1453_ = l_Lean_mkConst(v___x_1452_, v___x_1415_);
lean_inc_ref(v_n_1412_);
lean_inc_ref(v_type_1408_);
v___x_1454_ = l_Lean_mkApp3(v___x_1453_, v_type_1408_, v_semiringInst_1410_, v_n_1412_);
v_ofNatInst_1417_ = v___x_1454_;
v___y_1418_ = v___y_1390_;
v___y_1419_ = v___y_1391_;
v___y_1420_ = v___y_1392_;
v___y_1421_ = v___y_1393_;
v___y_1422_ = v___y_1394_;
v___y_1423_ = v___y_1395_;
v___y_1424_ = v___y_1396_;
v___y_1425_ = v___y_1397_;
v___y_1426_ = v___y_1398_;
v___y_1427_ = v___y_1399_;
v___y_1428_ = v___y_1400_;
goto v___jp_1416_;
}
}
else
{
lean_object* v_a_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1462_; 
lean_dec_ref_known(v___x_1415_, 2);
lean_dec_ref(v_n_1412_);
lean_dec_ref(v_semiringInst_1410_);
lean_dec_ref(v_type_1408_);
lean_del_object(v___x_1405_);
v_a_1455_ = lean_ctor_get(v___x_1449_, 0);
v_isSharedCheck_1462_ = !lean_is_exclusive(v___x_1449_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1457_ = v___x_1449_;
v_isShared_1458_ = v_isSharedCheck_1462_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_a_1455_);
lean_dec(v___x_1449_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1462_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___x_1460_; 
if (v_isShared_1458_ == 0)
{
v___x_1460_ = v___x_1457_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v_a_1455_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
v___jp_1416_:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v_e_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1429_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_1430_ = l_Lean_mkConst(v___x_1429_, v___x_1415_);
v_e_1431_ = l_Lean_mkApp3(v___x_1430_, v_type_1408_, v_n_1412_, v_ofNatInst_1417_);
v___x_1432_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1);
v___x_1433_ = lean_int_dec_lt(v_k_1389_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1435_; 
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 0, v_e_1431_);
v___x_1435_ = v___x_1405_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_e_1431_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
return v___x_1435_;
}
}
else
{
lean_object* v___x_1437_; 
lean_del_object(v___x_1405_);
v___x_1437_ = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
if (lean_ptr_tag(v___x_1437_) == 0)
{
lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1446_; 
v_a_1438_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1440_ = v___x_1437_;
v_isShared_1441_ = v_isSharedCheck_1446_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1437_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1446_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v___x_1444_; 
v___x_1442_ = l_Lean_Expr_app___override(v_a_1438_, v_e_1431_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 0, v___x_1442_);
v___x_1444_ = v___x_1440_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1442_);
v___x_1444_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
return v___x_1444_;
}
}
}
else
{
lean_dec_ref(v_e_1431_);
return v___x_1437_;
}
}
}
}
}
else
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1471_; 
v_a_1464_ = lean_ctor_get(v___x_1402_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1402_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1466_ = v___x_1402_;
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1402_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_a_1464_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___boxed(lean_object* v_k_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v_k_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec(v_k_1472_);
return v_res_1485_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3(void){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1493_ = lean_unsigned_to_nat(1u);
v___x_1494_ = lean_nat_to_int(v___x_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(lean_object* v_e_1519_, lean_object* v_inst_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_){
_start:
{
lean_object* v___f_1537_; lean_object* v___x_1538_; 
lean_inc_ref(v_a_1521_);
v___f_1537_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___lam__0), 2, 1);
lean_closure_set(v___f_1537_, 0, v_a_1521_);
v___x_1538_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(v_inst_1520_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1538_) == 0)
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1794_; 
v_a_1539_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1794_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1794_ == 0)
{
v___x_1541_ = v___x_1538_;
v_isShared_1542_ = v_isSharedCheck_1794_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1538_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1794_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
uint8_t v___x_1543_; 
v___x_1543_ = lean_unbox(v_a_1539_);
lean_dec(v_a_1539_);
if (v___x_1543_ == 0)
{
lean_object* v___x_1544_; lean_object* v___x_1546_; 
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v___x_1544_ = lean_box(0);
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 0, v___x_1544_);
v___x_1546_ = v___x_1541_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v___x_1544_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
return v___x_1546_;
}
}
else
{
lean_object* v___x_1548_; 
lean_del_object(v___x_1541_);
v___x_1548_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1548_) == 0)
{
lean_object* v_a_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1785_; 
v_a_1549_ = lean_ctor_get(v___x_1548_, 0);
v_isSharedCheck_1785_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1551_ = v___x_1548_;
v_isShared_1552_ = v_isSharedCheck_1785_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_a_1549_);
lean_dec(v___x_1548_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1785_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v_fieldInst_x3f_1553_; 
v_fieldInst_x3f_1553_ = lean_ctor_get(v_a_1549_, 8);
lean_inc(v_fieldInst_x3f_1553_);
if (lean_obj_tag(v_fieldInst_x3f_1553_) == 1)
{
lean_object* v_toRing_1554_; lean_object* v_val_1555_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___x_1576_; 
lean_del_object(v___x_1551_);
v_toRing_1554_ = lean_ctor_get(v_a_1549_, 0);
lean_inc_ref(v_toRing_1554_);
lean_dec(v_a_1549_);
v_val_1555_ = lean_ctor_get(v_fieldInst_x3f_1553_, 0);
lean_inc(v_val_1555_);
lean_dec_ref_known(v_fieldInst_x3f_1553_, 1);
v___x_1576_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1522_, v_a_1523_, v_a_1531_);
if (lean_ptr_tag(v___x_1576_) == 0)
{
lean_object* v_a_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1772_; 
v_a_1577_ = lean_ctor_get(v___x_1576_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1579_ = v___x_1576_;
v_isShared_1580_ = v_isSharedCheck_1772_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_a_1577_);
lean_dec(v___x_1576_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1772_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v_invSet_1581_; uint8_t v___x_1582_; 
v_invSet_1581_ = lean_ctor_get(v_a_1577_, 7);
lean_inc_ref(v_invSet_1581_);
lean_dec(v_a_1577_);
v___x_1582_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_invSet_1581_, v_a_1521_);
lean_dec_ref(v_invSet_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; 
lean_del_object(v___x_1579_);
v___x_1583_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_1537_, v_a_1522_, v_a_1523_);
if (lean_ptr_tag(v___x_1583_) == 0)
{
lean_object* v___x_1584_; 
lean_dec_ref_known(v___x_1583_, 1);
lean_inc_ref(v_a_1521_);
v___x_1584_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1584_) == 0)
{
lean_object* v_a_1585_; 
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v___x_1584_, 1);
if (lean_obj_tag(v_a_1585_) == 1)
{
lean_object* v_val_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; uint8_t v___x_1589_; 
v_val_1586_ = lean_ctor_get(v_a_1585_, 0);
lean_inc(v_val_1586_);
lean_dec_ref_known(v_a_1585_, 1);
v___x_1587_ = lean_unsigned_to_nat(0u);
v___x_1588_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1);
v___x_1589_ = lean_int_dec_eq(v_val_1586_, v___x_1588_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1590_; 
v___x_1590_ = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1590_) == 0)
{
lean_object* v_a_1591_; uint8_t v___x_1592_; 
v_a_1591_ = lean_ctor_get(v___x_1590_, 0);
lean_inc(v_a_1591_);
lean_dec_ref_known(v___x_1590_, 1);
v___x_1592_ = lean_unbox(v_a_1591_);
lean_dec(v_a_1591_);
if (v___x_1592_ == 0)
{
lean_dec(v_val_1586_);
lean_dec_ref(v_e_1519_);
v___y_1557_ = v_a_1523_;
v___y_1558_ = v_a_1524_;
v___y_1559_ = v_a_1525_;
v___y_1560_ = v_a_1526_;
v___y_1561_ = v_a_1527_;
v___y_1562_ = v_a_1528_;
v___y_1563_ = v_a_1529_;
v___y_1564_ = v_a_1530_;
v___y_1565_ = v_a_1531_;
v___y_1566_ = v_a_1532_;
goto v___jp_1556_;
}
else
{
lean_object* v___x_1593_; 
v___x_1593_ = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1593_) == 0)
{
lean_object* v_a_1594_; lean_object* v_fst_1595_; lean_object* v_snd_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1726_; 
v_a_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_a_1594_);
lean_dec_ref_known(v___x_1593_, 1);
v_fst_1595_ = lean_ctor_get(v_a_1594_, 0);
v_snd_1596_ = lean_ctor_get(v_a_1594_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_a_1594_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1598_ = v_a_1594_;
v_isShared_1599_ = v_isSharedCheck_1726_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_snd_1596_);
lean_inc(v_fst_1595_);
lean_dec(v_a_1594_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1726_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_nat_dec_eq(v_snd_1596_, v___x_1587_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; lean_object* v___x_1602_; uint8_t v___x_1603_; 
lean_inc(v_snd_1596_);
v___x_1601_ = lean_nat_to_int(v_snd_1596_);
v___x_1602_ = lean_int_emod(v_val_1586_, v___x_1601_);
lean_dec(v___x_1601_);
v___x_1603_ = lean_int_dec_eq(v___x_1602_, v___x_1588_);
lean_dec(v___x_1602_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; 
v___x_1604_ = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1604_) == 0)
{
lean_object* v_a_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v_a_1605_ = lean_ctor_get(v___x_1604_, 0);
lean_inc(v_a_1605_);
lean_dec_ref_known(v___x_1604_, 1);
v___x_1606_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3);
v___x_1607_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1606_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1607_) == 0)
{
lean_object* v_a_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v_a_1608_ = lean_ctor_get(v___x_1607_, 0);
lean_inc(v_a_1608_);
lean_dec_ref_known(v___x_1607_, 1);
v___x_1609_ = l_Lean_mkAppB(v_a_1605_, v_a_1521_, v_e_1519_);
v___x_1610_ = l_Lean_Meta_mkEq(v___x_1609_, v_a_1608_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1610_) == 0)
{
lean_object* v_a_1611_; lean_object* v_type_1612_; lean_object* v_u_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1617_; 
v_a_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_a_1611_);
lean_dec_ref_known(v___x_1610_, 1);
v_type_1612_ = lean_ctor_get(v_toRing_1554_, 1);
lean_inc_ref(v_type_1612_);
v_u_1613_ = lean_ctor_get(v_toRing_1554_, 2);
lean_inc(v_u_1613_);
lean_dec_ref(v_toRing_1554_);
v___x_1614_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5));
v___x_1615_ = lean_box(0);
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 1);
lean_ctor_set(v___x_1598_, 1, v___x_1615_);
lean_ctor_set(v___x_1598_, 0, v_u_1613_);
v___x_1617_ = v___x_1598_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_u_1613_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v___x_1615_);
v___x_1617_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1618_ = l_Lean_mkConst(v___x_1614_, v___x_1617_);
v___x_1619_ = l_Lean_mkNatLit(v_snd_1596_);
v___x_1620_ = l_Lean_mkIntLit(v_val_1586_);
lean_dec(v_val_1586_);
v___x_1621_ = l_Lean_eagerReflBoolTrue;
v___x_1622_ = l_Lean_mkApp6(v___x_1618_, v_type_1612_, v___x_1619_, v_val_1555_, v_fst_1595_, v___x_1620_, v___x_1621_);
v___x_1623_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_a_1611_, v___x_1622_, v_a_1523_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1623_) == 0)
{
lean_dec_ref_known(v___x_1623_, 1);
goto v___jp_1534_;
}
else
{
return v___x_1623_;
}
}
}
else
{
lean_object* v_a_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1632_; 
lean_del_object(v___x_1598_);
lean_dec(v_snd_1596_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
v_a_1625_ = lean_ctor_get(v___x_1610_, 0);
v_isSharedCheck_1632_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1627_ = v___x_1610_;
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_a_1625_);
lean_dec(v___x_1610_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1632_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1630_; 
if (v_isShared_1628_ == 0)
{
v___x_1630_ = v___x_1627_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_a_1625_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
}
else
{
lean_object* v_a_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1640_; 
lean_dec(v_a_1605_);
lean_del_object(v___x_1598_);
lean_dec(v_snd_1596_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1633_ = lean_ctor_get(v___x_1607_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v___x_1607_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1635_ = v___x_1607_;
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_a_1633_);
lean_dec(v___x_1607_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_a_1633_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
return v___x_1638_;
}
}
}
}
else
{
lean_object* v_a_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1648_; 
lean_del_object(v___x_1598_);
lean_dec(v_snd_1596_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1641_ = lean_ctor_get(v___x_1604_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v___x_1604_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1643_ = v___x_1604_;
v_isShared_1644_ = v_isSharedCheck_1648_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_a_1641_);
lean_dec(v___x_1604_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1648_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v___x_1646_; 
if (v_isShared_1644_ == 0)
{
v___x_1646_ = v___x_1643_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_a_1641_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
}
else
{
lean_object* v___x_1649_; 
lean_dec_ref(v_a_1521_);
v___x_1649_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1588_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1649_) == 0)
{
lean_object* v_a_1650_; lean_object* v___x_1651_; 
v_a_1650_ = lean_ctor_get(v___x_1649_, 0);
lean_inc(v_a_1650_);
lean_dec_ref_known(v___x_1649_, 1);
v___x_1651_ = l_Lean_Meta_mkEq(v_e_1519_, v_a_1650_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1651_) == 0)
{
lean_object* v_a_1652_; lean_object* v_type_1653_; lean_object* v_u_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1658_; 
v_a_1652_ = lean_ctor_get(v___x_1651_, 0);
lean_inc(v_a_1652_);
lean_dec_ref_known(v___x_1651_, 1);
v_type_1653_ = lean_ctor_get(v_toRing_1554_, 1);
lean_inc_ref(v_type_1653_);
v_u_1654_ = lean_ctor_get(v_toRing_1554_, 2);
lean_inc(v_u_1654_);
lean_dec_ref(v_toRing_1554_);
v___x_1655_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7));
v___x_1656_ = lean_box(0);
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 1);
lean_ctor_set(v___x_1598_, 1, v___x_1656_);
lean_ctor_set(v___x_1598_, 0, v_u_1654_);
v___x_1658_ = v___x_1598_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_u_1654_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v___x_1656_);
v___x_1658_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1659_ = l_Lean_mkConst(v___x_1655_, v___x_1658_);
v___x_1660_ = l_Lean_mkNatLit(v_snd_1596_);
v___x_1661_ = l_Lean_mkIntLit(v_val_1586_);
lean_dec(v_val_1586_);
v___x_1662_ = l_Lean_eagerReflBoolTrue;
v___x_1663_ = l_Lean_mkApp6(v___x_1659_, v_type_1653_, v___x_1660_, v_val_1555_, v_fst_1595_, v___x_1661_, v___x_1662_);
v___x_1664_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_a_1652_, v___x_1663_, v_a_1523_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1664_) == 0)
{
lean_dec_ref_known(v___x_1664_, 1);
goto v___jp_1534_;
}
else
{
return v___x_1664_;
}
}
}
else
{
lean_object* v_a_1666_; lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1673_; 
lean_del_object(v___x_1598_);
lean_dec(v_snd_1596_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
v_a_1666_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1668_ = v___x_1651_;
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
else
{
lean_inc(v_a_1666_);
lean_dec(v___x_1651_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v___x_1671_; 
if (v_isShared_1669_ == 0)
{
v___x_1671_ = v___x_1668_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v_a_1666_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
else
{
lean_object* v_a_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1681_; 
lean_del_object(v___x_1598_);
lean_dec(v_snd_1596_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_e_1519_);
v_a_1674_ = lean_ctor_get(v___x_1649_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v___x_1649_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1676_ = v___x_1649_;
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_a_1674_);
lean_dec(v___x_1649_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1679_; 
if (v_isShared_1677_ == 0)
{
v___x_1679_ = v___x_1676_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_a_1674_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
}
}
else
{
lean_object* v___x_1682_; 
lean_dec(v_snd_1596_);
v___x_1682_ = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1682_) == 0)
{
lean_object* v_a_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v_a_1683_ = lean_ctor_get(v___x_1682_, 0);
lean_inc(v_a_1683_);
lean_dec_ref_known(v___x_1682_, 1);
v___x_1684_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3);
v___x_1685_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1684_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1685_) == 0)
{
lean_object* v_a_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v_a_1686_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v___x_1685_, 1);
v___x_1687_ = l_Lean_mkAppB(v_a_1683_, v_a_1521_, v_e_1519_);
v___x_1688_ = l_Lean_Meta_mkEq(v___x_1687_, v_a_1686_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v_type_1690_; lean_object* v_u_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1695_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1689_);
lean_dec_ref_known(v___x_1688_, 1);
v_type_1690_ = lean_ctor_get(v_toRing_1554_, 1);
lean_inc_ref(v_type_1690_);
v_u_1691_ = lean_ctor_get(v_toRing_1554_, 2);
lean_inc(v_u_1691_);
lean_dec_ref(v_toRing_1554_);
v___x_1692_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9));
v___x_1693_ = lean_box(0);
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 1);
lean_ctor_set(v___x_1598_, 1, v___x_1693_);
lean_ctor_set(v___x_1598_, 0, v_u_1691_);
v___x_1695_ = v___x_1598_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_u_1691_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v___x_1693_);
v___x_1695_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1696_ = l_Lean_mkConst(v___x_1692_, v___x_1695_);
v___x_1697_ = l_Lean_mkIntLit(v_val_1586_);
lean_dec(v_val_1586_);
v___x_1698_ = l_Lean_eagerReflBoolTrue;
v___x_1699_ = l_Lean_mkApp5(v___x_1696_, v_type_1690_, v_val_1555_, v_fst_1595_, v___x_1697_, v___x_1698_);
v___x_1700_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_a_1689_, v___x_1699_, v_a_1523_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_dec_ref_known(v___x_1700_, 1);
goto v___jp_1534_;
}
else
{
return v___x_1700_;
}
}
}
else
{
lean_object* v_a_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1709_; 
lean_del_object(v___x_1598_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
v_a_1702_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1709_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1704_ = v___x_1688_;
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_a_1702_);
lean_dec(v___x_1688_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___x_1707_; 
if (v_isShared_1705_ == 0)
{
v___x_1707_ = v___x_1704_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_a_1702_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
}
else
{
lean_object* v_a_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1717_; 
lean_dec(v_a_1683_);
lean_del_object(v___x_1598_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1710_ = lean_ctor_get(v___x_1685_, 0);
v_isSharedCheck_1717_ = !lean_is_exclusive(v___x_1685_);
if (v_isSharedCheck_1717_ == 0)
{
v___x_1712_ = v___x_1685_;
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_a_1710_);
lean_dec(v___x_1685_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1715_; 
if (v_isShared_1713_ == 0)
{
v___x_1715_ = v___x_1712_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v_a_1710_);
v___x_1715_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
return v___x_1715_;
}
}
}
}
else
{
lean_object* v_a_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1725_; 
lean_del_object(v___x_1598_);
lean_dec(v_fst_1595_);
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1718_ = lean_ctor_get(v___x_1682_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v___x_1682_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1720_ = v___x_1682_;
v_isShared_1721_ = v_isSharedCheck_1725_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_a_1718_);
lean_dec(v___x_1682_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1725_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1723_; 
if (v_isShared_1721_ == 0)
{
v___x_1723_ = v___x_1720_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_a_1718_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
}
}
}
}
else
{
lean_object* v_a_1727_; lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1734_; 
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1727_ = lean_ctor_get(v___x_1593_, 0);
v_isSharedCheck_1734_ = !lean_is_exclusive(v___x_1593_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1729_ = v___x_1593_;
v_isShared_1730_ = v_isSharedCheck_1734_;
goto v_resetjp_1728_;
}
else
{
lean_inc(v_a_1727_);
lean_dec(v___x_1593_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1734_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
lean_object* v___x_1732_; 
if (v_isShared_1730_ == 0)
{
v___x_1732_ = v___x_1729_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_a_1727_);
v___x_1732_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
return v___x_1732_;
}
}
}
}
}
else
{
lean_object* v_a_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1742_; 
lean_dec(v_val_1586_);
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1735_ = lean_ctor_get(v___x_1590_, 0);
v_isSharedCheck_1742_ = !lean_is_exclusive(v___x_1590_);
if (v_isSharedCheck_1742_ == 0)
{
v___x_1737_ = v___x_1590_;
v_isShared_1738_ = v_isSharedCheck_1742_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_a_1735_);
lean_dec(v___x_1590_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1742_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1740_; 
if (v_isShared_1738_ == 0)
{
v___x_1740_ = v___x_1737_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1741_; 
v_reuseFailAlloc_1741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1741_, 0, v_a_1735_);
v___x_1740_ = v_reuseFailAlloc_1741_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
return v___x_1740_;
}
}
}
}
else
{
lean_object* v_type_1743_; lean_object* v_u_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_dec(v_val_1586_);
v_type_1743_ = lean_ctor_get(v_toRing_1554_, 1);
lean_inc_ref(v_type_1743_);
v_u_1744_ = lean_ctor_get(v_toRing_1554_, 2);
lean_inc(v_u_1744_);
lean_dec_ref(v_toRing_1554_);
v___x_1745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11));
v___x_1746_ = lean_box(0);
v___x_1747_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1747_, 0, v_u_1744_);
lean_ctor_set(v___x_1747_, 1, v___x_1746_);
v___x_1748_ = l_Lean_mkConst(v___x_1745_, v___x_1747_);
v___x_1749_ = l_Lean_mkAppB(v___x_1748_, v_type_1743_, v_val_1555_);
v___x_1750_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_1519_, v_a_1521_, v___x_1749_, v___x_1582_, v_a_1523_, v_a_1525_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
if (lean_ptr_tag(v___x_1750_) == 0)
{
lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1758_; 
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1750_);
if (v_isSharedCheck_1758_ == 0)
{
lean_object* v_unused_1759_; 
v_unused_1759_ = lean_ctor_get(v___x_1750_, 0);
lean_dec(v_unused_1759_);
v___x_1752_ = v___x_1750_;
v_isShared_1753_ = v_isSharedCheck_1758_;
goto v_resetjp_1751_;
}
else
{
lean_dec(v___x_1750_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1758_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
lean_object* v___x_1754_; lean_object* v___x_1756_; 
v___x_1754_ = lean_box(0);
if (v_isShared_1753_ == 0)
{
lean_ctor_set(v___x_1752_, 0, v___x_1754_);
v___x_1756_ = v___x_1752_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1754_);
v___x_1756_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
return v___x_1756_;
}
}
}
else
{
return v___x_1750_;
}
}
}
else
{
lean_dec(v_a_1585_);
lean_dec_ref(v_e_1519_);
v___y_1557_ = v_a_1523_;
v___y_1558_ = v_a_1524_;
v___y_1559_ = v_a_1525_;
v___y_1560_ = v_a_1526_;
v___y_1561_ = v_a_1527_;
v___y_1562_ = v_a_1528_;
v___y_1563_ = v_a_1529_;
v___y_1564_ = v_a_1530_;
v___y_1565_ = v_a_1531_;
v___y_1566_ = v_a_1532_;
goto v___jp_1556_;
}
}
else
{
lean_object* v_a_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1767_; 
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1760_ = lean_ctor_get(v___x_1584_, 0);
v_isSharedCheck_1767_ = !lean_is_exclusive(v___x_1584_);
if (v_isSharedCheck_1767_ == 0)
{
v___x_1762_ = v___x_1584_;
v_isShared_1763_ = v_isSharedCheck_1767_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_a_1760_);
lean_dec(v___x_1584_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1767_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v___x_1765_; 
if (v_isShared_1763_ == 0)
{
v___x_1765_ = v___x_1762_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v_a_1760_);
v___x_1765_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
return v___x_1765_;
}
}
}
}
else
{
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
return v___x_1583_;
}
}
else
{
lean_object* v___x_1768_; lean_object* v___x_1770_; 
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v___x_1768_ = lean_box(0);
if (v_isShared_1580_ == 0)
{
lean_ctor_set(v___x_1579_, 0, v___x_1768_);
v___x_1770_ = v___x_1579_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1768_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
else
{
lean_object* v_a_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1780_; 
lean_dec(v_val_1555_);
lean_dec_ref(v_toRing_1554_);
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1773_ = lean_ctor_get(v___x_1576_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1775_ = v___x_1576_;
v_isShared_1776_ = v_isSharedCheck_1780_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_a_1773_);
lean_dec(v___x_1576_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1780_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
lean_object* v___x_1778_; 
if (v_isShared_1776_ == 0)
{
v___x_1778_ = v___x_1775_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_a_1773_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
return v___x_1778_;
}
}
}
v___jp_1556_:
{
lean_object* v_type_1567_; lean_object* v_u_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v_type_1567_ = lean_ctor_get(v_toRing_1554_, 1);
lean_inc_ref(v_type_1567_);
v_u_1568_ = lean_ctor_get(v_toRing_1554_, 2);
lean_inc(v_u_1568_);
lean_dec_ref(v_toRing_1554_);
v___x_1569_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2));
v___x_1570_ = lean_box(0);
v___x_1571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1571_, 0, v_u_1568_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
v___x_1572_ = l_Lean_mkConst(v___x_1569_, v___x_1571_);
v___x_1573_ = l_Lean_mkApp3(v___x_1572_, v_type_1567_, v_val_1555_, v_a_1521_);
v___x_1574_ = lean_unsigned_to_nat(0u);
v___x_1575_ = l_Lean_Meta_Grind_pushNewFact(v___x_1573_, v___x_1574_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_);
return v___x_1575_;
}
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1783_; 
lean_dec(v_fieldInst_x3f_1553_);
lean_dec(v_a_1549_);
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v___x_1781_ = lean_box(0);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 0, v___x_1781_);
v___x_1783_ = v___x_1551_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1781_);
v___x_1783_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
return v___x_1783_;
}
}
}
}
else
{
lean_object* v_a_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1793_; 
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1786_ = lean_ctor_get(v___x_1548_, 0);
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1788_ = v___x_1548_;
v_isShared_1789_ = v_isSharedCheck_1793_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_a_1786_);
lean_dec(v___x_1548_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1793_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v___x_1791_; 
if (v_isShared_1789_ == 0)
{
v___x_1791_ = v___x_1788_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_a_1786_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
}
}
}
}
else
{
lean_object* v_a_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1802_; 
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_a_1521_);
lean_dec_ref(v_e_1519_);
v_a_1795_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1802_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1797_ = v___x_1538_;
v_isShared_1798_ = v_isSharedCheck_1802_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_a_1795_);
lean_dec(v___x_1538_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1802_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
lean_object* v___x_1800_; 
if (v_isShared_1798_ == 0)
{
v___x_1800_ = v___x_1797_;
goto v_reusejp_1799_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v_a_1795_);
v___x_1800_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1799_;
}
v_reusejp_1799_:
{
return v___x_1800_;
}
}
}
v___jp_1534_:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = lean_box(0);
v___x_1536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1535_);
return v___x_1536_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___boxed(lean_object* v_e_1803_, lean_object* v_inst_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_){
_start:
{
lean_object* v_res_1818_; 
v_res_1818_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(v_e_1803_, v_inst_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_);
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
lean_dec(v_a_1814_);
lean_dec_ref(v_a_1813_);
lean_dec(v_a_1812_);
lean_dec_ref(v_a_1811_);
lean_dec(v_a_1810_);
lean_dec_ref(v_a_1809_);
lean_dec(v_a_1808_);
lean_dec(v_a_1807_);
lean_dec_ref(v_a_1806_);
lean_dec_ref(v_inst_1804_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0(lean_object* v_00_u03b2_1819_, lean_object* v_x_1820_, lean_object* v_x_1821_, lean_object* v_x_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(v_x_1820_, v_x_1821_, v_x_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(lean_object* v_00_u03b2_1824_, lean_object* v_x_1825_, lean_object* v_x_1826_){
_start:
{
uint8_t v___x_1827_; 
v___x_1827_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_x_1825_, v_x_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___boxed(lean_object* v_00_u03b2_1828_, lean_object* v_x_1829_, lean_object* v_x_1830_){
_start:
{
uint8_t v_res_1831_; lean_object* v_r_1832_; 
v_res_1831_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(v_00_u03b2_1828_, v_x_1829_, v_x_1830_);
lean_dec_ref(v_x_1830_);
lean_dec_ref(v_x_1829_);
v_r_1832_ = lean_box(v_res_1831_);
return v_r_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(lean_object* v_00_u03b2_1833_, lean_object* v_x_1834_, size_t v_x_1835_, size_t v_x_1836_, lean_object* v_x_1837_, lean_object* v_x_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_1834_, v_x_1835_, v_x_1836_, v_x_1837_, v_x_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1840_, lean_object* v_x_1841_, lean_object* v_x_1842_, lean_object* v_x_1843_, lean_object* v_x_1844_, lean_object* v_x_1845_){
_start:
{
size_t v_x_74865__boxed_1846_; size_t v_x_74866__boxed_1847_; lean_object* v_res_1848_; 
v_x_74865__boxed_1846_ = lean_unbox_usize(v_x_1842_);
lean_dec(v_x_1842_);
v_x_74866__boxed_1847_ = lean_unbox_usize(v_x_1843_);
lean_dec(v_x_1843_);
v_res_1848_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(v_00_u03b2_1840_, v_x_1841_, v_x_74865__boxed_1846_, v_x_74866__boxed_1847_, v_x_1844_, v_x_1845_);
return v_res_1848_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(lean_object* v_00_u03b2_1849_, lean_object* v_x_1850_, size_t v_x_1851_, lean_object* v_x_1852_){
_start:
{
uint8_t v___x_1853_; 
v___x_1853_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1850_, v_x_1851_, v_x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1854_, lean_object* v_x_1855_, lean_object* v_x_1856_, lean_object* v_x_1857_){
_start:
{
size_t v_x_74882__boxed_1858_; uint8_t v_res_1859_; lean_object* v_r_1860_; 
v_x_74882__boxed_1858_ = lean_unbox_usize(v_x_1856_);
lean_dec(v_x_1856_);
v_res_1859_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(v_00_u03b2_1854_, v_x_1855_, v_x_74882__boxed_1858_, v_x_1857_);
lean_dec_ref(v_x_1857_);
lean_dec_ref(v_x_1855_);
v_r_1860_ = lean_box(v_res_1859_);
return v_r_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1861_, lean_object* v_n_1862_, lean_object* v_k_1863_, lean_object* v_v_1864_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(v_n_1862_, v_k_1863_, v_v_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1866_, size_t v_depth_1867_, lean_object* v_keys_1868_, lean_object* v_vals_1869_, lean_object* v_heq_1870_, lean_object* v_i_1871_, lean_object* v_entries_1872_){
_start:
{
lean_object* v___x_1873_; 
v___x_1873_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_depth_1867_, v_keys_1868_, v_vals_1869_, v_i_1871_, v_entries_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1874_, lean_object* v_depth_1875_, lean_object* v_keys_1876_, lean_object* v_vals_1877_, lean_object* v_heq_1878_, lean_object* v_i_1879_, lean_object* v_entries_1880_){
_start:
{
size_t v_depth_boxed_1881_; lean_object* v_res_1882_; 
v_depth_boxed_1881_ = lean_unbox_usize(v_depth_1875_);
lean_dec(v_depth_1875_);
v_res_1882_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(v_00_u03b2_1874_, v_depth_boxed_1881_, v_keys_1876_, v_vals_1877_, v_heq_1878_, v_i_1879_, v_entries_1880_);
lean_dec_ref(v_vals_1877_);
lean_dec_ref(v_keys_1876_);
return v_res_1882_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1883_, lean_object* v_keys_1884_, lean_object* v_vals_1885_, lean_object* v_heq_1886_, lean_object* v_k_1887_, uint8_t v_miss_1888_, size_t v_i_1889_){
_start:
{
uint8_t v___x_1890_; 
v___x_1890_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_keys_1884_, v_k_1887_, v_miss_1888_, v_i_1889_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1891_, lean_object* v_keys_1892_, lean_object* v_vals_1893_, lean_object* v_heq_1894_, lean_object* v_k_1895_, lean_object* v_miss_1896_, lean_object* v_i_1897_){
_start:
{
uint8_t v_miss_boxed_1898_; size_t v_i_boxed_1899_; uint8_t v_res_1900_; lean_object* v_r_1901_; 
v_miss_boxed_1898_ = lean_unbox(v_miss_1896_);
v_i_boxed_1899_ = lean_unbox_usize(v_i_1897_);
lean_dec(v_i_1897_);
v_res_1900_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(v_00_u03b2_1891_, v_keys_1892_, v_vals_1893_, v_heq_1894_, v_k_1895_, v_miss_boxed_1898_, v_i_boxed_1899_);
lean_dec_ref(v_k_1895_);
lean_dec_ref(v_vals_1893_);
lean_dec_ref(v_keys_1892_);
v_r_1901_ = lean_box(v_res_1900_);
return v_r_1901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_1902_, lean_object* v_x_1903_, lean_object* v_x_1904_, lean_object* v_x_1905_, lean_object* v_x_1906_){
_start:
{
lean_object* v___x_1907_; 
v___x_1907_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(v_x_1903_, v_x_1904_, v_x_1905_, v_x_1906_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0(lean_object* v_size_1908_, lean_object* v_s_1909_){
_start:
{
lean_object* v_toRingState_1910_; lean_object* v_denoteEntries_1911_; lean_object* v_nextId_1912_; lean_object* v_steps_1913_; lean_object* v_queue_1914_; lean_object* v_basis_1915_; lean_object* v_diseqs_1916_; uint8_t v_recheck_1917_; lean_object* v_invSet_1918_; lean_object* v_numEq0_x3f_1919_; uint8_t v_numEq0Updated_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1927_; 
v_toRingState_1910_ = lean_ctor_get(v_s_1909_, 0);
v_denoteEntries_1911_ = lean_ctor_get(v_s_1909_, 1);
v_nextId_1912_ = lean_ctor_get(v_s_1909_, 2);
v_steps_1913_ = lean_ctor_get(v_s_1909_, 3);
v_queue_1914_ = lean_ctor_get(v_s_1909_, 4);
v_basis_1915_ = lean_ctor_get(v_s_1909_, 5);
v_diseqs_1916_ = lean_ctor_get(v_s_1909_, 6);
v_recheck_1917_ = lean_ctor_get_uint8(v_s_1909_, sizeof(void*)*10);
v_invSet_1918_ = lean_ctor_get(v_s_1909_, 7);
v_numEq0_x3f_1919_ = lean_ctor_get(v_s_1909_, 9);
v_numEq0Updated_1920_ = lean_ctor_get_uint8(v_s_1909_, sizeof(void*)*10 + 1);
v_isSharedCheck_1927_ = !lean_is_exclusive(v_s_1909_);
if (v_isSharedCheck_1927_ == 0)
{
lean_object* v_unused_1928_; 
v_unused_1928_ = lean_ctor_get(v_s_1909_, 8);
lean_dec(v_unused_1928_);
v___x_1922_ = v_s_1909_;
v_isShared_1923_ = v_isSharedCheck_1927_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_numEq0_x3f_1919_);
lean_inc(v_invSet_1918_);
lean_inc(v_diseqs_1916_);
lean_inc(v_basis_1915_);
lean_inc(v_queue_1914_);
lean_inc(v_steps_1913_);
lean_inc(v_nextId_1912_);
lean_inc(v_denoteEntries_1911_);
lean_inc(v_toRingState_1910_);
lean_dec(v_s_1909_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1927_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v___x_1925_; 
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 8, v_size_1908_);
v___x_1925_ = v___x_1922_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_toRingState_1910_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_denoteEntries_1911_);
lean_ctor_set(v_reuseFailAlloc_1926_, 2, v_nextId_1912_);
lean_ctor_set(v_reuseFailAlloc_1926_, 3, v_steps_1913_);
lean_ctor_set(v_reuseFailAlloc_1926_, 4, v_queue_1914_);
lean_ctor_set(v_reuseFailAlloc_1926_, 5, v_basis_1915_);
lean_ctor_set(v_reuseFailAlloc_1926_, 6, v_diseqs_1916_);
lean_ctor_set(v_reuseFailAlloc_1926_, 7, v_invSet_1918_);
lean_ctor_set(v_reuseFailAlloc_1926_, 8, v_size_1908_);
lean_ctor_set(v_reuseFailAlloc_1926_, 9, v_numEq0_x3f_1919_);
lean_ctor_set_uint8(v_reuseFailAlloc_1926_, sizeof(void*)*10, v_recheck_1917_);
lean_ctor_set_uint8(v_reuseFailAlloc_1926_, sizeof(void*)*10 + 1, v_numEq0Updated_1920_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(lean_object* v_cls_1932_, lean_object* v_msg_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_){
_start:
{
lean_object* v_ref_1939_; lean_object* v___x_1940_; lean_object* v_a_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1986_; 
v_ref_1939_ = lean_ctor_get(v___y_1936_, 2);
v___x_1940_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_);
v_a_1941_ = lean_ctor_get(v___x_1940_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1940_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1943_ = v___x_1940_;
v_isShared_1944_ = v_isSharedCheck_1986_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_a_1941_);
lean_dec(v___x_1940_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1986_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
lean_object* v___x_1945_; lean_object* v_traceState_1946_; lean_object* v_env_1947_; lean_object* v_nextMacroScope_1948_; lean_object* v_ngen_1949_; lean_object* v_auxDeclNGen_1950_; lean_object* v_cache_1951_; lean_object* v_recordedDeps_1952_; lean_object* v_messages_1953_; lean_object* v_infoState_1954_; lean_object* v_snapshotTasks_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1985_; 
v___x_1945_ = lean_st_ref_take(v___y_1937_);
v_traceState_1946_ = lean_ctor_get(v___x_1945_, 4);
v_env_1947_ = lean_ctor_get(v___x_1945_, 0);
v_nextMacroScope_1948_ = lean_ctor_get(v___x_1945_, 1);
v_ngen_1949_ = lean_ctor_get(v___x_1945_, 2);
v_auxDeclNGen_1950_ = lean_ctor_get(v___x_1945_, 3);
v_cache_1951_ = lean_ctor_get(v___x_1945_, 5);
v_recordedDeps_1952_ = lean_ctor_get(v___x_1945_, 6);
v_messages_1953_ = lean_ctor_get(v___x_1945_, 7);
v_infoState_1954_ = lean_ctor_get(v___x_1945_, 8);
v_snapshotTasks_1955_ = lean_ctor_get(v___x_1945_, 9);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1957_ = v___x_1945_;
v_isShared_1958_ = v_isSharedCheck_1985_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_snapshotTasks_1955_);
lean_inc(v_infoState_1954_);
lean_inc(v_messages_1953_);
lean_inc(v_recordedDeps_1952_);
lean_inc(v_cache_1951_);
lean_inc(v_traceState_1946_);
lean_inc(v_auxDeclNGen_1950_);
lean_inc(v_ngen_1949_);
lean_inc(v_nextMacroScope_1948_);
lean_inc(v_env_1947_);
lean_dec(v___x_1945_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1985_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
uint64_t v_tid_1959_; lean_object* v_traces_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1984_; 
v_tid_1959_ = lean_ctor_get_uint64(v_traceState_1946_, sizeof(void*)*1);
v_traces_1960_ = lean_ctor_get(v_traceState_1946_, 0);
v_isSharedCheck_1984_ = !lean_is_exclusive(v_traceState_1946_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1962_ = v_traceState_1946_;
v_isShared_1963_ = v_isSharedCheck_1984_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_traces_1960_);
lean_dec(v_traceState_1946_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1984_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; double v___x_1966_; uint8_t v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1975_; 
v___x_1964_ = lean_box(0);
v___x_1965_ = lean_box(0);
v___x_1966_ = lean_float_of_bits(0ULL);
v___x_1967_ = 0;
v___x_1968_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_1969_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1969_, 0, v_cls_1932_);
lean_ctor_set(v___x_1969_, 1, v___x_1965_);
lean_ctor_set(v___x_1969_, 2, v___x_1968_);
lean_ctor_set_float(v___x_1969_, sizeof(void*)*3, v___x_1966_);
lean_ctor_set_float(v___x_1969_, sizeof(void*)*3 + 8, v___x_1966_);
lean_ctor_set_uint8(v___x_1969_, sizeof(void*)*3 + 16, v___x_1967_);
v___x_1970_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_1971_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1969_);
lean_ctor_set(v___x_1971_, 1, v_a_1941_);
lean_ctor_set(v___x_1971_, 2, v___x_1970_);
lean_inc(v_ref_1939_);
v___x_1972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1972_, 0, v_ref_1939_);
lean_ctor_set(v___x_1972_, 1, v___x_1971_);
v___x_1973_ = l_Lean_PersistentArray_push___redArg(v_traces_1960_, v___x_1972_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v___x_1973_);
v___x_1975_ = v___x_1962_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v___x_1973_);
lean_ctor_set_uint64(v_reuseFailAlloc_1983_, sizeof(void*)*1, v_tid_1959_);
v___x_1975_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
lean_object* v___x_1977_; 
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 4, v___x_1975_);
v___x_1977_ = v___x_1957_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_env_1947_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_nextMacroScope_1948_);
lean_ctor_set(v_reuseFailAlloc_1982_, 2, v_ngen_1949_);
lean_ctor_set(v_reuseFailAlloc_1982_, 3, v_auxDeclNGen_1950_);
lean_ctor_set(v_reuseFailAlloc_1982_, 4, v___x_1975_);
lean_ctor_set(v_reuseFailAlloc_1982_, 5, v_cache_1951_);
lean_ctor_set(v_reuseFailAlloc_1982_, 6, v_recordedDeps_1952_);
lean_ctor_set(v_reuseFailAlloc_1982_, 7, v_messages_1953_);
lean_ctor_set(v_reuseFailAlloc_1982_, 8, v_infoState_1954_);
lean_ctor_set(v_reuseFailAlloc_1982_, 9, v_snapshotTasks_1955_);
v___x_1977_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1978_; lean_object* v___x_1980_; 
v___x_1978_ = lean_st_ref_put(v___y_1937_, v___x_1977_);
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 0, v___x_1964_);
v___x_1980_ = v___x_1943_;
goto v_reusejp_1979_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v___x_1964_);
v___x_1980_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1979_;
}
v_reusejp_1979_:
{
return v___x_1980_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___boxed(lean_object* v_cls_1987_, lean_object* v_msg_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
lean_object* v_res_1994_; 
v_res_1994_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v_cls_1987_, v_msg_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_);
lean_dec(v___y_1992_);
lean_dec_ref(v___y_1991_);
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
return v_res_1994_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2010_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5));
v___x_2011_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7));
v___x_2012_ = l_Lean_Name_append(v___x_2011_, v___x_2010_);
return v___x_2012_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10(void){
_start:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2014_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__9));
v___x_2015_ = l_Lean_stringToMessageData(v___x_2014_);
return v___x_2015_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12(void){
_start:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
v___x_2017_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__11));
v___x_2018_ = l_Lean_stringToMessageData(v___x_2017_);
return v___x_2018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(lean_object* v_a_2019_, lean_object* v_snd_2020_, lean_object* v_fst_2021_, lean_object* v_fst_2022_, lean_object* v___x_2023_, lean_object* v_range_2024_, lean_object* v_b_2025_, lean_object* v_i_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_stop_2039_; lean_object* v_step_2040_; uint8_t v___x_2041_; 
v_stop_2039_ = lean_ctor_get(v_range_2024_, 1);
v_step_2040_ = lean_ctor_get(v_range_2024_, 2);
v___x_2041_ = lean_nat_dec_lt(v_i_2026_, v_stop_2039_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; 
lean_dec(v_i_2026_);
lean_dec_ref(v_fst_2022_);
lean_dec_ref(v_fst_2021_);
lean_dec(v_snd_2020_);
lean_dec_ref(v_a_2019_);
v___x_2042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2042_, 0, v_b_2025_);
return v___x_2042_;
}
else
{
lean_object* v_size_2043_; lean_object* v___x_2044_; lean_object* v___y_2046_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v___y_2052_; lean_object* v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2071_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v_size_2043_ = lean_ctor_get(v___x_2023_, 2);
v___x_2044_ = lean_box(0);
v___x_2097_ = l_Lean_instInhabitedExpr;
v___x_2098_ = lean_nat_dec_lt(v_i_2026_, v_size_2043_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; 
v___x_2099_ = l_outOfBounds___redArg(v___x_2097_);
v___y_2071_ = v___x_2099_;
goto v___jp_2070_;
}
else
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2097_, v___x_2023_, v_i_2026_);
v___y_2071_ = v___x_2100_;
goto v___jp_2070_;
}
v___jp_2045_:
{
lean_object* v_toRing_2057_; lean_object* v_type_2058_; lean_object* v_u_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v_toRing_2057_ = lean_ctor_get(v_a_2019_, 0);
v_type_2058_ = lean_ctor_get(v_toRing_2057_, 1);
v_u_2059_ = lean_ctor_get(v_toRing_2057_, 2);
v___x_2060_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2));
v___x_2061_ = lean_box(0);
lean_inc(v_u_2059_);
v___x_2062_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2062_, 0, v_u_2059_);
lean_ctor_set(v___x_2062_, 1, v___x_2061_);
v___x_2063_ = l_Lean_mkConst(v___x_2060_, v___x_2062_);
lean_inc(v_snd_2020_);
v___x_2064_ = l_Lean_mkNatLit(v_snd_2020_);
lean_inc_ref(v_fst_2022_);
lean_inc_ref(v_fst_2021_);
lean_inc_ref(v_type_2058_);
v___x_2065_ = l_Lean_mkApp5(v___x_2063_, v_type_2058_, v_fst_2021_, v___x_2064_, v_fst_2022_, v___y_2046_);
v___x_2066_ = lean_unsigned_to_nat(0u);
v___x_2067_ = l_Lean_Meta_Grind_pushNewFact(v___x_2065_, v___x_2066_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_);
if (lean_ptr_tag(v___x_2067_) == 0)
{
lean_object* v___x_2068_; 
lean_dec_ref_known(v___x_2067_, 1);
v___x_2068_ = lean_nat_add(v_i_2026_, v_step_2040_);
lean_dec(v_i_2026_);
v_b_2025_ = v___x_2044_;
v_i_2026_ = v___x_2068_;
goto _start;
}
else
{
lean_dec(v_i_2026_);
lean_dec_ref(v_fst_2022_);
lean_dec_ref(v_fst_2021_);
lean_dec(v_snd_2020_);
lean_dec_ref(v_a_2019_);
return v___x_2067_;
}
}
v___jp_2070_:
{
lean_object* v_toCold_2072_; lean_object* v_options_2073_; uint8_t v_hasTrace_2074_; 
v_toCold_2072_ = lean_ctor_get(v___y_2036_, 0);
v_options_2073_ = lean_ctor_get(v_toCold_2072_, 2);
v_hasTrace_2074_ = lean_ctor_get_uint8(v_options_2073_, sizeof(void*)*1);
if (v_hasTrace_2074_ == 0)
{
v___y_2046_ = v___y_2071_;
v___y_2047_ = v___y_2028_;
v___y_2048_ = v___y_2029_;
v___y_2049_ = v___y_2030_;
v___y_2050_ = v___y_2031_;
v___y_2051_ = v___y_2032_;
v___y_2052_ = v___y_2033_;
v___y_2053_ = v___y_2034_;
v___y_2054_ = v___y_2035_;
v___y_2055_ = v___y_2036_;
v___y_2056_ = v___y_2037_;
goto v___jp_2045_;
}
else
{
lean_object* v_inheritedTraceOptions_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; uint8_t v___x_2078_; 
v_inheritedTraceOptions_2075_ = lean_ctor_get(v_toCold_2072_, 11);
v___x_2076_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5));
v___x_2077_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8);
v___x_2078_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2075_, v_options_2073_, v___x_2077_);
if (v___x_2078_ == 0)
{
v___y_2046_ = v___y_2071_;
v___y_2047_ = v___y_2028_;
v___y_2048_ = v___y_2029_;
v___y_2049_ = v___y_2030_;
v___y_2050_ = v___y_2031_;
v___y_2051_ = v___y_2032_;
v___y_2052_ = v___y_2033_;
v___y_2053_ = v___y_2034_;
v___y_2054_ = v___y_2035_;
v___y_2055_ = v___y_2036_;
v___y_2056_ = v___y_2037_;
goto v___jp_2045_;
}
else
{
lean_object* v___x_2079_; 
v___x_2079_ = l_Lean_Meta_Grind_updateLastTag(v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
if (lean_ptr_tag(v___x_2079_) == 0)
{
lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2095_; 
v_isSharedCheck_2095_ = !lean_is_exclusive(v___x_2079_);
if (v_isSharedCheck_2095_ == 0)
{
lean_object* v_unused_2096_; 
v_unused_2096_ = lean_ctor_get(v___x_2079_, 0);
lean_dec(v_unused_2096_);
v___x_2081_ = v___x_2079_;
v_isShared_2082_ = v_isSharedCheck_2095_;
goto v_resetjp_2080_;
}
else
{
lean_dec(v___x_2079_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2095_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2086_; 
v___x_2083_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10);
v___x_2084_ = l_Nat_reprFast(v_snd_2020_);
if (v_isShared_2082_ == 0)
{
lean_ctor_set_tag(v___x_2081_, 3);
lean_ctor_set(v___x_2081_, 0, v___x_2084_);
v___x_2086_ = v___x_2081_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v___x_2084_);
v___x_2086_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
v___x_2087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
v___x_2088_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2088_, 0, v___x_2083_);
lean_ctor_set(v___x_2088_, 1, v___x_2087_);
v___x_2089_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12);
v___x_2090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2088_);
lean_ctor_set(v___x_2090_, 1, v___x_2089_);
lean_inc_ref(v___y_2071_);
v___x_2091_ = l_Lean_MessageData_ofExpr(v___y_2071_);
v___x_2092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2090_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
v___x_2093_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v___x_2076_, v___x_2092_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
if (lean_ptr_tag(v___x_2093_) == 0)
{
lean_dec_ref_known(v___x_2093_, 1);
v___y_2046_ = v___y_2071_;
v___y_2047_ = v___y_2028_;
v___y_2048_ = v___y_2029_;
v___y_2049_ = v___y_2030_;
v___y_2050_ = v___y_2031_;
v___y_2051_ = v___y_2032_;
v___y_2052_ = v___y_2033_;
v___y_2053_ = v___y_2034_;
v___y_2054_ = v___y_2035_;
v___y_2055_ = v___y_2036_;
v___y_2056_ = v___y_2037_;
goto v___jp_2045_;
}
else
{
lean_dec_ref(v___y_2071_);
lean_dec(v_i_2026_);
lean_dec_ref(v_fst_2022_);
lean_dec_ref(v_fst_2021_);
lean_dec(v_snd_2020_);
lean_dec_ref(v_a_2019_);
return v___x_2093_;
}
}
}
}
else
{
lean_dec_ref(v___y_2071_);
lean_dec(v_i_2026_);
lean_dec_ref(v_fst_2022_);
lean_dec_ref(v_fst_2021_);
lean_dec(v_snd_2020_);
lean_dec_ref(v_a_2019_);
return v___x_2079_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_a_2101_ = _args[0];
lean_object* v_snd_2102_ = _args[1];
lean_object* v_fst_2103_ = _args[2];
lean_object* v_fst_2104_ = _args[3];
lean_object* v___x_2105_ = _args[4];
lean_object* v_range_2106_ = _args[5];
lean_object* v_b_2107_ = _args[6];
lean_object* v_i_2108_ = _args[7];
lean_object* v___y_2109_ = _args[8];
lean_object* v___y_2110_ = _args[9];
lean_object* v___y_2111_ = _args[10];
lean_object* v___y_2112_ = _args[11];
lean_object* v___y_2113_ = _args[12];
lean_object* v___y_2114_ = _args[13];
lean_object* v___y_2115_ = _args[14];
lean_object* v___y_2116_ = _args[15];
lean_object* v___y_2117_ = _args[16];
lean_object* v___y_2118_ = _args[17];
lean_object* v___y_2119_ = _args[18];
lean_object* v___y_2120_ = _args[19];
_start:
{
lean_object* v_res_2121_; 
v_res_2121_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_2101_, v_snd_2102_, v_fst_2103_, v_fst_2104_, v___x_2105_, v_range_2106_, v_b_2107_, v_i_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec_ref(v_range_2106_);
lean_dec_ref(v___x_2105_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v___x_2134_; 
v___x_2134_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
if (lean_ptr_tag(v___x_2134_) == 0)
{
lean_object* v_a_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2188_; 
v_a_2135_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2188_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2188_ == 0)
{
v___x_2137_ = v___x_2134_;
v_isShared_2138_ = v_isSharedCheck_2188_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_a_2135_);
lean_dec(v___x_2134_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2188_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v_powIdentityInst_x3f_2139_; 
v_powIdentityInst_x3f_2139_ = lean_ctor_get(v_a_2135_, 9);
if (lean_obj_tag(v_powIdentityInst_x3f_2139_) == 1)
{
lean_object* v_val_2140_; lean_object* v_snd_2141_; lean_object* v_fst_2142_; lean_object* v_fst_2143_; lean_object* v_snd_2144_; lean_object* v___x_2145_; 
lean_del_object(v___x_2137_);
v_val_2140_ = lean_ctor_get(v_powIdentityInst_x3f_2139_, 0);
v_snd_2141_ = lean_ctor_get(v_val_2140_, 1);
v_fst_2142_ = lean_ctor_get(v_val_2140_, 0);
lean_inc(v_fst_2142_);
v_fst_2143_ = lean_ctor_get(v_snd_2141_, 0);
lean_inc(v_fst_2143_);
v_snd_2144_ = lean_ctor_get(v_snd_2141_, 1);
lean_inc(v_snd_2144_);
v___x_2145_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2122_, v_a_2123_, v_a_2131_);
if (lean_ptr_tag(v___x_2145_) == 0)
{
lean_object* v_a_2146_; lean_object* v_powIdentityVarCount_2147_; lean_object* v___x_2148_; 
v_a_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc(v_a_2146_);
lean_dec_ref_known(v___x_2145_, 1);
v_powIdentityVarCount_2147_ = lean_ctor_get(v_a_2146_, 8);
lean_inc(v_powIdentityVarCount_2147_);
lean_dec(v_a_2146_);
v___x_2148_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2122_, v_a_2123_, v_a_2131_);
if (lean_ptr_tag(v___x_2148_) == 0)
{
lean_object* v_a_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2167_; 
v_a_2149_ = lean_ctor_get(v___x_2148_, 0);
v_isSharedCheck_2167_ = !lean_is_exclusive(v___x_2148_);
if (v_isSharedCheck_2167_ == 0)
{
v___x_2151_ = v___x_2148_;
v_isShared_2152_ = v_isSharedCheck_2167_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_a_2149_);
lean_dec(v___x_2148_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2167_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v_toRingState_2153_; lean_object* v_vars_2154_; lean_object* v_size_2155_; uint8_t v___x_2156_; 
v_toRingState_2153_ = lean_ctor_get(v_a_2149_, 0);
lean_inc_ref(v_toRingState_2153_);
lean_dec(v_a_2149_);
v_vars_2154_ = lean_ctor_get(v_toRingState_2153_, 0);
lean_inc_ref(v_vars_2154_);
lean_dec_ref(v_toRingState_2153_);
v_size_2155_ = lean_ctor_get(v_vars_2154_, 2);
v___x_2156_ = lean_nat_dec_le(v_size_2155_, v_powIdentityVarCount_2147_);
if (v___x_2156_ == 0)
{
lean_object* v___f_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
lean_del_object(v___x_2151_);
lean_inc_n(v_size_2155_, 2);
v___f_2157_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0), 2, 1);
lean_closure_set(v___f_2157_, 0, v_size_2155_);
v___x_2158_ = lean_unsigned_to_nat(1u);
lean_inc(v_powIdentityVarCount_2147_);
v___x_2159_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2159_, 0, v_powIdentityVarCount_2147_);
lean_ctor_set(v___x_2159_, 1, v_size_2155_);
lean_ctor_set(v___x_2159_, 2, v___x_2158_);
v___x_2160_ = lean_box(0);
v___x_2161_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_2135_, v_snd_2144_, v_fst_2143_, v_fst_2142_, v_vars_2154_, v___x_2159_, v___x_2160_, v_powIdentityVarCount_2147_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
lean_dec_ref_known(v___x_2159_, 3);
lean_dec_ref(v_vars_2154_);
if (lean_ptr_tag(v___x_2161_) == 0)
{
lean_object* v___x_2162_; 
lean_dec_ref_known(v___x_2161_, 1);
v___x_2162_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_2157_, v_a_2122_, v_a_2123_);
return v___x_2162_;
}
else
{
lean_dec_ref(v___f_2157_);
return v___x_2161_;
}
}
else
{
lean_object* v___x_2163_; lean_object* v___x_2165_; 
lean_dec_ref(v_vars_2154_);
lean_dec(v_powIdentityVarCount_2147_);
lean_dec(v_snd_2144_);
lean_dec(v_fst_2143_);
lean_dec(v_fst_2142_);
lean_dec(v_a_2135_);
v___x_2163_ = lean_box(0);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 0, v___x_2163_);
v___x_2165_ = v___x_2151_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v___x_2163_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
return v___x_2165_;
}
}
}
}
else
{
lean_object* v_a_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2175_; 
lean_dec(v_powIdentityVarCount_2147_);
lean_dec(v_snd_2144_);
lean_dec(v_fst_2143_);
lean_dec(v_fst_2142_);
lean_dec(v_a_2135_);
v_a_2168_ = lean_ctor_get(v___x_2148_, 0);
v_isSharedCheck_2175_ = !lean_is_exclusive(v___x_2148_);
if (v_isSharedCheck_2175_ == 0)
{
v___x_2170_ = v___x_2148_;
v_isShared_2171_ = v_isSharedCheck_2175_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_a_2168_);
lean_dec(v___x_2148_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2175_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2173_; 
if (v_isShared_2171_ == 0)
{
v___x_2173_ = v___x_2170_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v_a_2168_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
return v___x_2173_;
}
}
}
}
else
{
lean_object* v_a_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2183_; 
lean_dec(v_snd_2144_);
lean_dec(v_fst_2143_);
lean_dec(v_fst_2142_);
lean_dec(v_a_2135_);
v_a_2176_ = lean_ctor_get(v___x_2145_, 0);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2145_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2178_ = v___x_2145_;
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_a_2176_);
lean_dec(v___x_2145_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2181_; 
if (v_isShared_2179_ == 0)
{
v___x_2181_ = v___x_2178_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v_a_2176_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
return v___x_2181_;
}
}
}
}
else
{
lean_object* v___x_2184_; lean_object* v___x_2186_; 
lean_dec(v_a_2135_);
v___x_2184_ = lean_box(0);
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2184_);
v___x_2186_ = v___x_2137_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v___x_2184_);
v___x_2186_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
return v___x_2186_;
}
}
}
}
else
{
lean_object* v_a_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2196_; 
v_a_2189_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2191_ = v___x_2134_;
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_a_2189_);
lean_dec(v___x_2134_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2194_; 
if (v_isShared_2192_ == 0)
{
v___x_2194_ = v___x_2191_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2189_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
return v___x_2194_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___boxed(lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_){
_start:
{
lean_object* v_res_2209_; 
v_res_2209_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_);
lean_dec(v_a_2207_);
lean_dec_ref(v_a_2206_);
lean_dec(v_a_2205_);
lean_dec_ref(v_a_2204_);
lean_dec(v_a_2203_);
lean_dec_ref(v_a_2202_);
lean_dec(v_a_2201_);
lean_dec_ref(v_a_2200_);
lean_dec(v_a_2199_);
lean_dec(v_a_2198_);
lean_dec_ref(v_a_2197_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(lean_object* v_cls_2210_, lean_object* v_msg_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v_cls_2210_, v_msg_2211_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___boxed(lean_object* v_cls_2225_, lean_object* v_msg_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
lean_object* v_res_2239_; 
v_res_2239_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(v_cls_2225_, v_msg_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_);
lean_dec(v___y_2237_);
lean_dec_ref(v___y_2236_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec_ref(v___y_2227_);
return v_res_2239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(lean_object* v_a_2240_, lean_object* v_snd_2241_, lean_object* v_fst_2242_, lean_object* v_fst_2243_, lean_object* v___x_2244_, lean_object* v_range_2245_, lean_object* v_b_2246_, lean_object* v_i_2247_, lean_object* v_hs_2248_, lean_object* v_hl_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
lean_object* v___x_2262_; 
v___x_2262_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_2240_, v_snd_2241_, v_fst_2242_, v_fst_2243_, v___x_2244_, v_range_2245_, v_b_2246_, v_i_2247_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___boxed(lean_object** _args){
lean_object* v_a_2263_ = _args[0];
lean_object* v_snd_2264_ = _args[1];
lean_object* v_fst_2265_ = _args[2];
lean_object* v_fst_2266_ = _args[3];
lean_object* v___x_2267_ = _args[4];
lean_object* v_range_2268_ = _args[5];
lean_object* v_b_2269_ = _args[6];
lean_object* v_i_2270_ = _args[7];
lean_object* v_hs_2271_ = _args[8];
lean_object* v_hl_2272_ = _args[9];
lean_object* v___y_2273_ = _args[10];
lean_object* v___y_2274_ = _args[11];
lean_object* v___y_2275_ = _args[12];
lean_object* v___y_2276_ = _args[13];
lean_object* v___y_2277_ = _args[14];
lean_object* v___y_2278_ = _args[15];
lean_object* v___y_2279_ = _args[16];
lean_object* v___y_2280_ = _args[17];
lean_object* v___y_2281_ = _args[18];
lean_object* v___y_2282_ = _args[19];
lean_object* v___y_2283_ = _args[20];
lean_object* v___y_2284_ = _args[21];
_start:
{
lean_object* v_res_2285_; 
v_res_2285_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(v_a_2263_, v_snd_2264_, v_fst_2265_, v_fst_2266_, v___x_2267_, v_range_2268_, v_b_2269_, v_i_2270_, v_hs_2271_, v_hl_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_);
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v___y_2275_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
lean_dec_ref(v_range_2268_);
lean_dec_ref(v___x_2267_);
return v_res_2285_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0(void){
_start:
{
lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2286_ = lean_unsigned_to_nat(0u);
v___x_2287_ = l_Lean_Level_ofNat(v___x_2286_);
return v___x_2287_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1(void){
_start:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2288_ = lean_box(0);
v___x_2289_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0);
v___x_2290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2289_);
lean_ctor_set(v___x_2290_, 1, v___x_2288_);
return v___x_2290_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2(void){
_start:
{
lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; 
v___x_2291_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1);
v___x_2292_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2293_ = l_Lean_mkConst(v___x_2292_, v___x_2291_);
return v___x_2293_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5(void){
_start:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2297_ = lean_box(0);
v___x_2298_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__4));
v___x_2299_ = l_Lean_mkConst(v___x_2298_, v___x_2297_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(lean_object* v_ring_2306_, lean_object* v_intCastFn_2307_, lean_object* v_e_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_){
_start:
{
lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2320_ = l_Lean_Expr_cleanupAnnotations(v_e_2308_);
v___x_2321_ = l_Lean_Expr_isApp(v___x_2320_);
if (v___x_2321_ == 0)
{
lean_dec_ref(v___x_2320_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_intCastFn_2307_);
lean_dec_ref(v_ring_2306_);
goto v___jp_2317_;
}
else
{
lean_object* v___x_2322_; uint8_t v___x_2323_; 
v___x_2322_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2320_);
v___x_2323_ = l_Lean_Expr_isApp(v___x_2322_);
if (v___x_2323_ == 0)
{
lean_dec_ref(v___x_2322_);
lean_dec_ref(v___x_2320_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_intCastFn_2307_);
lean_dec_ref(v_ring_2306_);
goto v___jp_2317_;
}
else
{
lean_object* v___x_2324_; uint8_t v___x_2325_; 
v___x_2324_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2322_);
lean_dec_ref(v___x_2322_);
v___x_2325_ = l_Lean_Expr_isApp(v___x_2324_);
if (v___x_2325_ == 0)
{
lean_dec_ref(v___x_2324_);
lean_dec_ref(v___x_2320_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_intCastFn_2307_);
lean_dec_ref(v_ring_2306_);
goto v___jp_2317_;
}
else
{
lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v___x_2326_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2324_);
lean_dec_ref(v___x_2324_);
v___x_2327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2328_ = l_Lean_Expr_isConstOf(v___x_2326_, v___x_2327_);
lean_dec_ref(v___x_2326_);
if (v___x_2328_ == 0)
{
lean_dec_ref(v___x_2320_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_intCastFn_2307_);
lean_dec_ref(v_ring_2306_);
goto v___jp_2317_;
}
else
{
lean_object* v_arg_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v_natCastInt_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v_arg_2329_ = lean_ctor_get(v___x_2320_, 1);
lean_inc_ref_n(v_arg_2329_, 2);
lean_dec_ref(v___x_2320_);
v___x_2330_ = lean_box(0);
v___x_2331_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2);
v___x_2332_ = l_Lean_Int_mkType;
v___x_2333_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5);
v_natCastInt_2334_ = l_Lean_mkApp3(v___x_2331_, v___x_2332_, v___x_2333_, v_arg_2329_);
v___x_2335_ = l_Lean_Expr_app___override(v_intCastFn_2307_, v_natCastInt_2334_);
lean_inc_ref(v_e_2308_);
v___x_2336_ = l_Lean_Meta_mkEq(v___x_2335_, v_e_2308_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_);
if (lean_ptr_tag(v___x_2336_) == 0)
{
lean_object* v_a_2337_; lean_object* v___x_2338_; 
v_a_2337_ = lean_ctor_get(v___x_2336_, 0);
lean_inc(v_a_2337_);
lean_dec_ref_known(v___x_2336_, 1);
v___x_2338_ = l_Lean_Meta_Sym_canon(v_a_2337_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_);
if (lean_ptr_tag(v___x_2338_) == 0)
{
lean_object* v_a_2339_; lean_object* v___x_2340_; 
v_a_2339_ = lean_ctor_get(v___x_2338_, 0);
lean_inc(v_a_2339_);
lean_dec_ref_known(v___x_2338_, 1);
v___x_2340_ = l_Lean_Meta_Sym_shareCommon(v_a_2339_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_);
if (lean_ptr_tag(v___x_2340_) == 0)
{
lean_object* v_a_2341_; lean_object* v_type_2342_; lean_object* v_u_2343_; lean_object* v_ringInst_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; 
v_a_2341_ = lean_ctor_get(v___x_2340_, 0);
lean_inc(v_a_2341_);
lean_dec_ref_known(v___x_2340_, 1);
v_type_2342_ = lean_ctor_get(v_ring_2306_, 1);
lean_inc_ref(v_type_2342_);
v_u_2343_ = lean_ctor_get(v_ring_2306_, 2);
lean_inc(v_u_2343_);
v_ringInst_2344_ = lean_ctor_get(v_ring_2306_, 3);
lean_inc_ref(v_ringInst_2344_);
lean_dec_ref(v_ring_2306_);
v___x_2345_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7));
v___x_2346_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2346_, 0, v_u_2343_);
lean_ctor_set(v___x_2346_, 1, v___x_2330_);
v___x_2347_ = l_Lean_mkConst(v___x_2345_, v___x_2346_);
v___x_2348_ = l_Lean_mkApp3(v___x_2347_, v_type_2342_, v_ringInst_2344_, v_arg_2329_);
v___x_2349_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_2308_, v_a_2309_);
lean_dec_ref(v_e_2308_);
if (lean_ptr_tag(v___x_2349_) == 0)
{
lean_object* v_a_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v_a_2350_ = lean_ctor_get(v___x_2349_, 0);
lean_inc(v_a_2350_);
lean_dec_ref_known(v___x_2349_, 1);
lean_inc(v_a_2341_);
v___x_2351_ = l_Lean_Meta_mkExpectedPropHint(v___x_2348_, v_a_2341_);
v___x_2352_ = l_Lean_Meta_Grind_pushNewFactCore___redArg(v_a_2341_, v___x_2351_, v_a_2350_, v_a_2309_);
return v___x_2352_;
}
else
{
lean_object* v_a_2353_; lean_object* v___x_2355_; uint8_t v_isShared_2356_; uint8_t v_isSharedCheck_2360_; 
lean_dec_ref(v___x_2348_);
lean_dec(v_a_2341_);
v_a_2353_ = lean_ctor_get(v___x_2349_, 0);
v_isSharedCheck_2360_ = !lean_is_exclusive(v___x_2349_);
if (v_isSharedCheck_2360_ == 0)
{
v___x_2355_ = v___x_2349_;
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
else
{
lean_inc(v_a_2353_);
lean_dec(v___x_2349_);
v___x_2355_ = lean_box(0);
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
v_resetjp_2354_:
{
lean_object* v___x_2358_; 
if (v_isShared_2356_ == 0)
{
v___x_2358_ = v___x_2355_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_a_2353_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
}
else
{
lean_object* v_a_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2368_; 
lean_dec_ref(v_arg_2329_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_ring_2306_);
v_a_2361_ = lean_ctor_get(v___x_2340_, 0);
v_isSharedCheck_2368_ = !lean_is_exclusive(v___x_2340_);
if (v_isSharedCheck_2368_ == 0)
{
v___x_2363_ = v___x_2340_;
v_isShared_2364_ = v_isSharedCheck_2368_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_a_2361_);
lean_dec(v___x_2340_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2368_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2366_; 
if (v_isShared_2364_ == 0)
{
v___x_2366_ = v___x_2363_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v_a_2361_);
v___x_2366_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
return v___x_2366_;
}
}
}
}
else
{
lean_object* v_a_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2376_; 
lean_dec_ref(v_arg_2329_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_ring_2306_);
v_a_2369_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2376_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2371_ = v___x_2338_;
v_isShared_2372_ = v_isSharedCheck_2376_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_a_2369_);
lean_dec(v___x_2338_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2376_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2374_; 
if (v_isShared_2372_ == 0)
{
v___x_2374_ = v___x_2371_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v_a_2369_);
v___x_2374_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
return v___x_2374_;
}
}
}
}
else
{
lean_object* v_a_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2384_; 
lean_dec_ref(v_arg_2329_);
lean_dec_ref(v_e_2308_);
lean_dec_ref(v_ring_2306_);
v_a_2377_ = lean_ctor_get(v___x_2336_, 0);
v_isSharedCheck_2384_ = !lean_is_exclusive(v___x_2336_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2379_ = v___x_2336_;
v_isShared_2380_ = v_isSharedCheck_2384_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_a_2377_);
lean_dec(v___x_2336_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2384_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v___x_2382_; 
if (v_isShared_2380_ == 0)
{
v___x_2382_ = v___x_2379_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v_a_2377_);
v___x_2382_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
return v___x_2382_;
}
}
}
}
}
}
}
v___jp_2317_:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2318_ = lean_box(0);
v___x_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2318_);
return v___x_2319_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___boxed(lean_object* v_ring_2385_, lean_object* v_intCastFn_2386_, lean_object* v_e_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v_res_2396_; 
v_res_2396_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_ring_2385_, v_intCastFn_2386_, v_e_2387_, v_a_2388_, v_a_2389_, v_a_2390_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_);
lean_dec(v_a_2394_);
lean_dec_ref(v_a_2393_);
lean_dec(v_a_2392_);
lean_dec_ref(v_a_2391_);
lean_dec(v_a_2390_);
lean_dec_ref(v_a_2389_);
lean_dec(v_a_2388_);
return v_res_2396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(lean_object* v_ring_2397_, lean_object* v_intCastFn_2398_, lean_object* v_e_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
lean_object* v___x_2411_; 
v___x_2411_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_ring_2397_, v_intCastFn_2398_, v_e_2399_, v_a_2400_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
return v___x_2411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed(lean_object* v_ring_2412_, lean_object* v_intCastFn_2413_, lean_object* v_e_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_){
_start:
{
lean_object* v_res_2426_; 
v_res_2426_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(v_ring_2412_, v_intCastFn_2413_, v_e_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_);
lean_dec(v_a_2424_);
lean_dec_ref(v_a_2423_);
lean_dec(v_a_2422_);
lean_dec_ref(v_a_2421_);
lean_dec(v_a_2420_);
lean_dec_ref(v_a_2419_);
lean_dec(v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec(v_a_2416_);
lean_dec(v_a_2415_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0(lean_object* v_e_2427_, lean_object* v_s_2428_){
_start:
{
lean_object* v_vars_2429_; lean_object* v_varMap_2430_; lean_object* v_denote_2431_; lean_object* v_natCastSet_2432_; lean_object* v_natCasts_2433_; uint8_t v_hasIntCast_2434_; lean_object* v___x_2436_; uint8_t v_isShared_2437_; uint8_t v_isSharedCheck_2442_; 
v_vars_2429_ = lean_ctor_get(v_s_2428_, 0);
v_varMap_2430_ = lean_ctor_get(v_s_2428_, 1);
v_denote_2431_ = lean_ctor_get(v_s_2428_, 2);
v_natCastSet_2432_ = lean_ctor_get(v_s_2428_, 3);
v_natCasts_2433_ = lean_ctor_get(v_s_2428_, 4);
v_hasIntCast_2434_ = lean_ctor_get_uint8(v_s_2428_, sizeof(void*)*5);
v_isSharedCheck_2442_ = !lean_is_exclusive(v_s_2428_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2436_ = v_s_2428_;
v_isShared_2437_ = v_isSharedCheck_2442_;
goto v_resetjp_2435_;
}
else
{
lean_inc(v_natCasts_2433_);
lean_inc(v_natCastSet_2432_);
lean_inc(v_denote_2431_);
lean_inc(v_varMap_2430_);
lean_inc(v_vars_2429_);
lean_dec(v_s_2428_);
v___x_2436_ = lean_box(0);
v_isShared_2437_ = v_isSharedCheck_2442_;
goto v_resetjp_2435_;
}
v_resetjp_2435_:
{
lean_object* v___x_2438_; lean_object* v___x_2440_; 
v___x_2438_ = l_Lean_PersistentArray_push___redArg(v_natCasts_2433_, v_e_2427_);
if (v_isShared_2437_ == 0)
{
lean_ctor_set(v___x_2436_, 4, v___x_2438_);
v___x_2440_ = v___x_2436_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_vars_2429_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v_varMap_2430_);
lean_ctor_set(v_reuseFailAlloc_2441_, 2, v_denote_2431_);
lean_ctor_set(v_reuseFailAlloc_2441_, 3, v_natCastSet_2432_);
lean_ctor_set(v_reuseFailAlloc_2441_, 4, v___x_2438_);
lean_ctor_set_uint8(v_reuseFailAlloc_2441_, sizeof(void*)*5, v_hasIntCast_2434_);
v___x_2440_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
return v___x_2440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1(lean_object* v___f_2443_, lean_object* v___f_2444_, lean_object* v_e_2445_, lean_object* v_s_2446_){
_start:
{
lean_object* v_vars_2447_; lean_object* v_varMap_2448_; lean_object* v_denote_2449_; lean_object* v_natCastSet_2450_; lean_object* v_natCasts_2451_; uint8_t v_hasIntCast_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2461_; 
v_vars_2447_ = lean_ctor_get(v_s_2446_, 0);
v_varMap_2448_ = lean_ctor_get(v_s_2446_, 1);
v_denote_2449_ = lean_ctor_get(v_s_2446_, 2);
v_natCastSet_2450_ = lean_ctor_get(v_s_2446_, 3);
v_natCasts_2451_ = lean_ctor_get(v_s_2446_, 4);
v_hasIntCast_2452_ = lean_ctor_get_uint8(v_s_2446_, sizeof(void*)*5);
v_isSharedCheck_2461_ = !lean_is_exclusive(v_s_2446_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2454_ = v_s_2446_;
v_isShared_2455_ = v_isSharedCheck_2461_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_natCasts_2451_);
lean_inc(v_natCastSet_2450_);
lean_inc(v_denote_2449_);
lean_inc(v_varMap_2448_);
lean_inc(v_vars_2447_);
lean_dec(v_s_2446_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2461_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2459_; 
v___x_2456_ = lean_box(0);
v___x_2457_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2443_, v___f_2444_, v_natCastSet_2450_, v_e_2445_, v___x_2456_);
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 3, v___x_2457_);
v___x_2459_ = v___x_2454_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v_vars_2447_);
lean_ctor_set(v_reuseFailAlloc_2460_, 1, v_varMap_2448_);
lean_ctor_set(v_reuseFailAlloc_2460_, 2, v_denote_2449_);
lean_ctor_set(v_reuseFailAlloc_2460_, 3, v___x_2457_);
lean_ctor_set(v_reuseFailAlloc_2460_, 4, v_natCasts_2451_);
lean_ctor_set_uint8(v_reuseFailAlloc_2460_, sizeof(void*)*5, v_hasIntCast_2452_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2(lean_object* v_____do__lift_2462_, lean_object* v_e_2463_, lean_object* v_inst_2464_, lean_object* v_____do__lift_2465_){
_start:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; 
v___x_2466_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed), 14, 3);
lean_closure_set(v___x_2466_, 0, v_____do__lift_2462_);
lean_closure_set(v___x_2466_, 1, v_____do__lift_2465_);
lean_closure_set(v___x_2466_, 2, v_e_2463_);
v___x_2467_ = lean_apply_2(v_inst_2464_, lean_box(0), v___x_2466_);
return v___x_2467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3(lean_object* v_e_2468_, lean_object* v_inst_2469_, lean_object* v_inst_2470_, lean_object* v_inst_2471_, lean_object* v_inst_2472_, lean_object* v_inst_2473_, lean_object* v_toBind_2474_, lean_object* v_____do__lift_2475_){
_start:
{
lean_object* v___f_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___f_2476_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2476_, 0, v_____do__lift_2475_);
lean_closure_set(v___f_2476_, 1, v_e_2468_);
lean_closure_set(v___f_2476_, 2, v_inst_2469_);
v___x_2477_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2470_, v_inst_2471_, v_inst_2472_, v_inst_2473_);
v___x_2478_ = lean_apply_4(v_toBind_2474_, lean_box(0), lean_box(0), v___x_2477_, v___f_2476_);
return v___x_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(lean_object* v_modifyRingState_2479_, lean_object* v___f_2480_, lean_object* v_inst_2481_, lean_object* v_toBind_2482_, lean_object* v___f_2483_, lean_object* v_____do__lift_2484_){
_start:
{
uint8_t v_hasIntCast_2485_; 
v_hasIntCast_2485_ = lean_ctor_get_uint8(v_____do__lift_2484_, sizeof(void*)*5);
if (v_hasIntCast_2485_ == 0)
{
lean_object* v___x_2486_; 
lean_dec(v___f_2483_);
lean_dec(v_toBind_2482_);
lean_dec_ref(v_inst_2481_);
v___x_2486_ = lean_apply_1(v_modifyRingState_2479_, v___f_2480_);
return v___x_2486_;
}
else
{
lean_object* v_getRing_2487_; lean_object* v___x_2488_; 
lean_dec_ref(v___f_2480_);
lean_dec(v_modifyRingState_2479_);
v_getRing_2487_ = lean_ctor_get(v_inst_2481_, 0);
lean_inc(v_getRing_2487_);
lean_dec_ref(v_inst_2481_);
v___x_2488_ = lean_apply_4(v_toBind_2482_, lean_box(0), lean_box(0), v_getRing_2487_, v___f_2483_);
return v___x_2488_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed(lean_object* v_modifyRingState_2489_, lean_object* v___f_2490_, lean_object* v_inst_2491_, lean_object* v_toBind_2492_, lean_object* v___f_2493_, lean_object* v_____do__lift_2494_){
_start:
{
lean_object* v_res_2495_; 
v_res_2495_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(v_modifyRingState_2489_, v___f_2490_, v_inst_2491_, v_toBind_2492_, v___f_2493_, v_____do__lift_2494_);
lean_dec_ref(v_____do__lift_2494_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5(lean_object* v_toBind_2496_, lean_object* v_getRingState_2497_, lean_object* v___f_2498_, lean_object* v_____r_2499_){
_start:
{
lean_object* v___x_2500_; 
v___x_2500_ = lean_apply_4(v_toBind_2496_, lean_box(0), lean_box(0), v_getRingState_2497_, v___f_2498_);
return v___x_2500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(lean_object* v_arg_2501_, lean_object* v_toPure_2502_, lean_object* v_modifyRingState_2503_, lean_object* v___f_2504_, lean_object* v_toBind_2505_, lean_object* v___f_2506_, lean_object* v_____do__lift_2507_){
_start:
{
lean_object* v___x_2508_; size_t v___x_2509_; size_t v___x_2510_; uint8_t v___x_2511_; 
v___x_2508_ = l_Lean_Expr_appArg_x21(v_____do__lift_2507_);
v___x_2509_ = lean_ptr_addr(v___x_2508_);
lean_dec_ref(v___x_2508_);
v___x_2510_ = lean_ptr_addr(v_arg_2501_);
v___x_2511_ = lean_usize_dec_eq(v___x_2509_, v___x_2510_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
lean_dec(v___f_2506_);
lean_dec(v_toBind_2505_);
lean_dec_ref(v___f_2504_);
lean_dec(v_modifyRingState_2503_);
v___x_2512_ = lean_box(0);
v___x_2513_ = lean_apply_2(v_toPure_2502_, lean_box(0), v___x_2512_);
return v___x_2513_;
}
else
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
lean_dec(v_toPure_2502_);
v___x_2514_ = lean_apply_1(v_modifyRingState_2503_, v___f_2504_);
v___x_2515_ = lean_apply_4(v_toBind_2505_, lean_box(0), lean_box(0), v___x_2514_, v___f_2506_);
return v___x_2515_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed(lean_object* v_arg_2516_, lean_object* v_toPure_2517_, lean_object* v_modifyRingState_2518_, lean_object* v___f_2519_, lean_object* v_toBind_2520_, lean_object* v___f_2521_, lean_object* v_____do__lift_2522_){
_start:
{
lean_object* v_res_2523_; 
v_res_2523_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(v_arg_2516_, v_toPure_2517_, v_modifyRingState_2518_, v___f_2519_, v_toBind_2520_, v___f_2521_, v_____do__lift_2522_);
lean_dec_ref(v_____do__lift_2522_);
lean_dec_ref(v_arg_2516_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7(lean_object* v___f_2524_, lean_object* v___f_2525_, lean_object* v_e_2526_, lean_object* v_inst_2527_, lean_object* v_inst_2528_, lean_object* v_inst_2529_, lean_object* v_inst_2530_, lean_object* v_toBind_2531_, lean_object* v___f_2532_, lean_object* v_toPure_2533_, lean_object* v_____do__lift_2534_){
_start:
{
lean_object* v_natCastSet_2535_; uint8_t v___x_2536_; 
v_natCastSet_2535_ = lean_ctor_get(v_____do__lift_2534_, 3);
lean_inc_ref(v_natCastSet_2535_);
lean_dec_ref(v_____do__lift_2534_);
v___x_2536_ = l_Lean_PersistentHashMap_contains___redArg(v___f_2524_, v___f_2525_, v_natCastSet_2535_, v_e_2526_);
if (v___x_2536_ == 0)
{
lean_object* v___x_2537_; lean_object* v___x_2538_; 
lean_dec(v_toPure_2533_);
v___x_2537_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2527_, v_inst_2528_, v_inst_2529_, v_inst_2530_);
v___x_2538_ = lean_apply_4(v_toBind_2531_, lean_box(0), lean_box(0), v___x_2537_, v___f_2532_);
return v___x_2538_;
}
else
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
lean_dec(v___f_2532_);
lean_dec(v_toBind_2531_);
lean_dec_ref(v_inst_2530_);
lean_dec_ref(v_inst_2529_);
lean_dec_ref(v_inst_2528_);
lean_dec(v_inst_2527_);
v___x_2539_ = lean_box(0);
v___x_2540_ = lean_apply_2(v_toPure_2533_, lean_box(0), v___x_2539_);
return v___x_2540_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0(void){
_start:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; 
v___x_2541_ = lean_unsigned_to_nat(32u);
v___x_2542_ = lean_mk_empty_array_with_capacity(v___x_2541_);
v___x_2543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2543_, 0, v___x_2542_);
return v___x_2543_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1(void){
_start:
{
size_t v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2544_ = ((size_t)5ULL);
v___x_2545_ = lean_unsigned_to_nat(0u);
v___x_2546_ = lean_unsigned_to_nat(32u);
v___x_2547_ = lean_mk_empty_array_with_capacity(v___x_2546_);
v___x_2548_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0);
v___x_2549_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2549_, 0, v___x_2548_);
lean_ctor_set(v___x_2549_, 1, v___x_2547_);
lean_ctor_set(v___x_2549_, 2, v___x_2545_);
lean_ctor_set(v___x_2549_, 3, v___x_2545_);
lean_ctor_set_usize(v___x_2549_, 4, v___x_2544_);
return v___x_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(uint8_t v___x_2550_, lean_object* v_s_2551_){
_start:
{
lean_object* v_vars_2552_; lean_object* v_varMap_2553_; lean_object* v_denote_2554_; lean_object* v_natCastSet_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2563_; 
v_vars_2552_ = lean_ctor_get(v_s_2551_, 0);
v_varMap_2553_ = lean_ctor_get(v_s_2551_, 1);
v_denote_2554_ = lean_ctor_get(v_s_2551_, 2);
v_natCastSet_2555_ = lean_ctor_get(v_s_2551_, 3);
v_isSharedCheck_2563_ = !lean_is_exclusive(v_s_2551_);
if (v_isSharedCheck_2563_ == 0)
{
lean_object* v_unused_2564_; 
v_unused_2564_ = lean_ctor_get(v_s_2551_, 4);
lean_dec(v_unused_2564_);
v___x_2557_ = v_s_2551_;
v_isShared_2558_ = v_isSharedCheck_2563_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_natCastSet_2555_);
lean_inc(v_denote_2554_);
lean_inc(v_varMap_2553_);
lean_inc(v_vars_2552_);
lean_dec(v_s_2551_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2563_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v___x_2559_; lean_object* v___x_2561_; 
v___x_2559_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 4, v___x_2559_);
v___x_2561_ = v___x_2557_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v_vars_2552_);
lean_ctor_set(v_reuseFailAlloc_2562_, 1, v_varMap_2553_);
lean_ctor_set(v_reuseFailAlloc_2562_, 2, v_denote_2554_);
lean_ctor_set(v_reuseFailAlloc_2562_, 3, v_natCastSet_2555_);
lean_ctor_set(v_reuseFailAlloc_2562_, 4, v___x_2559_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
lean_ctor_set_uint8(v___x_2561_, sizeof(void*)*5, v___x_2550_);
return v___x_2561_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed(lean_object* v___x_2565_, lean_object* v_s_2566_){
_start:
{
uint8_t v___x_1155__boxed_2567_; lean_object* v_res_2568_; 
v___x_1155__boxed_2567_ = lean_unbox(v___x_2565_);
v_res_2568_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(v___x_1155__boxed_2567_, v_s_2566_);
return v_res_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9(lean_object* v_ring_2569_, lean_object* v_intCastFn_2570_, lean_object* v_inst_2571_, lean_object* v_e_2572_){
_start:
{
lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2573_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed), 14, 3);
lean_closure_set(v___x_2573_, 0, v_ring_2569_);
lean_closure_set(v___x_2573_, 1, v_intCastFn_2570_);
lean_closure_set(v___x_2573_, 2, v_e_2572_);
v___x_2574_ = lean_apply_2(v_inst_2571_, lean_box(0), v___x_2573_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10(lean_object* v_ring_2575_, lean_object* v_inst_2576_, lean_object* v_inst_2577_, lean_object* v_natCasts_2578_, lean_object* v_intCastFn_2579_){
_start:
{
lean_object* v___f_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___f_2580_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9), 4, 3);
lean_closure_set(v___f_2580_, 0, v_ring_2575_);
lean_closure_set(v___f_2580_, 1, v_intCastFn_2579_);
lean_closure_set(v___f_2580_, 2, v_inst_2576_);
v___x_2581_ = lean_unsigned_to_nat(0u);
v___x_2582_ = l_Lean_PersistentArray_forM___redArg(v_inst_2577_, v_natCasts_2578_, v___f_2580_, v___x_2581_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11(lean_object* v_inst_2583_, lean_object* v_inst_2584_, lean_object* v_natCasts_2585_, lean_object* v_toBind_2586_, lean_object* v___x_2587_, lean_object* v_ring_2588_){
_start:
{
lean_object* v___f_2589_; lean_object* v___x_2590_; 
v___f_2589_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10), 5, 4);
lean_closure_set(v___f_2589_, 0, v_ring_2588_);
lean_closure_set(v___f_2589_, 1, v_inst_2583_);
lean_closure_set(v___f_2589_, 2, v_inst_2584_);
lean_closure_set(v___f_2589_, 3, v_natCasts_2585_);
v___x_2590_ = lean_apply_4(v_toBind_2586_, lean_box(0), lean_box(0), v___x_2587_, v___f_2589_);
return v___x_2590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12(lean_object* v_inst_2591_, lean_object* v_toBind_2592_, lean_object* v___f_2593_, lean_object* v_____r_2594_){
_start:
{
lean_object* v_getRing_2595_; lean_object* v___x_2596_; 
v_getRing_2595_ = lean_ctor_get(v_inst_2591_, 0);
lean_inc(v_getRing_2595_);
lean_dec_ref(v_inst_2591_);
v___x_2596_ = lean_apply_4(v_toBind_2592_, lean_box(0), lean_box(0), v_getRing_2595_, v___f_2593_);
return v___x_2596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13(lean_object* v_inst_2597_, lean_object* v_inst_2598_, lean_object* v_toBind_2599_, lean_object* v___x_2600_, lean_object* v_inst_2601_, lean_object* v_modifyRingState_2602_, lean_object* v___f_2603_, lean_object* v_____do__lift_2604_){
_start:
{
lean_object* v_natCasts_2605_; lean_object* v___f_2606_; lean_object* v___f_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v_natCasts_2605_ = lean_ctor_get(v_____do__lift_2604_, 4);
lean_inc_ref(v_natCasts_2605_);
lean_dec_ref(v_____do__lift_2604_);
lean_inc_n(v_toBind_2599_, 2);
v___f_2606_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11), 6, 5);
lean_closure_set(v___f_2606_, 0, v_inst_2597_);
lean_closure_set(v___f_2606_, 1, v_inst_2598_);
lean_closure_set(v___f_2606_, 2, v_natCasts_2605_);
lean_closure_set(v___f_2606_, 3, v_toBind_2599_);
lean_closure_set(v___f_2606_, 4, v___x_2600_);
v___f_2607_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12), 4, 3);
lean_closure_set(v___f_2607_, 0, v_inst_2601_);
lean_closure_set(v___f_2607_, 1, v_toBind_2599_);
lean_closure_set(v___f_2607_, 2, v___f_2606_);
v___x_2608_ = lean_apply_1(v_modifyRingState_2602_, v___f_2603_);
v___x_2609_ = lean_apply_4(v_toBind_2599_, lean_box(0), lean_box(0), v___x_2608_, v___f_2607_);
return v___x_2609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(lean_object* v_arg_2610_, lean_object* v_toPure_2611_, lean_object* v_toBind_2612_, lean_object* v_getRingState_2613_, lean_object* v___f_2614_, lean_object* v_____do__lift_2615_){
_start:
{
lean_object* v___x_2616_; size_t v___x_2617_; size_t v___x_2618_; uint8_t v___x_2619_; 
v___x_2616_ = l_Lean_Expr_appArg_x21(v_____do__lift_2615_);
v___x_2617_ = lean_ptr_addr(v___x_2616_);
lean_dec_ref(v___x_2616_);
v___x_2618_ = lean_ptr_addr(v_arg_2610_);
v___x_2619_ = lean_usize_dec_eq(v___x_2617_, v___x_2618_);
if (v___x_2619_ == 0)
{
lean_object* v___x_2620_; lean_object* v___x_2621_; 
lean_dec(v___f_2614_);
lean_dec(v_getRingState_2613_);
lean_dec(v_toBind_2612_);
v___x_2620_ = lean_box(0);
v___x_2621_ = lean_apply_2(v_toPure_2611_, lean_box(0), v___x_2620_);
return v___x_2621_;
}
else
{
lean_object* v___x_2622_; 
lean_dec(v_toPure_2611_);
v___x_2622_ = lean_apply_4(v_toBind_2612_, lean_box(0), lean_box(0), v_getRingState_2613_, v___f_2614_);
return v___x_2622_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed(lean_object* v_arg_2623_, lean_object* v_toPure_2624_, lean_object* v_toBind_2625_, lean_object* v_getRingState_2626_, lean_object* v___f_2627_, lean_object* v_____do__lift_2628_){
_start:
{
lean_object* v_res_2629_; 
v_res_2629_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(v_arg_2623_, v_toPure_2624_, v_toBind_2625_, v_getRingState_2626_, v___f_2627_, v_____do__lift_2628_);
lean_dec_ref(v_____do__lift_2628_);
lean_dec_ref(v_arg_2623_);
return v_res_2629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(lean_object* v_arg_2630_, lean_object* v_inst_2631_, lean_object* v_inst_2632_, lean_object* v_inst_2633_, lean_object* v_inst_2634_, lean_object* v_inst_2635_, lean_object* v_toBind_2636_, lean_object* v_modifyRingState_2637_, lean_object* v___f_2638_, lean_object* v_arg_2639_, lean_object* v_toPure_2640_, lean_object* v_getRingState_2641_, lean_object* v_____do__lift_2642_){
_start:
{
uint8_t v_hasIntCast_2643_; 
v_hasIntCast_2643_ = lean_ctor_get_uint8(v_____do__lift_2642_, sizeof(void*)*5);
if (v_hasIntCast_2643_ == 0)
{
lean_object* v___x_2644_; 
v___x_2644_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_2630_);
if (!lean_is_scalar(v___x_2644_))
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
lean_dec_ref_known(v___x_2644_, 1);
lean_dec(v_getRingState_2641_);
lean_dec_ref(v_arg_2639_);
lean_dec_ref(v___f_2638_);
lean_dec(v_modifyRingState_2637_);
lean_dec(v_toBind_2636_);
lean_dec(v_inst_2635_);
lean_dec_ref(v_inst_2634_);
lean_dec_ref(v_inst_2633_);
lean_dec_ref(v_inst_2632_);
lean_dec(v_inst_2631_);
v___x_2649_ = lean_box(0);
v___x_2650_ = lean_apply_2(v_toPure_2640_, lean_box(0), v___x_2649_);
return v___x_2650_;
}
else
{
lean_object* v___x_2645_; lean_object* v___f_2646_; lean_object* v___f_2647_; lean_object* v___x_2648_; 
lean_inc_ref(v_inst_2634_);
lean_inc_ref(v_inst_2632_);
v___x_2645_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2631_, v_inst_2632_, v_inst_2633_, v_inst_2634_);
lean_inc(v___x_2645_);
lean_inc_n(v_toBind_2636_, 2);
v___f_2646_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13), 8, 7);
lean_closure_set(v___f_2646_, 0, v_inst_2635_);
lean_closure_set(v___f_2646_, 1, v_inst_2632_);
lean_closure_set(v___f_2646_, 2, v_toBind_2636_);
lean_closure_set(v___f_2646_, 3, v___x_2645_);
lean_closure_set(v___f_2646_, 4, v_inst_2634_);
lean_closure_set(v___f_2646_, 5, v_modifyRingState_2637_);
lean_closure_set(v___f_2646_, 6, v___f_2638_);
v___f_2647_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed), 6, 5);
lean_closure_set(v___f_2647_, 0, v_arg_2639_);
lean_closure_set(v___f_2647_, 1, v_toPure_2640_);
lean_closure_set(v___f_2647_, 2, v_toBind_2636_);
lean_closure_set(v___f_2647_, 3, v_getRingState_2641_);
lean_closure_set(v___f_2647_, 4, v___f_2646_);
v___x_2648_ = lean_apply_4(v_toBind_2636_, lean_box(0), lean_box(0), v___x_2645_, v___f_2647_);
return v___x_2648_;
}
}
else
{
lean_object* v___x_2651_; lean_object* v___x_2652_; 
lean_dec(v_getRingState_2641_);
lean_dec_ref(v_arg_2639_);
lean_dec_ref(v___f_2638_);
lean_dec(v_modifyRingState_2637_);
lean_dec(v_toBind_2636_);
lean_dec(v_inst_2635_);
lean_dec_ref(v_inst_2634_);
lean_dec_ref(v_inst_2633_);
lean_dec_ref(v_inst_2632_);
lean_dec(v_inst_2631_);
v___x_2651_ = lean_box(0);
v___x_2652_ = lean_apply_2(v_toPure_2640_, lean_box(0), v___x_2651_);
return v___x_2652_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed(lean_object* v_arg_2653_, lean_object* v_inst_2654_, lean_object* v_inst_2655_, lean_object* v_inst_2656_, lean_object* v_inst_2657_, lean_object* v_inst_2658_, lean_object* v_toBind_2659_, lean_object* v_modifyRingState_2660_, lean_object* v___f_2661_, lean_object* v_arg_2662_, lean_object* v_toPure_2663_, lean_object* v_getRingState_2664_, lean_object* v_____do__lift_2665_){
_start:
{
lean_object* v_res_2666_; 
v_res_2666_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(v_arg_2653_, v_inst_2654_, v_inst_2655_, v_inst_2656_, v_inst_2657_, v_inst_2658_, v_toBind_2659_, v_modifyRingState_2660_, v___f_2661_, v_arg_2662_, v_toPure_2663_, v_getRingState_2664_, v_____do__lift_2665_);
lean_dec_ref(v_____do__lift_2665_);
lean_dec_ref(v_arg_2653_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(lean_object* v_toPure_2667_, lean_object* v_inst_2668_, lean_object* v___f_2669_, lean_object* v_inst_2670_, lean_object* v_toBind_2671_, lean_object* v___f_2672_, lean_object* v___f_2673_, lean_object* v___f_2674_, lean_object* v___f_2675_, lean_object* v_e_2676_, lean_object* v_inst_2677_, lean_object* v_inst_2678_, lean_object* v_inst_2679_, lean_object* v_inst_2680_, lean_object* v_____x_2681_){
_start:
{
lean_object* v___x_2685_; uint8_t v___x_2686_; 
v___x_2685_ = l_Lean_Expr_cleanupAnnotations(v_____x_2681_);
v___x_2686_ = l_Lean_Expr_isApp(v___x_2685_);
if (v___x_2686_ == 0)
{
lean_dec_ref(v___x_2685_);
lean_dec(v_inst_2680_);
lean_dec_ref(v_inst_2679_);
lean_dec_ref(v_inst_2678_);
lean_dec(v_inst_2677_);
lean_dec_ref(v_e_2676_);
lean_dec_ref(v___f_2675_);
lean_dec_ref(v___f_2674_);
lean_dec_ref(v___f_2673_);
lean_dec(v___f_2672_);
lean_dec(v_toBind_2671_);
lean_dec_ref(v_inst_2670_);
lean_dec_ref(v___f_2669_);
lean_dec_ref(v_inst_2668_);
goto v___jp_2682_;
}
else
{
lean_object* v___x_2687_; uint8_t v___x_2688_; 
v___x_2687_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2685_);
v___x_2688_ = l_Lean_Expr_isApp(v___x_2687_);
if (v___x_2688_ == 0)
{
lean_dec_ref(v___x_2687_);
lean_dec_ref(v___x_2685_);
lean_dec(v_inst_2680_);
lean_dec_ref(v_inst_2679_);
lean_dec_ref(v_inst_2678_);
lean_dec(v_inst_2677_);
lean_dec_ref(v_e_2676_);
lean_dec_ref(v___f_2675_);
lean_dec_ref(v___f_2674_);
lean_dec_ref(v___f_2673_);
lean_dec(v___f_2672_);
lean_dec(v_toBind_2671_);
lean_dec_ref(v_inst_2670_);
lean_dec_ref(v___f_2669_);
lean_dec_ref(v_inst_2668_);
goto v___jp_2682_;
}
else
{
lean_object* v___x_2689_; uint8_t v___x_2690_; 
v___x_2689_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2687_);
v___x_2690_ = l_Lean_Expr_isApp(v___x_2689_);
if (v___x_2690_ == 0)
{
lean_dec_ref(v___x_2689_);
lean_dec_ref(v___x_2687_);
lean_dec_ref(v___x_2685_);
lean_dec(v_inst_2680_);
lean_dec_ref(v_inst_2679_);
lean_dec_ref(v_inst_2678_);
lean_dec(v_inst_2677_);
lean_dec_ref(v_e_2676_);
lean_dec_ref(v___f_2675_);
lean_dec_ref(v___f_2674_);
lean_dec_ref(v___f_2673_);
lean_dec(v___f_2672_);
lean_dec(v_toBind_2671_);
lean_dec_ref(v_inst_2670_);
lean_dec_ref(v___f_2669_);
lean_dec_ref(v_inst_2668_);
goto v___jp_2682_;
}
else
{
lean_object* v_arg_2691_; lean_object* v_arg_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; uint8_t v___x_2695_; 
v_arg_2691_ = lean_ctor_get(v___x_2685_, 1);
lean_inc_ref(v_arg_2691_);
lean_dec_ref(v___x_2685_);
v_arg_2692_ = lean_ctor_get(v___x_2687_, 1);
lean_inc_ref(v_arg_2692_);
lean_dec_ref(v___x_2687_);
v___x_2693_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2689_);
lean_dec_ref(v___x_2689_);
v___x_2694_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_2695_ = l_Lean_Expr_isConstOf(v___x_2693_, v___x_2694_);
if (v___x_2695_ == 0)
{
lean_object* v___x_2696_; uint8_t v___x_2697_; 
lean_dec(v_inst_2680_);
v___x_2696_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2697_ = l_Lean_Expr_isConstOf(v___x_2693_, v___x_2696_);
lean_dec_ref(v___x_2693_);
if (v___x_2697_ == 0)
{
lean_dec_ref(v_arg_2692_);
lean_dec_ref(v_arg_2691_);
lean_dec_ref(v_inst_2679_);
lean_dec_ref(v_inst_2678_);
lean_dec(v_inst_2677_);
lean_dec_ref(v_e_2676_);
lean_dec_ref(v___f_2675_);
lean_dec_ref(v___f_2674_);
lean_dec_ref(v___f_2673_);
lean_dec(v___f_2672_);
lean_dec(v_toBind_2671_);
lean_dec_ref(v_inst_2670_);
lean_dec_ref(v___f_2669_);
lean_dec_ref(v_inst_2668_);
goto v___jp_2682_;
}
else
{
uint8_t v___x_2698_; 
v___x_2698_ = l_Lean_Meta_Sym_isNatValue(v_arg_2691_);
lean_dec_ref(v_arg_2691_);
if (v___x_2698_ == 0)
{
lean_object* v_getRingState_2699_; lean_object* v_modifyRingState_2700_; lean_object* v___f_2701_; lean_object* v___f_2702_; lean_object* v___f_2703_; lean_object* v___f_2704_; lean_object* v___x_2705_; 
v_getRingState_2699_ = lean_ctor_get(v_inst_2668_, 0);
lean_inc_n(v_getRingState_2699_, 2);
v_modifyRingState_2700_ = lean_ctor_get(v_inst_2668_, 1);
lean_inc_n(v_modifyRingState_2700_, 2);
lean_dec_ref(v_inst_2668_);
lean_inc_n(v_toBind_2671_, 4);
lean_inc_ref(v_inst_2670_);
v___f_2701_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2701_, 0, v_modifyRingState_2700_);
lean_closure_set(v___f_2701_, 1, v___f_2669_);
lean_closure_set(v___f_2701_, 2, v_inst_2670_);
lean_closure_set(v___f_2701_, 3, v_toBind_2671_);
lean_closure_set(v___f_2701_, 4, v___f_2672_);
v___f_2702_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5), 4, 3);
lean_closure_set(v___f_2702_, 0, v_toBind_2671_);
lean_closure_set(v___f_2702_, 1, v_getRingState_2699_);
lean_closure_set(v___f_2702_, 2, v___f_2701_);
lean_inc(v_toPure_2667_);
v___f_2703_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed), 7, 6);
lean_closure_set(v___f_2703_, 0, v_arg_2692_);
lean_closure_set(v___f_2703_, 1, v_toPure_2667_);
lean_closure_set(v___f_2703_, 2, v_modifyRingState_2700_);
lean_closure_set(v___f_2703_, 3, v___f_2673_);
lean_closure_set(v___f_2703_, 4, v_toBind_2671_);
lean_closure_set(v___f_2703_, 5, v___f_2702_);
v___f_2704_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7), 11, 10);
lean_closure_set(v___f_2704_, 0, v___f_2674_);
lean_closure_set(v___f_2704_, 1, v___f_2675_);
lean_closure_set(v___f_2704_, 2, v_e_2676_);
lean_closure_set(v___f_2704_, 3, v_inst_2677_);
lean_closure_set(v___f_2704_, 4, v_inst_2678_);
lean_closure_set(v___f_2704_, 5, v_inst_2679_);
lean_closure_set(v___f_2704_, 6, v_inst_2670_);
lean_closure_set(v___f_2704_, 7, v_toBind_2671_);
lean_closure_set(v___f_2704_, 8, v___f_2703_);
lean_closure_set(v___f_2704_, 9, v_toPure_2667_);
v___x_2705_ = lean_apply_4(v_toBind_2671_, lean_box(0), lean_box(0), v_getRingState_2699_, v___f_2704_);
return v___x_2705_;
}
else
{
lean_object* v___x_2706_; lean_object* v___x_2707_; 
lean_dec_ref(v_arg_2692_);
lean_dec_ref(v_inst_2679_);
lean_dec_ref(v_inst_2678_);
lean_dec(v_inst_2677_);
lean_dec_ref(v_e_2676_);
lean_dec_ref(v___f_2675_);
lean_dec_ref(v___f_2674_);
lean_dec_ref(v___f_2673_);
lean_dec(v___f_2672_);
lean_dec(v_toBind_2671_);
lean_dec_ref(v_inst_2670_);
lean_dec_ref(v___f_2669_);
lean_dec_ref(v_inst_2668_);
v___x_2706_ = lean_box(0);
v___x_2707_ = lean_apply_2(v_toPure_2667_, lean_box(0), v___x_2706_);
return v___x_2707_;
}
}
}
else
{
lean_object* v_getRingState_2708_; lean_object* v_modifyRingState_2709_; lean_object* v___x_2710_; lean_object* v___f_2711_; lean_object* v___f_2712_; lean_object* v___x_2713_; 
lean_dec_ref(v___x_2693_);
lean_dec_ref(v_e_2676_);
lean_dec_ref(v___f_2675_);
lean_dec_ref(v___f_2674_);
lean_dec_ref(v___f_2673_);
lean_dec(v___f_2672_);
lean_dec_ref(v___f_2669_);
v_getRingState_2708_ = lean_ctor_get(v_inst_2668_, 0);
lean_inc_n(v_getRingState_2708_, 2);
v_modifyRingState_2709_ = lean_ctor_get(v_inst_2668_, 1);
lean_inc(v_modifyRingState_2709_);
lean_dec_ref(v_inst_2668_);
v___x_2710_ = lean_box(v___x_2695_);
v___f_2711_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_2711_, 0, v___x_2710_);
lean_inc(v_toBind_2671_);
v___f_2712_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed), 13, 12);
lean_closure_set(v___f_2712_, 0, v_arg_2691_);
lean_closure_set(v___f_2712_, 1, v_inst_2677_);
lean_closure_set(v___f_2712_, 2, v_inst_2678_);
lean_closure_set(v___f_2712_, 3, v_inst_2679_);
lean_closure_set(v___f_2712_, 4, v_inst_2670_);
lean_closure_set(v___f_2712_, 5, v_inst_2680_);
lean_closure_set(v___f_2712_, 6, v_toBind_2671_);
lean_closure_set(v___f_2712_, 7, v_modifyRingState_2709_);
lean_closure_set(v___f_2712_, 8, v___f_2711_);
lean_closure_set(v___f_2712_, 9, v_arg_2692_);
lean_closure_set(v___f_2712_, 10, v_toPure_2667_);
lean_closure_set(v___f_2712_, 11, v_getRingState_2708_);
v___x_2713_ = lean_apply_4(v_toBind_2671_, lean_box(0), lean_box(0), v_getRingState_2708_, v___f_2712_);
return v___x_2713_;
}
}
}
}
v___jp_2682_:
{
lean_object* v___x_2683_; lean_object* v___x_2684_; 
v___x_2683_ = lean_box(0);
v___x_2684_ = lean_apply_2(v_toPure_2667_, lean_box(0), v___x_2683_);
return v___x_2684_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed(lean_object* v_toPure_2714_, lean_object* v_inst_2715_, lean_object* v___f_2716_, lean_object* v_inst_2717_, lean_object* v_toBind_2718_, lean_object* v___f_2719_, lean_object* v___f_2720_, lean_object* v___f_2721_, lean_object* v___f_2722_, lean_object* v_e_2723_, lean_object* v_inst_2724_, lean_object* v_inst_2725_, lean_object* v_inst_2726_, lean_object* v_inst_2727_, lean_object* v_____x_2728_){
_start:
{
lean_object* v_res_2729_; 
v_res_2729_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(v_toPure_2714_, v_inst_2715_, v___f_2716_, v_inst_2717_, v_toBind_2718_, v___f_2719_, v___f_2720_, v___f_2721_, v___f_2722_, v_e_2723_, v_inst_2724_, v_inst_2725_, v_inst_2726_, v_inst_2727_, v_____x_2728_);
lean_dec_ref(v_____x_2728_);
return v_res_2729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(lean_object* v_inst_2732_, lean_object* v_inst_2733_, lean_object* v_inst_2734_, lean_object* v_inst_2735_, lean_object* v_inst_2736_, lean_object* v_inst_2737_, lean_object* v_e_2738_){
_start:
{
lean_object* v_toApplicative_2739_; lean_object* v_toBind_2740_; lean_object* v_toPure_2741_; lean_object* v___f_2742_; lean_object* v___f_2743_; lean_object* v___f_2744_; lean_object* v___f_2745_; lean_object* v___f_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___f_2749_; lean_object* v___x_2750_; 
v_toApplicative_2739_ = lean_ctor_get(v_inst_2734_, 0);
v_toBind_2740_ = lean_ctor_get(v_inst_2734_, 1);
lean_inc_n(v_toBind_2740_, 3);
v_toPure_2741_ = lean_ctor_get(v_toApplicative_2739_, 1);
lean_inc(v_toPure_2741_);
lean_inc_ref_n(v_e_2738_, 4);
v___f_2742_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2742_, 0, v_e_2738_);
v___f_2743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__0));
v___f_2744_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__1));
v___f_2745_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2745_, 0, v___f_2743_);
lean_closure_set(v___f_2745_, 1, v___f_2744_);
lean_closure_set(v___f_2745_, 2, v_e_2738_);
lean_inc_ref(v_inst_2736_);
lean_inc_ref(v_inst_2735_);
lean_inc_ref(v_inst_2734_);
lean_inc_n(v_inst_2733_, 2);
lean_inc(v_inst_2732_);
v___f_2746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2746_, 0, v_e_2738_);
lean_closure_set(v___f_2746_, 1, v_inst_2732_);
lean_closure_set(v___f_2746_, 2, v_inst_2733_);
lean_closure_set(v___f_2746_, 3, v_inst_2734_);
lean_closure_set(v___f_2746_, 4, v_inst_2735_);
lean_closure_set(v___f_2746_, 5, v_inst_2736_);
lean_closure_set(v___f_2746_, 6, v_toBind_2740_);
v___x_2747_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_2747_, 0, v_e_2738_);
v___x_2748_ = lean_apply_2(v_inst_2733_, lean_box(0), v___x_2747_);
v___f_2749_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed), 15, 14);
lean_closure_set(v___f_2749_, 0, v_toPure_2741_);
lean_closure_set(v___f_2749_, 1, v_inst_2737_);
lean_closure_set(v___f_2749_, 2, v___f_2742_);
lean_closure_set(v___f_2749_, 3, v_inst_2736_);
lean_closure_set(v___f_2749_, 4, v_toBind_2740_);
lean_closure_set(v___f_2749_, 5, v___f_2746_);
lean_closure_set(v___f_2749_, 6, v___f_2745_);
lean_closure_set(v___f_2749_, 7, v___f_2743_);
lean_closure_set(v___f_2749_, 8, v___f_2744_);
lean_closure_set(v___f_2749_, 9, v_e_2738_);
lean_closure_set(v___f_2749_, 10, v_inst_2733_);
lean_closure_set(v___f_2749_, 11, v_inst_2734_);
lean_closure_set(v___f_2749_, 12, v_inst_2735_);
lean_closure_set(v___f_2749_, 13, v_inst_2732_);
v___x_2750_ = lean_apply_4(v_toBind_2740_, lean_box(0), lean_box(0), v___x_2748_, v___f_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(lean_object* v_m_2751_, lean_object* v_inst_2752_, lean_object* v_inst_2753_, lean_object* v_inst_2754_, lean_object* v_inst_2755_, lean_object* v_inst_2756_, lean_object* v_inst_2757_, lean_object* v_inst_2758_, lean_object* v_e_2759_){
_start:
{
lean_object* v___x_2760_; 
v___x_2760_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(v_inst_2752_, v_inst_2753_, v_inst_2755_, v_inst_2756_, v_inst_2757_, v_inst_2758_, v_e_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___boxed(lean_object* v_m_2761_, lean_object* v_inst_2762_, lean_object* v_inst_2763_, lean_object* v_inst_2764_, lean_object* v_inst_2765_, lean_object* v_inst_2766_, lean_object* v_inst_2767_, lean_object* v_inst_2768_, lean_object* v_e_2769_){
_start:
{
lean_object* v_res_2770_; 
v_res_2770_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(v_m_2761_, v_inst_2762_, v_inst_2763_, v_inst_2764_, v_inst_2765_, v_inst_2766_, v_inst_2767_, v_inst_2768_, v_e_2769_);
lean_dec_ref(v_inst_2764_);
return v_res_2770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_as_2773_, size_t v_i_2774_, size_t v_stop_2775_, lean_object* v_b_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
uint8_t v___x_2785_; 
v___x_2785_ = lean_usize_dec_eq(v_i_2774_, v_stop_2775_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
v___x_2786_ = lean_array_uget_borrowed(v_as_2773_, v_i_2774_);
lean_inc(v___x_2786_);
lean_inc_ref(v_a_2772_);
lean_inc_ref(v_a_2771_);
v___x_2787_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_a_2771_, v_a_2772_, v___x_2786_, v___y_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_);
if (lean_ptr_tag(v___x_2787_) == 0)
{
lean_object* v_a_2788_; size_t v___x_2789_; size_t v___x_2790_; 
v_a_2788_ = lean_ctor_get(v___x_2787_, 0);
lean_inc(v_a_2788_);
lean_dec_ref_known(v___x_2787_, 1);
v___x_2789_ = ((size_t)1ULL);
v___x_2790_ = lean_usize_add(v_i_2774_, v___x_2789_);
v_i_2774_ = v___x_2790_;
v_b_2776_ = v_a_2788_;
goto _start;
}
else
{
lean_dec_ref(v_a_2772_);
lean_dec_ref(v_a_2771_);
return v___x_2787_;
}
}
else
{
lean_object* v___x_2792_; 
lean_dec_ref(v_a_2772_);
lean_dec_ref(v_a_2771_);
v___x_2792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2792_, 0, v_b_2776_);
return v___x_2792_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg___boxed(lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_as_2795_, lean_object* v_i_2796_, lean_object* v_stop_2797_, lean_object* v_b_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_){
_start:
{
size_t v_i_boxed_2807_; size_t v_stop_boxed_2808_; lean_object* v_res_2809_; 
v_i_boxed_2807_ = lean_unbox_usize(v_i_2796_);
lean_dec(v_i_2796_);
v_stop_boxed_2808_ = lean_unbox_usize(v_stop_2797_);
lean_dec(v_stop_2797_);
v_res_2809_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2793_, v_a_2794_, v_as_2795_, v_i_boxed_2807_, v_stop_boxed_2808_, v_b_2798_, v___y_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec_ref(v___y_2800_);
lean_dec(v___y_2799_);
lean_dec_ref(v_as_2795_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_x_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_){
_start:
{
if (lean_ptr_tag(v_x_2812_) == 0)
{
lean_object* v_cs_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2839_; 
v_cs_2825_ = lean_ctor_get(v_x_2812_, 0);
v_isSharedCheck_2839_ = !lean_is_exclusive(v_x_2812_);
if (v_isSharedCheck_2839_ == 0)
{
v___x_2827_ = v_x_2812_;
v_isShared_2828_ = v_isSharedCheck_2839_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_cs_2825_);
lean_dec(v_x_2812_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2839_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; uint8_t v___x_2832_; 
v___x_2829_ = lean_unsigned_to_nat(0u);
v___x_2830_ = lean_array_get_size(v_cs_2825_);
v___x_2831_ = lean_box(0);
v___x_2832_ = lean_nat_dec_lt(v___x_2829_, v___x_2830_);
if (v___x_2832_ == 0)
{
lean_object* v___x_2834_; 
lean_dec_ref(v_cs_2825_);
lean_dec_ref(v_a_2811_);
lean_dec_ref(v_a_2810_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2831_);
v___x_2834_ = v___x_2827_;
goto v_reusejp_2833_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v___x_2831_);
v___x_2834_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2833_;
}
v_reusejp_2833_:
{
return v___x_2834_;
}
}
else
{
size_t v___x_2836_; size_t v___x_2837_; lean_object* v___x_2838_; 
lean_del_object(v___x_2827_);
v___x_2836_ = ((size_t)0ULL);
v___x_2837_ = lean_usize_of_nat(v___x_2830_);
v___x_2838_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2810_, v_a_2811_, v_cs_2825_, v___x_2836_, v___x_2837_, v___x_2831_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
lean_dec_ref(v_cs_2825_);
return v___x_2838_;
}
}
}
else
{
lean_object* v_vs_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2854_; 
v_vs_2840_ = lean_ctor_get(v_x_2812_, 0);
v_isSharedCheck_2854_ = !lean_is_exclusive(v_x_2812_);
if (v_isSharedCheck_2854_ == 0)
{
v___x_2842_ = v_x_2812_;
v_isShared_2843_ = v_isSharedCheck_2854_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_vs_2840_);
lean_dec(v_x_2812_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2854_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; uint8_t v___x_2847_; 
v___x_2844_ = lean_unsigned_to_nat(0u);
v___x_2845_ = lean_array_get_size(v_vs_2840_);
v___x_2846_ = lean_box(0);
v___x_2847_ = lean_nat_dec_lt(v___x_2844_, v___x_2845_);
if (v___x_2847_ == 0)
{
lean_object* v___x_2849_; 
lean_dec_ref(v_vs_2840_);
lean_dec_ref(v_a_2811_);
lean_dec_ref(v_a_2810_);
if (v_isShared_2843_ == 0)
{
lean_ctor_set_tag(v___x_2842_, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2846_);
v___x_2849_ = v___x_2842_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2846_);
v___x_2849_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
return v___x_2849_;
}
}
else
{
size_t v___x_2851_; size_t v___x_2852_; lean_object* v___x_2853_; 
lean_del_object(v___x_2842_);
v___x_2851_ = ((size_t)0ULL);
v___x_2852_ = lean_usize_of_nat(v___x_2845_);
v___x_2853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2810_, v_a_2811_, v_vs_2840_, v___x_2851_, v___x_2852_, v___x_2846_, v___y_2814_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
lean_dec_ref(v_vs_2840_);
return v___x_2853_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(lean_object* v_a_2855_, lean_object* v_a_2856_, lean_object* v_as_2857_, size_t v_i_2858_, size_t v_stop_2859_, lean_object* v_b_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_){
_start:
{
uint8_t v___x_2873_; 
v___x_2873_ = lean_usize_dec_eq(v_i_2858_, v_stop_2859_);
if (v___x_2873_ == 0)
{
lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2874_ = lean_array_uget_borrowed(v_as_2857_, v_i_2858_);
lean_inc(v___x_2874_);
lean_inc_ref(v_a_2856_);
lean_inc_ref(v_a_2855_);
v___x_2875_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2855_, v_a_2856_, v___x_2874_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_);
if (lean_ptr_tag(v___x_2875_) == 0)
{
lean_object* v_a_2876_; size_t v___x_2877_; size_t v___x_2878_; 
v_a_2876_ = lean_ctor_get(v___x_2875_, 0);
lean_inc(v_a_2876_);
lean_dec_ref_known(v___x_2875_, 1);
v___x_2877_ = ((size_t)1ULL);
v___x_2878_ = lean_usize_add(v_i_2858_, v___x_2877_);
v_i_2858_ = v___x_2878_;
v_b_2860_ = v_a_2876_;
goto _start;
}
else
{
lean_dec_ref(v_a_2856_);
lean_dec_ref(v_a_2855_);
return v___x_2875_;
}
}
else
{
lean_object* v___x_2880_; 
lean_dec_ref(v_a_2856_);
lean_dec_ref(v_a_2855_);
v___x_2880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2880_, 0, v_b_2860_);
return v___x_2880_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23___boxed(lean_object** _args){
lean_object* v_a_2881_ = _args[0];
lean_object* v_a_2882_ = _args[1];
lean_object* v_as_2883_ = _args[2];
lean_object* v_i_2884_ = _args[3];
lean_object* v_stop_2885_ = _args[4];
lean_object* v_b_2886_ = _args[5];
lean_object* v___y_2887_ = _args[6];
lean_object* v___y_2888_ = _args[7];
lean_object* v___y_2889_ = _args[8];
lean_object* v___y_2890_ = _args[9];
lean_object* v___y_2891_ = _args[10];
lean_object* v___y_2892_ = _args[11];
lean_object* v___y_2893_ = _args[12];
lean_object* v___y_2894_ = _args[13];
lean_object* v___y_2895_ = _args[14];
lean_object* v___y_2896_ = _args[15];
lean_object* v___y_2897_ = _args[16];
lean_object* v___y_2898_ = _args[17];
_start:
{
size_t v_i_boxed_2899_; size_t v_stop_boxed_2900_; lean_object* v_res_2901_; 
v_i_boxed_2899_ = lean_unbox_usize(v_i_2884_);
lean_dec(v_i_2884_);
v_stop_boxed_2900_ = lean_unbox_usize(v_stop_2885_);
lean_dec(v_stop_2885_);
v_res_2901_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2881_, v_a_2882_, v_as_2883_, v_i_boxed_2899_, v_stop_boxed_2900_, v_b_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_);
lean_dec(v___y_2897_);
lean_dec_ref(v___y_2896_);
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
lean_dec(v___y_2893_);
lean_dec_ref(v___y_2892_);
lean_dec(v___y_2891_);
lean_dec_ref(v___y_2890_);
lean_dec(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec(v___y_2887_);
lean_dec_ref(v_as_2883_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22___boxed(lean_object* v_a_2902_, lean_object* v_a_2903_, lean_object* v_x_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_){
_start:
{
lean_object* v_res_2917_; 
v_res_2917_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2902_, v_a_2903_, v_x_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_);
lean_dec(v___y_2915_);
lean_dec_ref(v___y_2914_);
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v___y_2907_);
lean_dec(v___y_2906_);
lean_dec(v___y_2905_);
return v_res_2917_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0(void){
_start:
{
lean_object* v___x_2918_; 
v___x_2918_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_x_2921_, size_t v_x_2922_, size_t v_x_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_){
_start:
{
if (lean_ptr_tag(v_x_2921_) == 0)
{
lean_object* v_cs_2936_; lean_object* v___x_2937_; size_t v___x_2938_; lean_object* v_j_2939_; lean_object* v___x_2940_; size_t v___x_2941_; size_t v___x_2942_; size_t v___x_2943_; size_t v___x_2944_; size_t v___x_2945_; size_t v___x_2946_; lean_object* v___x_2947_; 
v_cs_2936_ = lean_ctor_get(v_x_2921_, 0);
lean_inc_ref(v_cs_2936_);
lean_dec_ref_known(v_x_2921_, 1);
v___x_2937_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0);
v___x_2938_ = lean_usize_shift_right(v_x_2922_, v_x_2923_);
v_j_2939_ = lean_usize_to_nat(v___x_2938_);
v___x_2940_ = lean_array_get_borrowed(v___x_2937_, v_cs_2936_, v_j_2939_);
v___x_2941_ = ((size_t)1ULL);
v___x_2942_ = lean_usize_shift_left(v___x_2941_, v_x_2923_);
v___x_2943_ = lean_usize_sub(v___x_2942_, v___x_2941_);
v___x_2944_ = lean_usize_land(v_x_2922_, v___x_2943_);
v___x_2945_ = ((size_t)5ULL);
v___x_2946_ = lean_usize_sub(v_x_2923_, v___x_2945_);
lean_inc(v___x_2940_);
lean_inc_ref(v_a_2920_);
lean_inc_ref(v_a_2919_);
v___x_2947_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2919_, v_a_2920_, v___x_2940_, v___x_2944_, v___x_2946_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
if (lean_ptr_tag(v___x_2947_) == 0)
{
lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2962_; 
v_isSharedCheck_2962_ = !lean_is_exclusive(v___x_2947_);
if (v_isSharedCheck_2962_ == 0)
{
lean_object* v_unused_2963_; 
v_unused_2963_ = lean_ctor_get(v___x_2947_, 0);
lean_dec(v_unused_2963_);
v___x_2949_ = v___x_2947_;
v_isShared_2950_ = v_isSharedCheck_2962_;
goto v_resetjp_2948_;
}
else
{
lean_dec(v___x_2947_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2962_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; uint8_t v___x_2955_; 
v___x_2951_ = lean_unsigned_to_nat(1u);
v___x_2952_ = lean_nat_add(v_j_2939_, v___x_2951_);
lean_dec(v_j_2939_);
v___x_2953_ = lean_array_get_size(v_cs_2936_);
v___x_2954_ = lean_box(0);
v___x_2955_ = lean_nat_dec_lt(v___x_2952_, v___x_2953_);
if (v___x_2955_ == 0)
{
lean_object* v___x_2957_; 
lean_dec(v___x_2952_);
lean_dec_ref(v_cs_2936_);
lean_dec_ref(v_a_2920_);
lean_dec_ref(v_a_2919_);
if (v_isShared_2950_ == 0)
{
lean_ctor_set(v___x_2949_, 0, v___x_2954_);
v___x_2957_ = v___x_2949_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v___x_2954_);
v___x_2957_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
return v___x_2957_;
}
}
else
{
size_t v___x_2959_; size_t v___x_2960_; lean_object* v___x_2961_; 
lean_del_object(v___x_2949_);
v___x_2959_ = lean_usize_of_nat(v___x_2952_);
lean_dec(v___x_2952_);
v___x_2960_ = lean_usize_of_nat(v___x_2953_);
v___x_2961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2919_, v_a_2920_, v_cs_2936_, v___x_2959_, v___x_2960_, v___x_2954_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
lean_dec_ref(v_cs_2936_);
return v___x_2961_;
}
}
}
else
{
lean_dec(v_j_2939_);
lean_dec_ref(v_cs_2936_);
lean_dec_ref(v_a_2920_);
lean_dec_ref(v_a_2919_);
return v___x_2947_;
}
}
else
{
lean_object* v_vs_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_2978_; 
v_vs_2964_ = lean_ctor_get(v_x_2921_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v_x_2921_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2966_ = v_x_2921_;
v_isShared_2967_ = v_isSharedCheck_2978_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_vs_2964_);
lean_dec(v_x_2921_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_2978_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; uint8_t v___x_2971_; 
v___x_2968_ = lean_usize_to_nat(v_x_2922_);
v___x_2969_ = lean_array_get_size(v_vs_2964_);
v___x_2970_ = lean_box(0);
v___x_2971_ = lean_nat_dec_lt(v___x_2968_, v___x_2969_);
if (v___x_2971_ == 0)
{
lean_object* v___x_2973_; 
lean_dec(v___x_2968_);
lean_dec_ref(v_vs_2964_);
lean_dec_ref(v_a_2920_);
lean_dec_ref(v_a_2919_);
if (v_isShared_2967_ == 0)
{
lean_ctor_set_tag(v___x_2966_, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2970_);
v___x_2973_ = v___x_2966_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2970_);
v___x_2973_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
return v___x_2973_;
}
}
else
{
size_t v___x_2975_; size_t v___x_2976_; lean_object* v___x_2977_; 
lean_del_object(v___x_2966_);
v___x_2975_ = lean_usize_of_nat(v___x_2968_);
lean_dec(v___x_2968_);
v___x_2976_ = lean_usize_of_nat(v___x_2969_);
v___x_2977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2919_, v_a_2920_, v_vs_2964_, v___x_2975_, v___x_2976_, v___x_2970_, v___y_2925_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
lean_dec_ref(v_vs_2964_);
return v___x_2977_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___boxed(lean_object** _args){
lean_object* v_a_2979_ = _args[0];
lean_object* v_a_2980_ = _args[1];
lean_object* v_x_2981_ = _args[2];
lean_object* v_x_2982_ = _args[3];
lean_object* v_x_2983_ = _args[4];
lean_object* v___y_2984_ = _args[5];
lean_object* v___y_2985_ = _args[6];
lean_object* v___y_2986_ = _args[7];
lean_object* v___y_2987_ = _args[8];
lean_object* v___y_2988_ = _args[9];
lean_object* v___y_2989_ = _args[10];
lean_object* v___y_2990_ = _args[11];
lean_object* v___y_2991_ = _args[12];
lean_object* v___y_2992_ = _args[13];
lean_object* v___y_2993_ = _args[14];
lean_object* v___y_2994_ = _args[15];
lean_object* v___y_2995_ = _args[16];
_start:
{
size_t v_x_111707__boxed_2996_; size_t v_x_111708__boxed_2997_; lean_object* v_res_2998_; 
v_x_111707__boxed_2996_ = lean_unbox_usize(v_x_2982_);
lean_dec(v_x_2982_);
v_x_111708__boxed_2997_ = lean_unbox_usize(v_x_2983_);
lean_dec(v_x_2983_);
v_res_2998_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2979_, v_a_2980_, v_x_2981_, v_x_111707__boxed_2996_, v_x_111708__boxed_2997_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
lean_dec(v___y_2994_);
lean_dec_ref(v___y_2993_);
lean_dec(v___y_2992_);
lean_dec_ref(v___y_2991_);
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec(v___y_2985_);
lean_dec(v___y_2984_);
return v_res_2998_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_t_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
lean_object* v_root_3014_; lean_object* v_tail_3015_; lean_object* v___x_3016_; 
v_root_3014_ = lean_ctor_get(v_t_3001_, 0);
lean_inc_ref(v_root_3014_);
v_tail_3015_ = lean_ctor_get(v_t_3001_, 1);
lean_inc_ref(v_tail_3015_);
lean_dec_ref(v_t_3001_);
lean_inc_ref(v_a_3000_);
lean_inc_ref(v_a_2999_);
v___x_3016_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2999_, v_a_3000_, v_root_3014_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_);
if (lean_ptr_tag(v___x_3016_) == 0)
{
lean_object* v___x_3018_; uint8_t v_isShared_3019_; uint8_t v_isSharedCheck_3030_; 
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_3016_);
if (v_isSharedCheck_3030_ == 0)
{
lean_object* v_unused_3031_; 
v_unused_3031_ = lean_ctor_get(v___x_3016_, 0);
lean_dec(v_unused_3031_);
v___x_3018_ = v___x_3016_;
v_isShared_3019_ = v_isSharedCheck_3030_;
goto v_resetjp_3017_;
}
else
{
lean_dec(v___x_3016_);
v___x_3018_ = lean_box(0);
v_isShared_3019_ = v_isSharedCheck_3030_;
goto v_resetjp_3017_;
}
v_resetjp_3017_:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; 
v___x_3020_ = lean_unsigned_to_nat(0u);
v___x_3021_ = lean_array_get_size(v_tail_3015_);
v___x_3022_ = lean_box(0);
v___x_3023_ = lean_nat_dec_lt(v___x_3020_, v___x_3021_);
if (v___x_3023_ == 0)
{
lean_object* v___x_3025_; 
lean_dec_ref(v_tail_3015_);
lean_dec_ref(v_a_3000_);
lean_dec_ref(v_a_2999_);
if (v_isShared_3019_ == 0)
{
lean_ctor_set(v___x_3018_, 0, v___x_3022_);
v___x_3025_ = v___x_3018_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v___x_3022_);
v___x_3025_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
return v___x_3025_;
}
}
else
{
size_t v___x_3027_; size_t v___x_3028_; lean_object* v___x_3029_; 
lean_del_object(v___x_3018_);
v___x_3027_ = ((size_t)0ULL);
v___x_3028_ = lean_usize_of_nat(v___x_3021_);
v___x_3029_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2999_, v_a_3000_, v_tail_3015_, v___x_3027_, v___x_3028_, v___x_3022_, v___y_3003_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_);
lean_dec_ref(v_tail_3015_);
return v___x_3029_;
}
}
}
else
{
lean_dec_ref(v_tail_3015_);
lean_dec_ref(v_a_3000_);
lean_dec_ref(v_a_2999_);
return v___x_3016_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18___boxed(lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_t_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_){
_start:
{
lean_object* v_res_3047_; 
v_res_3047_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(v_a_3032_, v_a_3033_, v_t_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_);
lean_dec(v___y_3045_);
lean_dec_ref(v___y_3044_);
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3042_);
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec(v___y_3035_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_t_3050_, lean_object* v_start_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_){
_start:
{
lean_object* v___x_3064_; uint8_t v___x_3065_; 
v___x_3064_ = lean_unsigned_to_nat(0u);
v___x_3065_ = lean_nat_dec_eq(v_start_3051_, v___x_3064_);
if (v___x_3065_ == 0)
{
lean_object* v_root_3066_; lean_object* v_tail_3067_; size_t v_shift_3068_; lean_object* v_tailOff_3069_; uint8_t v___x_3070_; 
v_root_3066_ = lean_ctor_get(v_t_3050_, 0);
lean_inc_ref(v_root_3066_);
v_tail_3067_ = lean_ctor_get(v_t_3050_, 1);
lean_inc_ref(v_tail_3067_);
v_shift_3068_ = lean_ctor_get_usize(v_t_3050_, 4);
v_tailOff_3069_ = lean_ctor_get(v_t_3050_, 3);
lean_inc(v_tailOff_3069_);
lean_dec_ref(v_t_3050_);
v___x_3070_ = lean_nat_dec_le(v_tailOff_3069_, v_start_3051_);
if (v___x_3070_ == 0)
{
size_t v___x_3071_; lean_object* v___x_3072_; 
lean_dec(v_tailOff_3069_);
v___x_3071_ = lean_usize_of_nat(v_start_3051_);
lean_inc_ref(v_a_3049_);
lean_inc_ref(v_a_3048_);
v___x_3072_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_3048_, v_a_3049_, v_root_3066_, v___x_3071_, v_shift_3068_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
if (lean_ptr_tag(v___x_3072_) == 0)
{
lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3085_; 
v_isSharedCheck_3085_ = !lean_is_exclusive(v___x_3072_);
if (v_isSharedCheck_3085_ == 0)
{
lean_object* v_unused_3086_; 
v_unused_3086_ = lean_ctor_get(v___x_3072_, 0);
lean_dec(v_unused_3086_);
v___x_3074_ = v___x_3072_;
v_isShared_3075_ = v_isSharedCheck_3085_;
goto v_resetjp_3073_;
}
else
{
lean_dec(v___x_3072_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3085_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; uint8_t v___x_3078_; 
v___x_3076_ = lean_array_get_size(v_tail_3067_);
v___x_3077_ = lean_box(0);
v___x_3078_ = lean_nat_dec_lt(v___x_3064_, v___x_3076_);
if (v___x_3078_ == 0)
{
lean_object* v___x_3080_; 
lean_dec_ref(v_tail_3067_);
lean_dec_ref(v_a_3049_);
lean_dec_ref(v_a_3048_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 0, v___x_3077_);
v___x_3080_ = v___x_3074_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3081_; 
v_reuseFailAlloc_3081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3081_, 0, v___x_3077_);
v___x_3080_ = v_reuseFailAlloc_3081_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
return v___x_3080_;
}
}
else
{
size_t v___x_3082_; size_t v___x_3083_; lean_object* v___x_3084_; 
lean_del_object(v___x_3074_);
v___x_3082_ = ((size_t)0ULL);
v___x_3083_ = lean_usize_of_nat(v___x_3076_);
v___x_3084_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_3048_, v_a_3049_, v_tail_3067_, v___x_3082_, v___x_3083_, v___x_3077_, v___y_3053_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
lean_dec_ref(v_tail_3067_);
return v___x_3084_;
}
}
}
else
{
lean_dec_ref(v_tail_3067_);
lean_dec_ref(v_a_3049_);
lean_dec_ref(v_a_3048_);
return v___x_3072_;
}
}
else
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; uint8_t v___x_3090_; 
lean_dec_ref(v_root_3066_);
v___x_3087_ = lean_nat_sub(v_start_3051_, v_tailOff_3069_);
lean_dec(v_tailOff_3069_);
v___x_3088_ = lean_array_get_size(v_tail_3067_);
v___x_3089_ = lean_box(0);
v___x_3090_ = lean_nat_dec_lt(v___x_3087_, v___x_3088_);
if (v___x_3090_ == 0)
{
lean_object* v___x_3091_; 
lean_dec(v___x_3087_);
lean_dec_ref(v_tail_3067_);
lean_dec_ref(v_a_3049_);
lean_dec_ref(v_a_3048_);
v___x_3091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3091_, 0, v___x_3089_);
return v___x_3091_;
}
else
{
size_t v___x_3092_; size_t v___x_3093_; lean_object* v___x_3094_; 
v___x_3092_ = lean_usize_of_nat(v___x_3087_);
lean_dec(v___x_3087_);
v___x_3093_ = lean_usize_of_nat(v___x_3088_);
v___x_3094_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_3048_, v_a_3049_, v_tail_3067_, v___x_3092_, v___x_3093_, v___x_3089_, v___y_3053_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
lean_dec_ref(v_tail_3067_);
return v___x_3094_;
}
}
}
else
{
lean_object* v___x_3095_; 
v___x_3095_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(v_a_3048_, v_a_3049_, v_t_3050_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
return v___x_3095_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8___boxed(lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_t_3098_, lean_object* v_start_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(v_a_3096_, v_a_3097_, v_t_3098_, v_start_3099_, v___y_3100_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
lean_dec(v___y_3110_);
lean_dec_ref(v___y_3109_);
lean_dec(v___y_3108_);
lean_dec_ref(v___y_3107_);
lean_dec(v___y_3106_);
lean_dec_ref(v___y_3105_);
lean_dec(v___y_3104_);
lean_dec_ref(v___y_3103_);
lean_dec(v___y_3102_);
lean_dec(v___y_3101_);
lean_dec(v___y_3100_);
lean_dec(v_start_3099_);
return v_res_3112_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_keys_3113_, lean_object* v_k_3114_, uint8_t v_miss_3115_, size_t v_i_3116_){
_start:
{
size_t v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = lean_array_size(v_keys_3113_);
v___x_3118_ = lean_usize_dec_lt(v_i_3116_, v___x_3117_);
if (v___x_3118_ == 0)
{
return v_miss_3115_;
}
else
{
lean_object* v_key_3119_; size_t v___x_3120_; size_t v___x_3121_; uint8_t v___x_3122_; 
v_key_3119_ = lean_array_uget_borrowed(v_keys_3113_, v_i_3116_);
v___x_3120_ = lean_ptr_addr(v_k_3114_);
v___x_3121_ = lean_ptr_addr(v_key_3119_);
v___x_3122_ = lean_usize_dec_eq(v___x_3120_, v___x_3121_);
if (v___x_3122_ == 0)
{
size_t v___x_3123_; size_t v___x_3124_; 
v___x_3123_ = ((size_t)1ULL);
v___x_3124_ = lean_usize_add(v_i_3116_, v___x_3123_);
v_i_3116_ = v___x_3124_;
goto _start;
}
else
{
return v___x_3122_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_keys_3126_, lean_object* v_k_3127_, lean_object* v_miss_3128_, lean_object* v_i_3129_){
_start:
{
uint8_t v_miss_boxed_3130_; size_t v_i_boxed_3131_; uint8_t v_res_3132_; lean_object* v_r_3133_; 
v_miss_boxed_3130_ = lean_unbox(v_miss_3128_);
v_i_boxed_3131_ = lean_unbox_usize(v_i_3129_);
lean_dec(v_i_3129_);
v_res_3132_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_keys_3126_, v_k_3127_, v_miss_boxed_3130_, v_i_boxed_3131_);
lean_dec_ref(v_k_3127_);
lean_dec_ref(v_keys_3126_);
v_r_3133_ = lean_box(v_res_3132_);
return v_r_3133_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(lean_object* v_x_3134_, size_t v_x_3135_, lean_object* v_x_3136_){
_start:
{
if (lean_ptr_tag(v_x_3134_) == 0)
{
lean_object* v_es_3137_; lean_object* v___x_3138_; size_t v___x_3139_; size_t v___x_3140_; lean_object* v_j_3141_; lean_object* v___x_3142_; 
v_es_3137_ = lean_ctor_get(v_x_3134_, 0);
v___x_3138_ = lean_box(2);
v___x_3139_ = ((size_t)31ULL);
v___x_3140_ = lean_usize_land(v_x_3135_, v___x_3139_);
v_j_3141_ = lean_usize_to_nat(v___x_3140_);
v___x_3142_ = lean_array_get_borrowed(v___x_3138_, v_es_3137_, v_j_3141_);
lean_dec(v_j_3141_);
switch(lean_obj_tag(v___x_3142_))
{
case 0:
{
lean_object* v_key_3143_; size_t v___x_3144_; size_t v___x_3145_; uint8_t v___x_3146_; 
v_key_3143_ = lean_ctor_get(v___x_3142_, 0);
v___x_3144_ = lean_ptr_addr(v_x_3136_);
v___x_3145_ = lean_ptr_addr(v_key_3143_);
v___x_3146_ = lean_usize_dec_eq(v___x_3144_, v___x_3145_);
return v___x_3146_;
}
case 1:
{
lean_object* v_node_3147_; size_t v___x_3148_; size_t v___x_3149_; 
v_node_3147_ = lean_ctor_get(v___x_3142_, 0);
v___x_3148_ = ((size_t)5ULL);
v___x_3149_ = lean_usize_shift_right(v_x_3135_, v___x_3148_);
v_x_3134_ = v_node_3147_;
v_x_3135_ = v___x_3149_;
goto _start;
}
case 2:
{
uint8_t v___x_3151_; 
v___x_3151_ = 0;
return v___x_3151_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3152_; uint8_t v___x_3153_; size_t v_i_3154_; uint8_t v___x_3155_; 
v_ks_3152_ = lean_ctor_get(v_x_3134_, 0);
v___x_3153_ = 0;
v_i_3154_ = ((size_t)0ULL);
v___x_3155_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_ks_3152_, v_x_3136_, v___x_3153_, v_i_3154_);
return v___x_3155_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_3156_, lean_object* v_x_3157_, lean_object* v_x_3158_){
_start:
{
size_t v_x_112035__boxed_3159_; uint8_t v_res_3160_; lean_object* v_r_3161_; 
v_x_112035__boxed_3159_ = lean_unbox_usize(v_x_3157_);
lean_dec(v_x_3157_);
v_res_3160_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_3156_, v_x_112035__boxed_3159_, v_x_3158_);
lean_dec_ref(v_x_3158_);
lean_dec_ref(v_x_3156_);
v_r_3161_ = lean_box(v_res_3160_);
return v_r_3161_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(lean_object* v_x_3162_, lean_object* v_x_3163_){
_start:
{
size_t v___x_3164_; size_t v___x_3165_; size_t v___x_3166_; uint64_t v___x_3167_; size_t v___x_3168_; uint8_t v___x_3169_; 
v___x_3164_ = lean_ptr_addr(v_x_3163_);
v___x_3165_ = ((size_t)3ULL);
v___x_3166_ = lean_usize_shift_right(v___x_3164_, v___x_3165_);
v___x_3167_ = lean_usize_to_uint64(v___x_3166_);
v___x_3168_ = lean_uint64_to_usize(v___x_3167_);
v___x_3169_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_3162_, v___x_3168_, v_x_3163_);
return v___x_3169_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg___boxed(lean_object* v_x_3170_, lean_object* v_x_3171_){
_start:
{
uint8_t v_res_3172_; lean_object* v_r_3173_; 
v_res_3172_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_x_3170_, v_x_3171_);
lean_dec_ref(v_x_3171_);
lean_dec_ref(v_x_3170_);
v_r_3173_ = lean_box(v_res_3172_);
return v_r_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0(lean_object* v_a_3174_, lean_object* v_s_3175_){
_start:
{
lean_object* v_id_3176_; lean_object* v_type_3177_; lean_object* v_u_3178_; lean_object* v_ringInst_3179_; lean_object* v_semiringInst_3180_; lean_object* v_charInst_x3f_3181_; uint8_t v_symbolicChar_3182_; lean_object* v_addFn_x3f_3183_; lean_object* v_mulFn_x3f_3184_; lean_object* v_subFn_x3f_3185_; lean_object* v_negFn_x3f_3186_; lean_object* v_powFn_x3f_3187_; lean_object* v_natCastFn_x3f_3188_; lean_object* v_natSMulFn_x3f_3189_; lean_object* v_intSMulFn_x3f_3190_; lean_object* v_one_x3f_3191_; lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3199_; 
v_id_3176_ = lean_ctor_get(v_s_3175_, 0);
v_type_3177_ = lean_ctor_get(v_s_3175_, 1);
v_u_3178_ = lean_ctor_get(v_s_3175_, 2);
v_ringInst_3179_ = lean_ctor_get(v_s_3175_, 3);
v_semiringInst_3180_ = lean_ctor_get(v_s_3175_, 4);
v_charInst_x3f_3181_ = lean_ctor_get(v_s_3175_, 5);
v_symbolicChar_3182_ = lean_ctor_get_uint8(v_s_3175_, sizeof(void*)*16);
v_addFn_x3f_3183_ = lean_ctor_get(v_s_3175_, 6);
v_mulFn_x3f_3184_ = lean_ctor_get(v_s_3175_, 7);
v_subFn_x3f_3185_ = lean_ctor_get(v_s_3175_, 8);
v_negFn_x3f_3186_ = lean_ctor_get(v_s_3175_, 9);
v_powFn_x3f_3187_ = lean_ctor_get(v_s_3175_, 10);
v_natCastFn_x3f_3188_ = lean_ctor_get(v_s_3175_, 12);
v_natSMulFn_x3f_3189_ = lean_ctor_get(v_s_3175_, 13);
v_intSMulFn_x3f_3190_ = lean_ctor_get(v_s_3175_, 14);
v_one_x3f_3191_ = lean_ctor_get(v_s_3175_, 15);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_s_3175_);
if (v_isSharedCheck_3199_ == 0)
{
lean_object* v_unused_3200_; 
v_unused_3200_ = lean_ctor_get(v_s_3175_, 11);
lean_dec(v_unused_3200_);
v___x_3193_ = v_s_3175_;
v_isShared_3194_ = v_isSharedCheck_3199_;
goto v_resetjp_3192_;
}
else
{
lean_inc(v_one_x3f_3191_);
lean_inc(v_intSMulFn_x3f_3190_);
lean_inc(v_natSMulFn_x3f_3189_);
lean_inc(v_natCastFn_x3f_3188_);
lean_inc(v_powFn_x3f_3187_);
lean_inc(v_negFn_x3f_3186_);
lean_inc(v_subFn_x3f_3185_);
lean_inc(v_mulFn_x3f_3184_);
lean_inc(v_addFn_x3f_3183_);
lean_inc(v_charInst_x3f_3181_);
lean_inc(v_semiringInst_3180_);
lean_inc(v_ringInst_3179_);
lean_inc(v_u_3178_);
lean_inc(v_type_3177_);
lean_inc(v_id_3176_);
lean_dec(v_s_3175_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3199_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
lean_object* v___x_3195_; lean_object* v___x_3197_; 
v___x_3195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3195_, 0, v_a_3174_);
if (v_isShared_3194_ == 0)
{
lean_ctor_set(v___x_3193_, 11, v___x_3195_);
v___x_3197_ = v___x_3193_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v_id_3176_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v_type_3177_);
lean_ctor_set(v_reuseFailAlloc_3198_, 2, v_u_3178_);
lean_ctor_set(v_reuseFailAlloc_3198_, 3, v_ringInst_3179_);
lean_ctor_set(v_reuseFailAlloc_3198_, 4, v_semiringInst_3180_);
lean_ctor_set(v_reuseFailAlloc_3198_, 5, v_charInst_x3f_3181_);
lean_ctor_set(v_reuseFailAlloc_3198_, 6, v_addFn_x3f_3183_);
lean_ctor_set(v_reuseFailAlloc_3198_, 7, v_mulFn_x3f_3184_);
lean_ctor_set(v_reuseFailAlloc_3198_, 8, v_subFn_x3f_3185_);
lean_ctor_set(v_reuseFailAlloc_3198_, 9, v_negFn_x3f_3186_);
lean_ctor_set(v_reuseFailAlloc_3198_, 10, v_powFn_x3f_3187_);
lean_ctor_set(v_reuseFailAlloc_3198_, 11, v___x_3195_);
lean_ctor_set(v_reuseFailAlloc_3198_, 12, v_natCastFn_x3f_3188_);
lean_ctor_set(v_reuseFailAlloc_3198_, 13, v_natSMulFn_x3f_3189_);
lean_ctor_set(v_reuseFailAlloc_3198_, 14, v_intSMulFn_x3f_3190_);
lean_ctor_set(v_reuseFailAlloc_3198_, 15, v_one_x3f_3191_);
lean_ctor_set_uint8(v_reuseFailAlloc_3198_, sizeof(void*)*16, v_symbolicChar_3182_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_){
_start:
{
lean_object* v___x_3224_; 
v___x_3224_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_);
if (lean_ptr_tag(v___x_3224_) == 0)
{
lean_object* v_a_3225_; lean_object* v___x_3227_; uint8_t v_isShared_3228_; uint8_t v_isSharedCheck_3300_; 
v_a_3225_ = lean_ctor_get(v___x_3224_, 0);
v_isSharedCheck_3300_ = !lean_is_exclusive(v___x_3224_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3227_ = v___x_3224_;
v_isShared_3228_ = v_isSharedCheck_3300_;
goto v_resetjp_3226_;
}
else
{
lean_inc(v_a_3225_);
lean_dec(v___x_3224_);
v___x_3227_ = lean_box(0);
v_isShared_3228_ = v_isSharedCheck_3300_;
goto v_resetjp_3226_;
}
v_resetjp_3226_:
{
lean_object* v_intCastFn_x3f_3229_; 
v_intCastFn_x3f_3229_ = lean_ctor_get(v_a_3225_, 11);
if (lean_obj_tag(v_intCastFn_x3f_3229_) == 1)
{
lean_object* v_val_3230_; lean_object* v___x_3232_; 
lean_inc_ref(v_intCastFn_x3f_3229_);
lean_dec(v_a_3225_);
v_val_3230_ = lean_ctor_get(v_intCastFn_x3f_3229_, 0);
lean_inc(v_val_3230_);
lean_dec_ref_known(v_intCastFn_x3f_3229_, 1);
if (v_isShared_3228_ == 0)
{
lean_ctor_set(v___x_3227_, 0, v_val_3230_);
v___x_3232_ = v___x_3227_;
goto v_reusejp_3231_;
}
else
{
lean_object* v_reuseFailAlloc_3233_; 
v_reuseFailAlloc_3233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3233_, 0, v_val_3230_);
v___x_3232_ = v_reuseFailAlloc_3233_;
goto v_reusejp_3231_;
}
v_reusejp_3231_:
{
return v___x_3232_;
}
}
else
{
lean_object* v_type_3234_; lean_object* v_u_3235_; lean_object* v_ringInst_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v_inst_x27_3241_; lean_object* v_inst_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; lean_object* v___y_3250_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v_instType_3278_; lean_object* v___x_3279_; 
lean_del_object(v___x_3227_);
v_type_3234_ = lean_ctor_get(v_a_3225_, 1);
lean_inc_ref_n(v_type_3234_, 3);
v_u_3235_ = lean_ctor_get(v_a_3225_, 2);
lean_inc(v_u_3235_);
v_ringInst_3236_ = lean_ctor_get(v_a_3225_, 3);
lean_inc_ref(v_ringInst_3236_);
lean_dec(v_a_3225_);
v___x_3237_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0));
v___x_3238_ = lean_box(0);
v___x_3239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3239_, 0, v_u_3235_);
lean_ctor_set(v___x_3239_, 1, v___x_3238_);
lean_inc_ref_n(v___x_3239_, 2);
v___x_3240_ = l_Lean_mkConst(v___x_3237_, v___x_3239_);
v_inst_x27_3241_ = l_Lean_mkAppB(v___x_3240_, v_type_3234_, v_ringInst_3236_);
v___x_3276_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1));
v___x_3277_ = l_Lean_mkConst(v___x_3276_, v___x_3239_);
v_instType_3278_ = l_Lean_Expr_app___override(v___x_3277_, v_type_3234_);
v___x_3279_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3278_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_);
if (lean_ptr_tag(v___x_3279_) == 0)
{
lean_object* v_a_3280_; 
v_a_3280_ = lean_ctor_get(v___x_3279_, 0);
lean_inc(v_a_3280_);
lean_dec_ref_known(v___x_3279_, 1);
if (!lean_is_scalar(v_a_3280_))
{
lean_object* v_val_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; 
v_val_3281_ = lean_ctor_get(v_a_3280_, 0);
lean_inc_n(v_val_3281_, 2);
lean_dec_ref_known(v_a_3280_, 1);
v___x_3282_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3));
v___x_3283_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3282_, v_val_3281_, v_inst_x27_3241_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_);
if (lean_ptr_tag(v___x_3283_) == 0)
{
lean_dec_ref_known(v___x_3283_, 1);
v_inst_3243_ = v_val_3281_;
v___y_3244_ = v___y_3212_;
v___y_3245_ = v___y_3217_;
v___y_3246_ = v___y_3218_;
v___y_3247_ = v___y_3219_;
v___y_3248_ = v___y_3220_;
v___y_3249_ = v___y_3221_;
v___y_3250_ = v___y_3222_;
goto v___jp_3242_;
}
else
{
lean_object* v_a_3284_; lean_object* v___x_3286_; uint8_t v_isShared_3287_; uint8_t v_isSharedCheck_3291_; 
lean_dec(v_val_3281_);
lean_dec_ref_known(v___x_3239_, 2);
lean_dec_ref(v_type_3234_);
v_a_3284_ = lean_ctor_get(v___x_3283_, 0);
v_isSharedCheck_3291_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_3286_ = v___x_3283_;
v_isShared_3287_ = v_isSharedCheck_3291_;
goto v_resetjp_3285_;
}
else
{
lean_inc(v_a_3284_);
lean_dec(v___x_3283_);
v___x_3286_ = lean_box(0);
v_isShared_3287_ = v_isSharedCheck_3291_;
goto v_resetjp_3285_;
}
v_resetjp_3285_:
{
lean_object* v___x_3289_; 
if (v_isShared_3287_ == 0)
{
v___x_3289_ = v___x_3286_;
goto v_reusejp_3288_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v_a_3284_);
v___x_3289_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3288_;
}
v_reusejp_3288_:
{
return v___x_3289_;
}
}
}
}
else
{
v_inst_3243_ = v_inst_x27_3241_;
v___y_3244_ = v___y_3212_;
v___y_3245_ = v___y_3217_;
v___y_3246_ = v___y_3218_;
v___y_3247_ = v___y_3219_;
v___y_3248_ = v___y_3220_;
v___y_3249_ = v___y_3221_;
v___y_3250_ = v___y_3222_;
goto v___jp_3242_;
}
}
else
{
lean_object* v_a_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3299_; 
lean_dec_ref(v_inst_x27_3241_);
lean_dec_ref_known(v___x_3239_, 2);
lean_dec_ref(v_type_3234_);
v_a_3292_ = lean_ctor_get(v___x_3279_, 0);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3279_);
if (v_isSharedCheck_3299_ == 0)
{
v___x_3294_ = v___x_3279_;
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_a_3292_);
lean_dec(v___x_3279_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___x_3297_; 
if (v_isShared_3295_ == 0)
{
v___x_3297_ = v___x_3294_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_a_3292_);
v___x_3297_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3296_;
}
v_reusejp_3296_:
{
return v___x_3297_;
}
}
}
v___jp_3242_:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v___x_3251_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3252_ = l_Lean_mkConst(v___x_3251_, v___x_3239_);
v___x_3253_ = l_Lean_mkAppB(v___x_3252_, v_type_3234_, v_inst_3243_);
v___x_3254_ = l_Lean_Meta_Sym_canon(v___x_3253_, v___y_3245_, v___y_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_);
if (lean_ptr_tag(v___x_3254_) == 0)
{
lean_object* v_a_3255_; lean_object* v___x_3256_; 
v_a_3255_ = lean_ctor_get(v___x_3254_, 0);
lean_inc(v_a_3255_);
lean_dec_ref_known(v___x_3254_, 1);
v___x_3256_ = l_Lean_Meta_Sym_shareCommon(v_a_3255_, v___y_3245_, v___y_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_);
if (lean_ptr_tag(v___x_3256_) == 0)
{
lean_object* v_a_3257_; lean_object* v___f_3258_; lean_object* v___x_3259_; 
v_a_3257_ = lean_ctor_get(v___x_3256_, 0);
lean_inc_n(v_a_3257_, 2);
lean_dec_ref_known(v___x_3256_, 1);
v___f_3258_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0), 2, 1);
lean_closure_set(v___f_3258_, 0, v_a_3257_);
v___x_3259_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(v___f_3258_, v___y_3244_, v___y_3246_);
if (lean_ptr_tag(v___x_3259_) == 0)
{
lean_object* v___x_3261_; uint8_t v_isShared_3262_; uint8_t v_isSharedCheck_3266_; 
v_isSharedCheck_3266_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3266_ == 0)
{
lean_object* v_unused_3267_; 
v_unused_3267_ = lean_ctor_get(v___x_3259_, 0);
lean_dec(v_unused_3267_);
v___x_3261_ = v___x_3259_;
v_isShared_3262_ = v_isSharedCheck_3266_;
goto v_resetjp_3260_;
}
else
{
lean_dec(v___x_3259_);
v___x_3261_ = lean_box(0);
v_isShared_3262_ = v_isSharedCheck_3266_;
goto v_resetjp_3260_;
}
v_resetjp_3260_:
{
lean_object* v___x_3264_; 
if (v_isShared_3262_ == 0)
{
lean_ctor_set(v___x_3261_, 0, v_a_3257_);
v___x_3264_ = v___x_3261_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_a_3257_);
v___x_3264_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
return v___x_3264_;
}
}
}
else
{
lean_object* v_a_3268_; lean_object* v___x_3270_; uint8_t v_isShared_3271_; uint8_t v_isSharedCheck_3275_; 
lean_dec(v_a_3257_);
v_a_3268_ = lean_ctor_get(v___x_3259_, 0);
v_isSharedCheck_3275_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3275_ == 0)
{
v___x_3270_ = v___x_3259_;
v_isShared_3271_ = v_isSharedCheck_3275_;
goto v_resetjp_3269_;
}
else
{
lean_inc(v_a_3268_);
lean_dec(v___x_3259_);
v___x_3270_ = lean_box(0);
v_isShared_3271_ = v_isSharedCheck_3275_;
goto v_resetjp_3269_;
}
v_resetjp_3269_:
{
lean_object* v___x_3273_; 
if (v_isShared_3271_ == 0)
{
v___x_3273_ = v___x_3270_;
goto v_reusejp_3272_;
}
else
{
lean_object* v_reuseFailAlloc_3274_; 
v_reuseFailAlloc_3274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3274_, 0, v_a_3268_);
v___x_3273_ = v_reuseFailAlloc_3274_;
goto v_reusejp_3272_;
}
v_reusejp_3272_:
{
return v___x_3273_;
}
}
}
}
else
{
return v___x_3256_;
}
}
else
{
return v___x_3254_;
}
}
}
}
}
else
{
lean_object* v_a_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3308_; 
v_a_3301_ = lean_ctor_get(v___x_3224_, 0);
v_isSharedCheck_3308_ = !lean_is_exclusive(v___x_3224_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3303_ = v___x_3224_;
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_a_3301_);
lean_dec(v___x_3224_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3306_; 
if (v_isShared_3304_ == 0)
{
v___x_3306_ = v___x_3303_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v_a_3301_);
v___x_3306_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
return v___x_3306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___boxed(lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
lean_object* v_res_3321_; 
v_res_3321_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3309_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec(v___y_3317_);
lean_dec_ref(v___y_3316_);
lean_dec(v___y_3315_);
lean_dec_ref(v___y_3314_);
lean_dec(v___y_3313_);
lean_dec_ref(v___y_3312_);
lean_dec(v___y_3311_);
lean_dec(v___y_3310_);
lean_dec(v___y_3309_);
return v_res_3321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0(lean_object* v_a_3322_, lean_object* v_s_3323_){
_start:
{
lean_object* v_id_3324_; lean_object* v_type_3325_; lean_object* v_u_3326_; lean_object* v_ringInst_3327_; lean_object* v_semiringInst_3328_; lean_object* v_charInst_x3f_3329_; uint8_t v_symbolicChar_3330_; lean_object* v_addFn_x3f_3331_; lean_object* v_mulFn_x3f_3332_; lean_object* v_subFn_x3f_3333_; lean_object* v_negFn_x3f_3334_; lean_object* v_powFn_x3f_3335_; lean_object* v_intCastFn_x3f_3336_; lean_object* v_natSMulFn_x3f_3337_; lean_object* v_intSMulFn_x3f_3338_; lean_object* v_one_x3f_3339_; lean_object* v___x_3341_; uint8_t v_isShared_3342_; uint8_t v_isSharedCheck_3347_; 
v_id_3324_ = lean_ctor_get(v_s_3323_, 0);
v_type_3325_ = lean_ctor_get(v_s_3323_, 1);
v_u_3326_ = lean_ctor_get(v_s_3323_, 2);
v_ringInst_3327_ = lean_ctor_get(v_s_3323_, 3);
v_semiringInst_3328_ = lean_ctor_get(v_s_3323_, 4);
v_charInst_x3f_3329_ = lean_ctor_get(v_s_3323_, 5);
v_symbolicChar_3330_ = lean_ctor_get_uint8(v_s_3323_, sizeof(void*)*16);
v_addFn_x3f_3331_ = lean_ctor_get(v_s_3323_, 6);
v_mulFn_x3f_3332_ = lean_ctor_get(v_s_3323_, 7);
v_subFn_x3f_3333_ = lean_ctor_get(v_s_3323_, 8);
v_negFn_x3f_3334_ = lean_ctor_get(v_s_3323_, 9);
v_powFn_x3f_3335_ = lean_ctor_get(v_s_3323_, 10);
v_intCastFn_x3f_3336_ = lean_ctor_get(v_s_3323_, 11);
v_natSMulFn_x3f_3337_ = lean_ctor_get(v_s_3323_, 13);
v_intSMulFn_x3f_3338_ = lean_ctor_get(v_s_3323_, 14);
v_one_x3f_3339_ = lean_ctor_get(v_s_3323_, 15);
v_isSharedCheck_3347_ = !lean_is_exclusive(v_s_3323_);
if (v_isSharedCheck_3347_ == 0)
{
lean_object* v_unused_3348_; 
v_unused_3348_ = lean_ctor_get(v_s_3323_, 12);
lean_dec(v_unused_3348_);
v___x_3341_ = v_s_3323_;
v_isShared_3342_ = v_isSharedCheck_3347_;
goto v_resetjp_3340_;
}
else
{
lean_inc(v_one_x3f_3339_);
lean_inc(v_intSMulFn_x3f_3338_);
lean_inc(v_natSMulFn_x3f_3337_);
lean_inc(v_intCastFn_x3f_3336_);
lean_inc(v_powFn_x3f_3335_);
lean_inc(v_negFn_x3f_3334_);
lean_inc(v_subFn_x3f_3333_);
lean_inc(v_mulFn_x3f_3332_);
lean_inc(v_addFn_x3f_3331_);
lean_inc(v_charInst_x3f_3329_);
lean_inc(v_semiringInst_3328_);
lean_inc(v_ringInst_3327_);
lean_inc(v_u_3326_);
lean_inc(v_type_3325_);
lean_inc(v_id_3324_);
lean_dec(v_s_3323_);
v___x_3341_ = lean_box(0);
v_isShared_3342_ = v_isSharedCheck_3347_;
goto v_resetjp_3340_;
}
v_resetjp_3340_:
{
lean_object* v___x_3343_; lean_object* v___x_3345_; 
v___x_3343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3343_, 0, v_a_3322_);
if (v_isShared_3342_ == 0)
{
lean_ctor_set(v___x_3341_, 12, v___x_3343_);
v___x_3345_ = v___x_3341_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3346_; 
v_reuseFailAlloc_3346_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3346_, 0, v_id_3324_);
lean_ctor_set(v_reuseFailAlloc_3346_, 1, v_type_3325_);
lean_ctor_set(v_reuseFailAlloc_3346_, 2, v_u_3326_);
lean_ctor_set(v_reuseFailAlloc_3346_, 3, v_ringInst_3327_);
lean_ctor_set(v_reuseFailAlloc_3346_, 4, v_semiringInst_3328_);
lean_ctor_set(v_reuseFailAlloc_3346_, 5, v_charInst_x3f_3329_);
lean_ctor_set(v_reuseFailAlloc_3346_, 6, v_addFn_x3f_3331_);
lean_ctor_set(v_reuseFailAlloc_3346_, 7, v_mulFn_x3f_3332_);
lean_ctor_set(v_reuseFailAlloc_3346_, 8, v_subFn_x3f_3333_);
lean_ctor_set(v_reuseFailAlloc_3346_, 9, v_negFn_x3f_3334_);
lean_ctor_set(v_reuseFailAlloc_3346_, 10, v_powFn_x3f_3335_);
lean_ctor_set(v_reuseFailAlloc_3346_, 11, v_intCastFn_x3f_3336_);
lean_ctor_set(v_reuseFailAlloc_3346_, 12, v___x_3343_);
lean_ctor_set(v_reuseFailAlloc_3346_, 13, v_natSMulFn_x3f_3337_);
lean_ctor_set(v_reuseFailAlloc_3346_, 14, v_intSMulFn_x3f_3338_);
lean_ctor_set(v_reuseFailAlloc_3346_, 15, v_one_x3f_3339_);
lean_ctor_set_uint8(v_reuseFailAlloc_3346_, sizeof(void*)*16, v_symbolicChar_3330_);
v___x_3345_ = v_reuseFailAlloc_3346_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
return v___x_3345_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(lean_object* v_u_3356_, lean_object* v_type_3357_, lean_object* v_semiringInst_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_){
_start:
{
lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v_inst_x27_3370_; lean_object* v_inst_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v___y_3375_; lean_object* v___y_3376_; lean_object* v___y_3377_; lean_object* v___y_3378_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v_instType_3387_; lean_object* v___x_3388_; 
v___x_3366_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0));
v___x_3367_ = lean_box(0);
v___x_3368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3368_, 0, v_u_3356_);
lean_ctor_set(v___x_3368_, 1, v___x_3367_);
lean_inc_ref_n(v___x_3368_, 2);
v___x_3369_ = l_Lean_mkConst(v___x_3366_, v___x_3368_);
lean_inc_ref_n(v_type_3357_, 2);
v_inst_x27_3370_ = l_Lean_mkAppB(v___x_3369_, v_type_3357_, v_semiringInst_3358_);
v___x_3385_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1));
v___x_3386_ = l_Lean_mkConst(v___x_3385_, v___x_3368_);
v_instType_3387_ = l_Lean_Expr_app___override(v___x_3386_, v_type_3357_);
v___x_3388_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3387_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
if (lean_ptr_tag(v___x_3388_) == 0)
{
lean_object* v_a_3389_; 
v_a_3389_ = lean_ctor_get(v___x_3388_, 0);
lean_inc(v_a_3389_);
lean_dec_ref_known(v___x_3388_, 1);
if (!lean_is_scalar(v_a_3389_))
{
lean_object* v_val_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; 
v_val_3390_ = lean_ctor_get(v_a_3389_, 0);
lean_inc_n(v_val_3390_, 2);
lean_dec_ref_known(v_a_3389_, 1);
v___x_3391_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3392_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3391_, v_val_3390_, v_inst_x27_3370_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
if (lean_ptr_tag(v___x_3392_) == 0)
{
lean_dec_ref_known(v___x_3392_, 1);
v_inst_3372_ = v_val_3390_;
v___y_3373_ = v___y_3359_;
v___y_3374_ = v___y_3360_;
v___y_3375_ = v___y_3361_;
v___y_3376_ = v___y_3362_;
v___y_3377_ = v___y_3363_;
v___y_3378_ = v___y_3364_;
goto v___jp_3371_;
}
else
{
lean_object* v_a_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3400_; 
lean_dec(v_val_3390_);
lean_dec_ref_known(v___x_3368_, 2);
lean_dec_ref(v_type_3357_);
v_a_3393_ = lean_ctor_get(v___x_3392_, 0);
v_isSharedCheck_3400_ = !lean_is_exclusive(v___x_3392_);
if (v_isSharedCheck_3400_ == 0)
{
v___x_3395_ = v___x_3392_;
v_isShared_3396_ = v_isSharedCheck_3400_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_a_3393_);
lean_dec(v___x_3392_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3400_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v___x_3398_; 
if (v_isShared_3396_ == 0)
{
v___x_3398_ = v___x_3395_;
goto v_reusejp_3397_;
}
else
{
lean_object* v_reuseFailAlloc_3399_; 
v_reuseFailAlloc_3399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3399_, 0, v_a_3393_);
v___x_3398_ = v_reuseFailAlloc_3399_;
goto v_reusejp_3397_;
}
v_reusejp_3397_:
{
return v___x_3398_;
}
}
}
}
else
{
v_inst_3372_ = v_inst_x27_3370_;
v___y_3373_ = v___y_3359_;
v___y_3374_ = v___y_3360_;
v___y_3375_ = v___y_3361_;
v___y_3376_ = v___y_3362_;
v___y_3377_ = v___y_3363_;
v___y_3378_ = v___y_3364_;
goto v___jp_3371_;
}
}
else
{
lean_object* v_a_3401_; lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3408_; 
lean_dec_ref(v_inst_x27_3370_);
lean_dec_ref_known(v___x_3368_, 2);
lean_dec_ref(v_type_3357_);
v_a_3401_ = lean_ctor_get(v___x_3388_, 0);
v_isSharedCheck_3408_ = !lean_is_exclusive(v___x_3388_);
if (v_isSharedCheck_3408_ == 0)
{
v___x_3403_ = v___x_3388_;
v_isShared_3404_ = v_isSharedCheck_3408_;
goto v_resetjp_3402_;
}
else
{
lean_inc(v_a_3401_);
lean_dec(v___x_3388_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3408_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
lean_object* v___x_3406_; 
if (v_isShared_3404_ == 0)
{
v___x_3406_ = v___x_3403_;
goto v_reusejp_3405_;
}
else
{
lean_object* v_reuseFailAlloc_3407_; 
v_reuseFailAlloc_3407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3407_, 0, v_a_3401_);
v___x_3406_ = v_reuseFailAlloc_3407_;
goto v_reusejp_3405_;
}
v_reusejp_3405_:
{
return v___x_3406_;
}
}
}
v___jp_3371_:
{
lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
v___x_3379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3380_ = l_Lean_mkConst(v___x_3379_, v___x_3368_);
v___x_3381_ = l_Lean_mkAppB(v___x_3380_, v_type_3357_, v_inst_3372_);
v___x_3382_ = l_Lean_Meta_Sym_canon(v___x_3381_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_);
if (lean_ptr_tag(v___x_3382_) == 0)
{
lean_object* v_a_3383_; lean_object* v___x_3384_; 
v_a_3383_ = lean_ctor_get(v___x_3382_, 0);
lean_inc(v_a_3383_);
lean_dec_ref_known(v___x_3382_, 1);
v___x_3384_ = l_Lean_Meta_Sym_shareCommon(v_a_3383_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_);
return v___x_3384_;
}
else
{
return v___x_3382_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___boxed(lean_object* v_u_3409_, lean_object* v_type_3410_, lean_object* v_semiringInst_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
lean_object* v_res_3419_; 
v_res_3419_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_3409_, v_type_3410_, v_semiringInst_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_);
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
return v_res_3419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
lean_object* v___x_3432_; 
v___x_3432_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_);
if (lean_ptr_tag(v___x_3432_) == 0)
{
lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3465_; 
v_a_3433_ = lean_ctor_get(v___x_3432_, 0);
v_isSharedCheck_3465_ = !lean_is_exclusive(v___x_3432_);
if (v_isSharedCheck_3465_ == 0)
{
v___x_3435_ = v___x_3432_;
v_isShared_3436_ = v_isSharedCheck_3465_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_dec(v___x_3432_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3465_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v_natCastFn_x3f_3437_; 
v_natCastFn_x3f_3437_ = lean_ctor_get(v_a_3433_, 12);
if (lean_obj_tag(v_natCastFn_x3f_3437_) == 1)
{
lean_object* v_val_3438_; lean_object* v___x_3440_; 
lean_inc_ref(v_natCastFn_x3f_3437_);
lean_dec(v_a_3433_);
v_val_3438_ = lean_ctor_get(v_natCastFn_x3f_3437_, 0);
lean_inc(v_val_3438_);
lean_dec_ref_known(v_natCastFn_x3f_3437_, 1);
if (v_isShared_3436_ == 0)
{
lean_ctor_set(v___x_3435_, 0, v_val_3438_);
v___x_3440_ = v___x_3435_;
goto v_reusejp_3439_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v_val_3438_);
v___x_3440_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3439_;
}
v_reusejp_3439_:
{
return v___x_3440_;
}
}
else
{
lean_object* v_type_3442_; lean_object* v_u_3443_; lean_object* v_semiringInst_3444_; lean_object* v___x_3445_; 
lean_del_object(v___x_3435_);
v_type_3442_ = lean_ctor_get(v_a_3433_, 1);
lean_inc_ref(v_type_3442_);
v_u_3443_ = lean_ctor_get(v_a_3433_, 2);
lean_inc(v_u_3443_);
v_semiringInst_3444_ = lean_ctor_get(v_a_3433_, 4);
lean_inc_ref(v_semiringInst_3444_);
lean_dec(v_a_3433_);
v___x_3445_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_3443_, v_type_3442_, v_semiringInst_3444_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_);
if (lean_ptr_tag(v___x_3445_) == 0)
{
lean_object* v_a_3446_; lean_object* v___f_3447_; lean_object* v___x_3448_; 
v_a_3446_ = lean_ctor_get(v___x_3445_, 0);
lean_inc_n(v_a_3446_, 2);
lean_dec_ref_known(v___x_3445_, 1);
v___f_3447_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0), 2, 1);
lean_closure_set(v___f_3447_, 0, v_a_3446_);
v___x_3448_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(v___f_3447_, v___y_3420_, v___y_3426_);
if (lean_ptr_tag(v___x_3448_) == 0)
{
lean_object* v___x_3450_; uint8_t v_isShared_3451_; uint8_t v_isSharedCheck_3455_; 
v_isSharedCheck_3455_ = !lean_is_exclusive(v___x_3448_);
if (v_isSharedCheck_3455_ == 0)
{
lean_object* v_unused_3456_; 
v_unused_3456_ = lean_ctor_get(v___x_3448_, 0);
lean_dec(v_unused_3456_);
v___x_3450_ = v___x_3448_;
v_isShared_3451_ = v_isSharedCheck_3455_;
goto v_resetjp_3449_;
}
else
{
lean_dec(v___x_3448_);
v___x_3450_ = lean_box(0);
v_isShared_3451_ = v_isSharedCheck_3455_;
goto v_resetjp_3449_;
}
v_resetjp_3449_:
{
lean_object* v___x_3453_; 
if (v_isShared_3451_ == 0)
{
lean_ctor_set(v___x_3450_, 0, v_a_3446_);
v___x_3453_ = v___x_3450_;
goto v_reusejp_3452_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v_a_3446_);
v___x_3453_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3452_;
}
v_reusejp_3452_:
{
return v___x_3453_;
}
}
}
else
{
lean_object* v_a_3457_; lean_object* v___x_3459_; uint8_t v_isShared_3460_; uint8_t v_isSharedCheck_3464_; 
lean_dec(v_a_3446_);
v_a_3457_ = lean_ctor_get(v___x_3448_, 0);
v_isSharedCheck_3464_ = !lean_is_exclusive(v___x_3448_);
if (v_isSharedCheck_3464_ == 0)
{
v___x_3459_ = v___x_3448_;
v_isShared_3460_ = v_isSharedCheck_3464_;
goto v_resetjp_3458_;
}
else
{
lean_inc(v_a_3457_);
lean_dec(v___x_3448_);
v___x_3459_ = lean_box(0);
v_isShared_3460_ = v_isSharedCheck_3464_;
goto v_resetjp_3458_;
}
v_resetjp_3458_:
{
lean_object* v___x_3462_; 
if (v_isShared_3460_ == 0)
{
v___x_3462_ = v___x_3459_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3463_; 
v_reuseFailAlloc_3463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3463_, 0, v_a_3457_);
v___x_3462_ = v_reuseFailAlloc_3463_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
return v___x_3462_;
}
}
}
}
else
{
return v___x_3445_;
}
}
}
}
else
{
lean_object* v_a_3466_; lean_object* v___x_3468_; uint8_t v_isShared_3469_; uint8_t v_isSharedCheck_3473_; 
v_a_3466_ = lean_ctor_get(v___x_3432_, 0);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3432_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3468_ = v___x_3432_;
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
else
{
lean_inc(v_a_3466_);
lean_dec(v___x_3432_);
v___x_3468_ = lean_box(0);
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
v_resetjp_3467_:
{
lean_object* v___x_3471_; 
if (v_isShared_3469_ == 0)
{
v___x_3471_ = v___x_3468_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_a_3466_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___boxed(lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
lean_object* v_res_3486_; 
v_res_3486_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_);
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
lean_dec(v___y_3476_);
lean_dec(v___y_3475_);
lean_dec(v___y_3474_);
return v_res_3486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(lean_object* v_x_3487_, lean_object* v_x_3488_, lean_object* v_x_3489_, lean_object* v_x_3490_){
_start:
{
lean_object* v_ks_3491_; lean_object* v_vs_3492_; lean_object* v___x_3494_; uint8_t v_isShared_3495_; uint8_t v_isSharedCheck_3518_; 
v_ks_3491_ = lean_ctor_get(v_x_3487_, 0);
v_vs_3492_ = lean_ctor_get(v_x_3487_, 1);
v_isSharedCheck_3518_ = !lean_is_exclusive(v_x_3487_);
if (v_isSharedCheck_3518_ == 0)
{
v___x_3494_ = v_x_3487_;
v_isShared_3495_ = v_isSharedCheck_3518_;
goto v_resetjp_3493_;
}
else
{
lean_inc(v_vs_3492_);
lean_inc(v_ks_3491_);
lean_dec(v_x_3487_);
v___x_3494_ = lean_box(0);
v_isShared_3495_ = v_isSharedCheck_3518_;
goto v_resetjp_3493_;
}
v_resetjp_3493_:
{
lean_object* v___x_3496_; uint8_t v___x_3497_; 
v___x_3496_ = lean_array_get_size(v_ks_3491_);
v___x_3497_ = lean_nat_dec_lt(v_x_3488_, v___x_3496_);
if (v___x_3497_ == 0)
{
lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3501_; 
lean_dec(v_x_3488_);
v___x_3498_ = lean_array_push(v_ks_3491_, v_x_3489_);
v___x_3499_ = lean_array_push(v_vs_3492_, v_x_3490_);
if (v_isShared_3495_ == 0)
{
lean_ctor_set(v___x_3494_, 1, v___x_3499_);
lean_ctor_set(v___x_3494_, 0, v___x_3498_);
v___x_3501_ = v___x_3494_;
goto v_reusejp_3500_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v___x_3498_);
lean_ctor_set(v_reuseFailAlloc_3502_, 1, v___x_3499_);
v___x_3501_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3500_;
}
v_reusejp_3500_:
{
return v___x_3501_;
}
}
else
{
lean_object* v_k_x27_3503_; size_t v___x_3504_; size_t v___x_3505_; uint8_t v___x_3506_; 
v_k_x27_3503_ = lean_array_fget_borrowed(v_ks_3491_, v_x_3488_);
v___x_3504_ = lean_ptr_addr(v_x_3489_);
v___x_3505_ = lean_ptr_addr(v_k_x27_3503_);
v___x_3506_ = lean_usize_dec_eq(v___x_3504_, v___x_3505_);
if (v___x_3506_ == 0)
{
lean_object* v___x_3508_; 
if (v_isShared_3495_ == 0)
{
v___x_3508_ = v___x_3494_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_ks_3491_);
lean_ctor_set(v_reuseFailAlloc_3512_, 1, v_vs_3492_);
v___x_3508_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v___x_3509_; lean_object* v___x_3510_; 
v___x_3509_ = lean_unsigned_to_nat(1u);
v___x_3510_ = lean_nat_add(v_x_3488_, v___x_3509_);
lean_dec(v_x_3488_);
v_x_3487_ = v___x_3508_;
v_x_3488_ = v___x_3510_;
goto _start;
}
}
else
{
lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3516_; 
v___x_3513_ = lean_array_fset(v_ks_3491_, v_x_3488_, v_x_3489_);
v___x_3514_ = lean_array_fset(v_vs_3492_, v_x_3488_, v_x_3490_);
lean_dec(v_x_3488_);
if (v_isShared_3495_ == 0)
{
lean_ctor_set(v___x_3494_, 1, v___x_3514_);
lean_ctor_set(v___x_3494_, 0, v___x_3513_);
v___x_3516_ = v___x_3494_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3517_; 
v_reuseFailAlloc_3517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3517_, 0, v___x_3513_);
lean_ctor_set(v_reuseFailAlloc_3517_, 1, v___x_3514_);
v___x_3516_ = v_reuseFailAlloc_3517_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
return v___x_3516_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(lean_object* v_n_3519_, lean_object* v_k_3520_, lean_object* v_v_3521_){
_start:
{
lean_object* v___x_3522_; lean_object* v___x_3523_; 
v___x_3522_ = lean_unsigned_to_nat(0u);
v___x_3523_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(v_n_3519_, v___x_3522_, v_k_3520_, v_v_3521_);
return v___x_3523_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(lean_object* v_x_3524_, size_t v_x_3525_, size_t v_x_3526_, lean_object* v_x_3527_, lean_object* v_x_3528_){
_start:
{
if (lean_ptr_tag(v_x_3524_) == 0)
{
lean_object* v_es_3529_; size_t v___x_3530_; size_t v___x_3531_; lean_object* v_j_3532_; lean_object* v___x_3533_; uint8_t v___x_3534_; 
v_es_3529_ = lean_ctor_get(v_x_3524_, 0);
v___x_3530_ = ((size_t)31ULL);
v___x_3531_ = lean_usize_land(v_x_3525_, v___x_3530_);
v_j_3532_ = lean_usize_to_nat(v___x_3531_);
v___x_3533_ = lean_array_get_size(v_es_3529_);
v___x_3534_ = lean_nat_dec_lt(v_j_3532_, v___x_3533_);
if (v___x_3534_ == 0)
{
lean_dec(v_j_3532_);
lean_dec(v_x_3528_);
lean_dec_ref(v_x_3527_);
return v_x_3524_;
}
else
{
lean_object* v___x_3536_; uint8_t v_isShared_3537_; uint8_t v_isSharedCheck_3576_; 
lean_inc_ref(v_es_3529_);
v_isSharedCheck_3576_ = !lean_is_exclusive(v_x_3524_);
if (v_isSharedCheck_3576_ == 0)
{
lean_object* v_unused_3577_; 
v_unused_3577_ = lean_ctor_get(v_x_3524_, 0);
lean_dec(v_unused_3577_);
v___x_3536_ = v_x_3524_;
v_isShared_3537_ = v_isSharedCheck_3576_;
goto v_resetjp_3535_;
}
else
{
lean_dec(v_x_3524_);
v___x_3536_ = lean_box(0);
v_isShared_3537_ = v_isSharedCheck_3576_;
goto v_resetjp_3535_;
}
v_resetjp_3535_:
{
lean_object* v_xs_3538_; lean_object* v_v_3539_; lean_object* v___x_3540_; lean_object* v_xs_x27_3541_; lean_object* v___y_3543_; 
v_xs_3538_ = lean_ensure_exclusive_array(v_es_3529_);
v_v_3539_ = lean_array_fget_borrowed(v_xs_3538_, v_j_3532_);
v___x_3540_ = lean_box(0);
v_xs_x27_3541_ = lean_array_fset_exclusive_no_dec(v_xs_3538_, v_j_3532_, v___x_3540_);
switch(lean_obj_tag(v_v_3539_))
{
case 0:
{
lean_object* v_key_3548_; lean_object* v_val_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3561_; 
v_key_3548_ = lean_ctor_get(v_v_3539_, 0);
v_val_3549_ = lean_ctor_get(v_v_3539_, 1);
v_isSharedCheck_3561_ = !lean_is_exclusive(v_v_3539_);
if (v_isSharedCheck_3561_ == 0)
{
v___x_3551_ = v_v_3539_;
v_isShared_3552_ = v_isSharedCheck_3561_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_val_3549_);
lean_inc(v_key_3548_);
lean_dec(v_v_3539_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3561_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
size_t v___x_3553_; size_t v___x_3554_; uint8_t v___x_3555_; 
v___x_3553_ = lean_ptr_addr(v_x_3527_);
v___x_3554_ = lean_ptr_addr(v_key_3548_);
v___x_3555_ = lean_usize_dec_eq(v___x_3553_, v___x_3554_);
if (v___x_3555_ == 0)
{
lean_object* v___x_3556_; lean_object* v___x_3557_; 
lean_del_object(v___x_3551_);
v___x_3556_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3548_, v_val_3549_, v_x_3527_, v_x_3528_);
v___x_3557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3557_, 0, v___x_3556_);
v___y_3543_ = v___x_3557_;
goto v___jp_3542_;
}
else
{
lean_object* v___x_3559_; 
lean_dec(v_val_3549_);
lean_dec(v_key_3548_);
if (v_isShared_3552_ == 0)
{
lean_ctor_set(v___x_3551_, 1, v_x_3528_);
lean_ctor_set(v___x_3551_, 0, v_x_3527_);
v___x_3559_ = v___x_3551_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v_x_3527_);
lean_ctor_set(v_reuseFailAlloc_3560_, 1, v_x_3528_);
v___x_3559_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
v___y_3543_ = v___x_3559_;
goto v___jp_3542_;
}
}
}
}
case 1:
{
lean_object* v_node_3562_; lean_object* v___x_3564_; uint8_t v_isShared_3565_; uint8_t v_isSharedCheck_3574_; 
v_node_3562_ = lean_ctor_get(v_v_3539_, 0);
v_isSharedCheck_3574_ = !lean_is_exclusive(v_v_3539_);
if (v_isSharedCheck_3574_ == 0)
{
v___x_3564_ = v_v_3539_;
v_isShared_3565_ = v_isSharedCheck_3574_;
goto v_resetjp_3563_;
}
else
{
lean_inc(v_node_3562_);
lean_dec(v_v_3539_);
v___x_3564_ = lean_box(0);
v_isShared_3565_ = v_isSharedCheck_3574_;
goto v_resetjp_3563_;
}
v_resetjp_3563_:
{
size_t v___x_3566_; size_t v___x_3567_; size_t v___x_3568_; size_t v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3572_; 
v___x_3566_ = ((size_t)5ULL);
v___x_3567_ = lean_usize_shift_right(v_x_3525_, v___x_3566_);
v___x_3568_ = ((size_t)1ULL);
v___x_3569_ = lean_usize_add(v_x_3526_, v___x_3568_);
v___x_3570_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_node_3562_, v___x_3567_, v___x_3569_, v_x_3527_, v_x_3528_);
if (v_isShared_3565_ == 0)
{
lean_ctor_set(v___x_3564_, 0, v___x_3570_);
v___x_3572_ = v___x_3564_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v___x_3570_);
v___x_3572_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
v___y_3543_ = v___x_3572_;
goto v___jp_3542_;
}
}
}
case 2:
{
lean_object* v___x_3575_; 
v___x_3575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3575_, 0, v_x_3527_);
lean_ctor_set(v___x_3575_, 1, v_x_3528_);
v___y_3543_ = v___x_3575_;
goto v___jp_3542_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3542_:
{
lean_object* v___x_3544_; lean_object* v___x_3546_; 
v___x_3544_ = lean_array_fset(v_xs_x27_3541_, v_j_3532_, v___y_3543_);
lean_dec(v_j_3532_);
if (v_isShared_3537_ == 0)
{
lean_ctor_set(v___x_3536_, 0, v___x_3544_);
v___x_3546_ = v___x_3536_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v___x_3544_);
v___x_3546_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
return v___x_3546_;
}
}
}
}
}
else
{
lean_object* v_ks_3578_; lean_object* v_vs_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3597_; 
v_ks_3578_ = lean_ctor_get(v_x_3524_, 0);
v_vs_3579_ = lean_ctor_get(v_x_3524_, 1);
v_isSharedCheck_3597_ = !lean_is_exclusive(v_x_3524_);
if (v_isSharedCheck_3597_ == 0)
{
v___x_3581_ = v_x_3524_;
v_isShared_3582_ = v_isSharedCheck_3597_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_vs_3579_);
lean_inc(v_ks_3578_);
lean_dec(v_x_3524_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3597_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
lean_object* v___x_3584_; 
if (v_isShared_3582_ == 0)
{
v___x_3584_ = v___x_3581_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3596_; 
v_reuseFailAlloc_3596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3596_, 0, v_ks_3578_);
lean_ctor_set(v_reuseFailAlloc_3596_, 1, v_vs_3579_);
v___x_3584_ = v_reuseFailAlloc_3596_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
lean_object* v_newNode_3585_; size_t v___x_3586_; uint8_t v___x_3587_; 
v_newNode_3585_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(v___x_3584_, v_x_3527_, v_x_3528_);
v___x_3586_ = ((size_t)7ULL);
v___x_3587_ = lean_usize_dec_le(v___x_3586_, v_x_3526_);
if (v___x_3587_ == 0)
{
lean_object* v___x_3588_; lean_object* v___x_3589_; uint8_t v___x_3590_; 
v___x_3588_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3585_);
v___x_3589_ = lean_unsigned_to_nat(4u);
v___x_3590_ = lean_nat_dec_lt(v___x_3588_, v___x_3589_);
lean_dec(v___x_3588_);
if (v___x_3590_ == 0)
{
lean_object* v_ks_3591_; lean_object* v_vs_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v_ks_3591_ = lean_ctor_get(v_newNode_3585_, 0);
lean_inc_ref(v_ks_3591_);
v_vs_3592_ = lean_ctor_get(v_newNode_3585_, 1);
lean_inc_ref(v_vs_3592_);
lean_dec_ref(v_newNode_3585_);
v___x_3593_ = lean_unsigned_to_nat(0u);
v___x_3594_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0);
v___x_3595_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_x_3526_, v_ks_3591_, v_vs_3592_, v___x_3593_, v___x_3594_);
lean_dec_ref(v_vs_3592_);
lean_dec_ref(v_ks_3591_);
return v___x_3595_;
}
else
{
return v_newNode_3585_;
}
}
else
{
return v_newNode_3585_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(size_t v_depth_3598_, lean_object* v_keys_3599_, lean_object* v_vals_3600_, lean_object* v_i_3601_, lean_object* v_entries_3602_){
_start:
{
lean_object* v___x_3603_; uint8_t v___x_3604_; 
v___x_3603_ = lean_array_get_size(v_keys_3599_);
v___x_3604_ = lean_nat_dec_lt(v_i_3601_, v___x_3603_);
if (v___x_3604_ == 0)
{
lean_dec(v_i_3601_);
return v_entries_3602_;
}
else
{
lean_object* v_k_3605_; lean_object* v_v_3606_; size_t v___x_3607_; size_t v___x_3608_; size_t v___x_3609_; uint64_t v___x_3610_; size_t v_h_3611_; size_t v___x_3612_; lean_object* v___x_3613_; size_t v___x_3614_; size_t v___x_3615_; size_t v___x_3616_; size_t v_h_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v_k_3605_ = lean_array_fget_borrowed(v_keys_3599_, v_i_3601_);
v_v_3606_ = lean_array_fget_borrowed(v_vals_3600_, v_i_3601_);
v___x_3607_ = lean_ptr_addr(v_k_3605_);
v___x_3608_ = ((size_t)3ULL);
v___x_3609_ = lean_usize_shift_right(v___x_3607_, v___x_3608_);
v___x_3610_ = lean_usize_to_uint64(v___x_3609_);
v_h_3611_ = lean_uint64_to_usize(v___x_3610_);
v___x_3612_ = ((size_t)5ULL);
v___x_3613_ = lean_unsigned_to_nat(1u);
v___x_3614_ = ((size_t)1ULL);
v___x_3615_ = lean_usize_sub(v_depth_3598_, v___x_3614_);
v___x_3616_ = lean_usize_mul(v___x_3612_, v___x_3615_);
v_h_3617_ = lean_usize_shift_right(v_h_3611_, v___x_3616_);
v___x_3618_ = lean_nat_add(v_i_3601_, v___x_3613_);
lean_dec(v_i_3601_);
lean_inc(v_v_3606_);
lean_inc(v_k_3605_);
v___x_3619_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_entries_3602_, v_h_3617_, v_depth_3598_, v_k_3605_, v_v_3606_);
v_i_3601_ = v___x_3618_;
v_entries_3602_ = v___x_3619_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg___boxed(lean_object* v_depth_3621_, lean_object* v_keys_3622_, lean_object* v_vals_3623_, lean_object* v_i_3624_, lean_object* v_entries_3625_){
_start:
{
size_t v_depth_boxed_3626_; lean_object* v_res_3627_; 
v_depth_boxed_3626_ = lean_unbox_usize(v_depth_3621_);
lean_dec(v_depth_3621_);
v_res_3627_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_depth_boxed_3626_, v_keys_3622_, v_vals_3623_, v_i_3624_, v_entries_3625_);
lean_dec_ref(v_vals_3623_);
lean_dec_ref(v_keys_3622_);
return v_res_3627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_x_3628_, lean_object* v_x_3629_, lean_object* v_x_3630_, lean_object* v_x_3631_, lean_object* v_x_3632_){
_start:
{
size_t v_x_112707__boxed_3633_; size_t v_x_112708__boxed_3634_; lean_object* v_res_3635_; 
v_x_112707__boxed_3633_ = lean_unbox_usize(v_x_3629_);
lean_dec(v_x_3629_);
v_x_112708__boxed_3634_ = lean_unbox_usize(v_x_3630_);
lean_dec(v_x_3630_);
v_res_3635_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_3628_, v_x_112707__boxed_3633_, v_x_112708__boxed_3634_, v_x_3631_, v_x_3632_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(lean_object* v_x_3636_, lean_object* v_x_3637_, lean_object* v_x_3638_){
_start:
{
size_t v___x_3639_; size_t v___x_3640_; size_t v___x_3641_; uint64_t v___x_3642_; size_t v___x_3643_; size_t v___x_3644_; lean_object* v___x_3645_; 
v___x_3639_ = lean_ptr_addr(v_x_3637_);
v___x_3640_ = ((size_t)3ULL);
v___x_3641_ = lean_usize_shift_right(v___x_3639_, v___x_3640_);
v___x_3642_ = lean_usize_to_uint64(v___x_3641_);
v___x_3643_ = lean_uint64_to_usize(v___x_3642_);
v___x_3644_ = ((size_t)1ULL);
v___x_3645_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_3636_, v___x_3643_, v___x_3644_, v_x_3637_, v_x_3638_);
return v___x_3645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1(lean_object* v_e_3646_, lean_object* v_s_3647_){
_start:
{
lean_object* v_vars_3648_; lean_object* v_varMap_3649_; lean_object* v_denote_3650_; lean_object* v_natCastSet_3651_; lean_object* v_natCasts_3652_; uint8_t v_hasIntCast_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3662_; 
v_vars_3648_ = lean_ctor_get(v_s_3647_, 0);
v_varMap_3649_ = lean_ctor_get(v_s_3647_, 1);
v_denote_3650_ = lean_ctor_get(v_s_3647_, 2);
v_natCastSet_3651_ = lean_ctor_get(v_s_3647_, 3);
v_natCasts_3652_ = lean_ctor_get(v_s_3647_, 4);
v_hasIntCast_3653_ = lean_ctor_get_uint8(v_s_3647_, sizeof(void*)*5);
v_isSharedCheck_3662_ = !lean_is_exclusive(v_s_3647_);
if (v_isSharedCheck_3662_ == 0)
{
v___x_3655_ = v_s_3647_;
v_isShared_3656_ = v_isSharedCheck_3662_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_natCasts_3652_);
lean_inc(v_natCastSet_3651_);
lean_inc(v_denote_3650_);
lean_inc(v_varMap_3649_);
lean_inc(v_vars_3648_);
lean_dec(v_s_3647_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3662_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3660_; 
v___x_3657_ = lean_box(0);
v___x_3658_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_natCastSet_3651_, v_e_3646_, v___x_3657_);
if (v_isShared_3656_ == 0)
{
lean_ctor_set(v___x_3655_, 3, v___x_3658_);
v___x_3660_ = v___x_3655_;
goto v_reusejp_3659_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v_vars_3648_);
lean_ctor_set(v_reuseFailAlloc_3661_, 1, v_varMap_3649_);
lean_ctor_set(v_reuseFailAlloc_3661_, 2, v_denote_3650_);
lean_ctor_set(v_reuseFailAlloc_3661_, 3, v___x_3658_);
lean_ctor_set(v_reuseFailAlloc_3661_, 4, v_natCasts_3652_);
lean_ctor_set_uint8(v_reuseFailAlloc_3661_, sizeof(void*)*5, v_hasIntCast_3653_);
v___x_3660_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3659_;
}
v_reusejp_3659_:
{
return v___x_3660_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(lean_object* v_e_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_){
_start:
{
lean_object* v___f_3676_; lean_object* v___f_3677_; lean_object* v___x_3678_; 
lean_inc_ref_n(v_e_3663_, 3);
v___f_3676_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3676_, 0, v_e_3663_);
v___f_3677_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1), 2, 1);
lean_closure_set(v___f_3677_, 0, v_e_3663_);
v___x_3678_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3663_, v___y_3672_);
if (lean_ptr_tag(v___x_3678_) == 0)
{
lean_object* v_a_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3862_; 
v_a_3679_ = lean_ctor_get(v___x_3678_, 0);
v_isSharedCheck_3862_ = !lean_is_exclusive(v___x_3678_);
if (v_isSharedCheck_3862_ == 0)
{
v___x_3681_ = v___x_3678_;
v_isShared_3682_ = v_isSharedCheck_3862_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_a_3679_);
lean_dec(v___x_3678_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3862_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3688_; uint8_t v___x_3689_; 
v___x_3688_ = l_Lean_Expr_cleanupAnnotations(v_a_3679_);
lean_dec(v_a_3679_);
v___x_3689_ = l_Lean_Expr_isApp(v___x_3688_);
if (v___x_3689_ == 0)
{
lean_dec_ref(v___x_3688_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
goto v___jp_3683_;
}
else
{
lean_object* v___x_3690_; uint8_t v___x_3691_; 
v___x_3690_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3688_);
v___x_3691_ = l_Lean_Expr_isApp(v___x_3690_);
if (v___x_3691_ == 0)
{
lean_dec_ref(v___x_3690_);
lean_dec_ref(v___x_3688_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
goto v___jp_3683_;
}
else
{
lean_object* v___x_3692_; uint8_t v___x_3693_; 
v___x_3692_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3690_);
v___x_3693_ = l_Lean_Expr_isApp(v___x_3692_);
if (v___x_3693_ == 0)
{
lean_dec_ref(v___x_3692_);
lean_dec_ref(v___x_3690_);
lean_dec_ref(v___x_3688_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
goto v___jp_3683_;
}
else
{
lean_object* v_arg_3694_; lean_object* v_arg_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; uint8_t v___x_3698_; 
v_arg_3694_ = lean_ctor_get(v___x_3688_, 1);
lean_inc_ref(v_arg_3694_);
lean_dec_ref(v___x_3688_);
v_arg_3695_ = lean_ctor_get(v___x_3690_, 1);
lean_inc_ref(v_arg_3695_);
lean_dec_ref(v___x_3690_);
v___x_3696_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3692_);
lean_dec_ref(v___x_3692_);
v___x_3697_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3698_ = l_Lean_Expr_isConstOf(v___x_3696_, v___x_3697_);
if (v___x_3698_ == 0)
{
lean_object* v___x_3699_; uint8_t v___x_3700_; 
v___x_3699_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3700_ = l_Lean_Expr_isConstOf(v___x_3696_, v___x_3699_);
lean_dec_ref(v___x_3696_);
if (v___x_3700_ == 0)
{
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v_arg_3694_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
goto v___jp_3683_;
}
else
{
uint8_t v___x_3701_; 
lean_del_object(v___x_3681_);
v___x_3701_ = l_Lean_Meta_Sym_isNatValue(v_arg_3694_);
lean_dec_ref(v_arg_3694_);
if (v___x_3701_ == 0)
{
lean_object* v___x_3702_; 
v___x_3702_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3664_, v___y_3665_, v___y_3673_);
if (lean_ptr_tag(v___x_3702_) == 0)
{
lean_object* v_a_3703_; lean_object* v___x_3705_; uint8_t v_isShared_3706_; uint8_t v_isSharedCheck_3769_; 
v_a_3703_ = lean_ctor_get(v___x_3702_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v___x_3702_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3705_ = v___x_3702_;
v_isShared_3706_ = v_isSharedCheck_3769_;
goto v_resetjp_3704_;
}
else
{
lean_inc(v_a_3703_);
lean_dec(v___x_3702_);
v___x_3705_ = lean_box(0);
v_isShared_3706_ = v_isSharedCheck_3769_;
goto v_resetjp_3704_;
}
v_resetjp_3704_:
{
lean_object* v_natCastSet_3707_; uint8_t v___x_3708_; 
v_natCastSet_3707_ = lean_ctor_get(v_a_3703_, 3);
lean_inc_ref(v_natCastSet_3707_);
lean_dec(v_a_3703_);
v___x_3708_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_natCastSet_3707_, v_e_3663_);
lean_dec_ref(v_natCastSet_3707_);
if (v___x_3708_ == 0)
{
lean_object* v___x_3709_; 
lean_del_object(v___x_3705_);
v___x_3709_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
if (lean_ptr_tag(v___x_3709_) == 0)
{
lean_object* v_a_3710_; lean_object* v___x_3712_; uint8_t v_isShared_3713_; uint8_t v_isSharedCheck_3756_; 
v_a_3710_ = lean_ctor_get(v___x_3709_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v___x_3709_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3712_ = v___x_3709_;
v_isShared_3713_ = v_isSharedCheck_3756_;
goto v_resetjp_3711_;
}
else
{
lean_inc(v_a_3710_);
lean_dec(v___x_3709_);
v___x_3712_ = lean_box(0);
v_isShared_3713_ = v_isSharedCheck_3756_;
goto v_resetjp_3711_;
}
v_resetjp_3711_:
{
lean_object* v___x_3714_; size_t v___x_3715_; size_t v___x_3716_; uint8_t v___x_3717_; 
v___x_3714_ = l_Lean_Expr_appArg_x21(v_a_3710_);
lean_dec(v_a_3710_);
v___x_3715_ = lean_ptr_addr(v___x_3714_);
lean_dec_ref(v___x_3714_);
v___x_3716_ = lean_ptr_addr(v_arg_3695_);
lean_dec_ref(v_arg_3695_);
v___x_3717_ = lean_usize_dec_eq(v___x_3715_, v___x_3716_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; lean_object* v___x_3720_; 
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v___x_3718_ = lean_box(0);
if (v_isShared_3713_ == 0)
{
lean_ctor_set(v___x_3712_, 0, v___x_3718_);
v___x_3720_ = v___x_3712_;
goto v_reusejp_3719_;
}
else
{
lean_object* v_reuseFailAlloc_3721_; 
v_reuseFailAlloc_3721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3721_, 0, v___x_3718_);
v___x_3720_ = v_reuseFailAlloc_3721_;
goto v_reusejp_3719_;
}
v_reusejp_3719_:
{
return v___x_3720_;
}
}
else
{
lean_object* v___x_3722_; 
lean_del_object(v___x_3712_);
v___x_3722_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3677_, v___y_3664_, v___y_3665_);
if (lean_ptr_tag(v___x_3722_) == 0)
{
lean_object* v___x_3723_; 
lean_dec_ref_known(v___x_3722_, 1);
v___x_3723_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3664_, v___y_3665_, v___y_3673_);
if (lean_ptr_tag(v___x_3723_) == 0)
{
lean_object* v_a_3724_; uint8_t v_hasIntCast_3725_; 
v_a_3724_ = lean_ctor_get(v___x_3723_, 0);
lean_inc(v_a_3724_);
lean_dec_ref_known(v___x_3723_, 1);
v_hasIntCast_3725_ = lean_ctor_get_uint8(v_a_3724_, sizeof(void*)*5);
lean_dec(v_a_3724_);
if (v_hasIntCast_3725_ == 0)
{
lean_object* v___x_3726_; 
lean_dec_ref(v_e_3663_);
v___x_3726_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3676_, v___y_3664_, v___y_3665_);
return v___x_3726_;
}
else
{
lean_object* v___x_3727_; 
lean_dec_ref(v___f_3676_);
v___x_3727_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
if (lean_ptr_tag(v___x_3727_) == 0)
{
lean_object* v_a_3728_; lean_object* v___x_3729_; 
v_a_3728_ = lean_ctor_get(v___x_3727_, 0);
lean_inc(v_a_3728_);
lean_dec_ref_known(v___x_3727_, 1);
v___x_3729_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
if (lean_ptr_tag(v___x_3729_) == 0)
{
lean_object* v_a_3730_; lean_object* v___x_3731_; 
v_a_3730_ = lean_ctor_get(v___x_3729_, 0);
lean_inc(v_a_3730_);
lean_dec_ref_known(v___x_3729_, 1);
v___x_3731_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_a_3728_, v_a_3730_, v_e_3663_, v___y_3665_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
return v___x_3731_;
}
else
{
lean_object* v_a_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3739_; 
lean_dec(v_a_3728_);
lean_dec_ref(v_e_3663_);
v_a_3732_ = lean_ctor_get(v___x_3729_, 0);
v_isSharedCheck_3739_ = !lean_is_exclusive(v___x_3729_);
if (v_isSharedCheck_3739_ == 0)
{
v___x_3734_ = v___x_3729_;
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
else
{
lean_inc(v_a_3732_);
lean_dec(v___x_3729_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v___x_3737_; 
if (v_isShared_3735_ == 0)
{
v___x_3737_ = v___x_3734_;
goto v_reusejp_3736_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v_a_3732_);
v___x_3737_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3736_;
}
v_reusejp_3736_:
{
return v___x_3737_;
}
}
}
}
else
{
lean_object* v_a_3740_; lean_object* v___x_3742_; uint8_t v_isShared_3743_; uint8_t v_isSharedCheck_3747_; 
lean_dec_ref(v_e_3663_);
v_a_3740_ = lean_ctor_get(v___x_3727_, 0);
v_isSharedCheck_3747_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3742_ = v___x_3727_;
v_isShared_3743_ = v_isSharedCheck_3747_;
goto v_resetjp_3741_;
}
else
{
lean_inc(v_a_3740_);
lean_dec(v___x_3727_);
v___x_3742_ = lean_box(0);
v_isShared_3743_ = v_isSharedCheck_3747_;
goto v_resetjp_3741_;
}
v_resetjp_3741_:
{
lean_object* v___x_3745_; 
if (v_isShared_3743_ == 0)
{
v___x_3745_ = v___x_3742_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_a_3740_);
v___x_3745_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
return v___x_3745_;
}
}
}
}
}
else
{
lean_object* v_a_3748_; lean_object* v___x_3750_; uint8_t v_isShared_3751_; uint8_t v_isSharedCheck_3755_; 
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v_a_3748_ = lean_ctor_get(v___x_3723_, 0);
v_isSharedCheck_3755_ = !lean_is_exclusive(v___x_3723_);
if (v_isSharedCheck_3755_ == 0)
{
v___x_3750_ = v___x_3723_;
v_isShared_3751_ = v_isSharedCheck_3755_;
goto v_resetjp_3749_;
}
else
{
lean_inc(v_a_3748_);
lean_dec(v___x_3723_);
v___x_3750_ = lean_box(0);
v_isShared_3751_ = v_isSharedCheck_3755_;
goto v_resetjp_3749_;
}
v_resetjp_3749_:
{
lean_object* v___x_3753_; 
if (v_isShared_3751_ == 0)
{
v___x_3753_ = v___x_3750_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v_a_3748_);
v___x_3753_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
return v___x_3753_;
}
}
}
}
else
{
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
return v___x_3722_;
}
}
}
}
else
{
lean_object* v_a_3757_; lean_object* v___x_3759_; uint8_t v_isShared_3760_; uint8_t v_isSharedCheck_3764_; 
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v_a_3757_ = lean_ctor_get(v___x_3709_, 0);
v_isSharedCheck_3764_ = !lean_is_exclusive(v___x_3709_);
if (v_isSharedCheck_3764_ == 0)
{
v___x_3759_ = v___x_3709_;
v_isShared_3760_ = v_isSharedCheck_3764_;
goto v_resetjp_3758_;
}
else
{
lean_inc(v_a_3757_);
lean_dec(v___x_3709_);
v___x_3759_ = lean_box(0);
v_isShared_3760_ = v_isSharedCheck_3764_;
goto v_resetjp_3758_;
}
v_resetjp_3758_:
{
lean_object* v___x_3762_; 
if (v_isShared_3760_ == 0)
{
v___x_3762_ = v___x_3759_;
goto v_reusejp_3761_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3763_, 0, v_a_3757_);
v___x_3762_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3761_;
}
v_reusejp_3761_:
{
return v___x_3762_;
}
}
}
}
else
{
lean_object* v___x_3765_; lean_object* v___x_3767_; 
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v___x_3765_ = lean_box(0);
if (v_isShared_3706_ == 0)
{
lean_ctor_set(v___x_3705_, 0, v___x_3765_);
v___x_3767_ = v___x_3705_;
goto v_reusejp_3766_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v___x_3765_);
v___x_3767_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3766_;
}
v_reusejp_3766_:
{
return v___x_3767_;
}
}
}
}
else
{
lean_object* v_a_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3777_; 
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v_a_3770_ = lean_ctor_get(v___x_3702_, 0);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___x_3702_);
if (v_isSharedCheck_3777_ == 0)
{
v___x_3772_ = v___x_3702_;
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_a_3770_);
lean_dec(v___x_3702_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3775_; 
if (v_isShared_3773_ == 0)
{
v___x_3775_ = v___x_3772_;
goto v_reusejp_3774_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_a_3770_);
v___x_3775_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3774_;
}
v_reusejp_3774_:
{
return v___x_3775_;
}
}
}
}
else
{
lean_object* v___x_3778_; lean_object* v___x_3779_; 
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v___x_3778_ = lean_box(0);
v___x_3779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3779_, 0, v___x_3778_);
return v___x_3779_;
}
}
}
else
{
lean_object* v___x_3780_; lean_object* v___f_3781_; lean_object* v___x_3782_; 
lean_dec_ref(v___x_3696_);
lean_del_object(v___x_3681_);
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v___x_3780_ = lean_box(v___x_3698_);
v___f_3781_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_3781_, 0, v___x_3780_);
v___x_3782_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3664_, v___y_3665_, v___y_3673_);
if (lean_ptr_tag(v___x_3782_) == 0)
{
lean_object* v_a_3783_; lean_object* v___x_3785_; uint8_t v_isShared_3786_; uint8_t v_isSharedCheck_3853_; 
v_a_3783_ = lean_ctor_get(v___x_3782_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v___x_3782_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3785_ = v___x_3782_;
v_isShared_3786_ = v_isSharedCheck_3853_;
goto v_resetjp_3784_;
}
else
{
lean_inc(v_a_3783_);
lean_dec(v___x_3782_);
v___x_3785_ = lean_box(0);
v_isShared_3786_ = v_isSharedCheck_3853_;
goto v_resetjp_3784_;
}
v_resetjp_3784_:
{
uint8_t v_hasIntCast_3787_; 
v_hasIntCast_3787_ = lean_ctor_get_uint8(v_a_3783_, sizeof(void*)*5);
lean_dec(v_a_3783_);
if (v_hasIntCast_3787_ == 0)
{
lean_object* v___x_3788_; 
v___x_3788_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_3694_);
lean_dec_ref(v_arg_3694_);
if (!lean_is_scalar(v___x_3788_))
{
lean_object* v___x_3845_; lean_object* v___x_3847_; 
lean_dec_ref_known(v___x_3788_, 1);
lean_dec_ref(v___f_3781_);
lean_dec_ref(v_arg_3695_);
v___x_3845_ = lean_box(0);
if (v_isShared_3786_ == 0)
{
lean_ctor_set(v___x_3785_, 0, v___x_3845_);
v___x_3847_ = v___x_3785_;
goto v_reusejp_3846_;
}
else
{
lean_object* v_reuseFailAlloc_3848_; 
v_reuseFailAlloc_3848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3848_, 0, v___x_3845_);
v___x_3847_ = v_reuseFailAlloc_3848_;
goto v_reusejp_3846_;
}
v_reusejp_3846_:
{
return v___x_3847_;
}
}
else
{
lean_object* v___x_3789_; 
lean_del_object(v___x_3785_);
v___x_3789_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
if (lean_ptr_tag(v___x_3789_) == 0)
{
lean_object* v_a_3790_; lean_object* v___x_3792_; uint8_t v_isShared_3793_; uint8_t v_isSharedCheck_3836_; 
v_a_3790_ = lean_ctor_get(v___x_3789_, 0);
v_isSharedCheck_3836_ = !lean_is_exclusive(v___x_3789_);
if (v_isSharedCheck_3836_ == 0)
{
v___x_3792_ = v___x_3789_;
v_isShared_3793_ = v_isSharedCheck_3836_;
goto v_resetjp_3791_;
}
else
{
lean_inc(v_a_3790_);
lean_dec(v___x_3789_);
v___x_3792_ = lean_box(0);
v_isShared_3793_ = v_isSharedCheck_3836_;
goto v_resetjp_3791_;
}
v_resetjp_3791_:
{
lean_object* v___x_3794_; size_t v___x_3795_; size_t v___x_3796_; uint8_t v___x_3797_; 
v___x_3794_ = l_Lean_Expr_appArg_x21(v_a_3790_);
lean_dec(v_a_3790_);
v___x_3795_ = lean_ptr_addr(v___x_3794_);
lean_dec_ref(v___x_3794_);
v___x_3796_ = lean_ptr_addr(v_arg_3695_);
lean_dec_ref(v_arg_3695_);
v___x_3797_ = lean_usize_dec_eq(v___x_3795_, v___x_3796_);
if (v___x_3797_ == 0)
{
lean_object* v___x_3798_; lean_object* v___x_3800_; 
lean_dec_ref(v___f_3781_);
v___x_3798_ = lean_box(0);
if (v_isShared_3793_ == 0)
{
lean_ctor_set(v___x_3792_, 0, v___x_3798_);
v___x_3800_ = v___x_3792_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v___x_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
else
{
lean_object* v___x_3802_; 
lean_del_object(v___x_3792_);
v___x_3802_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3664_, v___y_3665_, v___y_3673_);
if (lean_ptr_tag(v___x_3802_) == 0)
{
lean_object* v_a_3803_; lean_object* v_natCasts_3804_; lean_object* v___x_3805_; 
v_a_3803_ = lean_ctor_get(v___x_3802_, 0);
lean_inc(v_a_3803_);
lean_dec_ref_known(v___x_3802_, 1);
v_natCasts_3804_ = lean_ctor_get(v_a_3803_, 4);
lean_inc_ref(v_natCasts_3804_);
lean_dec(v_a_3803_);
v___x_3805_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3781_, v___y_3664_, v___y_3665_);
if (lean_ptr_tag(v___x_3805_) == 0)
{
lean_object* v___x_3806_; 
lean_dec_ref_known(v___x_3805_, 1);
v___x_3806_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
if (lean_ptr_tag(v___x_3806_) == 0)
{
lean_object* v_a_3807_; lean_object* v___x_3808_; 
v_a_3807_ = lean_ctor_get(v___x_3806_, 0);
lean_inc(v_a_3807_);
lean_dec_ref_known(v___x_3806_, 1);
v___x_3808_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
if (lean_ptr_tag(v___x_3808_) == 0)
{
lean_object* v_a_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; 
v_a_3809_ = lean_ctor_get(v___x_3808_, 0);
lean_inc(v_a_3809_);
lean_dec_ref_known(v___x_3808_, 1);
v___x_3810_ = lean_unsigned_to_nat(0u);
v___x_3811_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(v_a_3807_, v_a_3809_, v_natCasts_3804_, v___x_3810_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
return v___x_3811_;
}
else
{
lean_object* v_a_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3819_; 
lean_dec(v_a_3807_);
lean_dec_ref(v_natCasts_3804_);
v_a_3812_ = lean_ctor_get(v___x_3808_, 0);
v_isSharedCheck_3819_ = !lean_is_exclusive(v___x_3808_);
if (v_isSharedCheck_3819_ == 0)
{
v___x_3814_ = v___x_3808_;
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_a_3812_);
lean_dec(v___x_3808_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v___x_3817_; 
if (v_isShared_3815_ == 0)
{
v___x_3817_ = v___x_3814_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3818_; 
v_reuseFailAlloc_3818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3818_, 0, v_a_3812_);
v___x_3817_ = v_reuseFailAlloc_3818_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
return v___x_3817_;
}
}
}
}
else
{
lean_object* v_a_3820_; lean_object* v___x_3822_; uint8_t v_isShared_3823_; uint8_t v_isSharedCheck_3827_; 
lean_dec_ref(v_natCasts_3804_);
v_a_3820_ = lean_ctor_get(v___x_3806_, 0);
v_isSharedCheck_3827_ = !lean_is_exclusive(v___x_3806_);
if (v_isSharedCheck_3827_ == 0)
{
v___x_3822_ = v___x_3806_;
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
else
{
lean_inc(v_a_3820_);
lean_dec(v___x_3806_);
v___x_3822_ = lean_box(0);
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
v_resetjp_3821_:
{
lean_object* v___x_3825_; 
if (v_isShared_3823_ == 0)
{
v___x_3825_ = v___x_3822_;
goto v_reusejp_3824_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v_a_3820_);
v___x_3825_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3824_;
}
v_reusejp_3824_:
{
return v___x_3825_;
}
}
}
}
else
{
lean_dec_ref(v_natCasts_3804_);
return v___x_3805_;
}
}
else
{
lean_object* v_a_3828_; lean_object* v___x_3830_; uint8_t v_isShared_3831_; uint8_t v_isSharedCheck_3835_; 
lean_dec_ref(v___f_3781_);
v_a_3828_ = lean_ctor_get(v___x_3802_, 0);
v_isSharedCheck_3835_ = !lean_is_exclusive(v___x_3802_);
if (v_isSharedCheck_3835_ == 0)
{
v___x_3830_ = v___x_3802_;
v_isShared_3831_ = v_isSharedCheck_3835_;
goto v_resetjp_3829_;
}
else
{
lean_inc(v_a_3828_);
lean_dec(v___x_3802_);
v___x_3830_ = lean_box(0);
v_isShared_3831_ = v_isSharedCheck_3835_;
goto v_resetjp_3829_;
}
v_resetjp_3829_:
{
lean_object* v___x_3833_; 
if (v_isShared_3831_ == 0)
{
v___x_3833_ = v___x_3830_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v_a_3828_);
v___x_3833_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
return v___x_3833_;
}
}
}
}
}
}
else
{
lean_object* v_a_3837_; lean_object* v___x_3839_; uint8_t v_isShared_3840_; uint8_t v_isSharedCheck_3844_; 
lean_dec_ref(v___f_3781_);
lean_dec_ref(v_arg_3695_);
v_a_3837_ = lean_ctor_get(v___x_3789_, 0);
v_isSharedCheck_3844_ = !lean_is_exclusive(v___x_3789_);
if (v_isSharedCheck_3844_ == 0)
{
v___x_3839_ = v___x_3789_;
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
else
{
lean_inc(v_a_3837_);
lean_dec(v___x_3789_);
v___x_3839_ = lean_box(0);
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
v_resetjp_3838_:
{
lean_object* v___x_3842_; 
if (v_isShared_3840_ == 0)
{
v___x_3842_ = v___x_3839_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v_a_3837_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
}
}
}
else
{
lean_object* v___x_3849_; lean_object* v___x_3851_; 
lean_dec_ref(v___f_3781_);
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v_arg_3694_);
v___x_3849_ = lean_box(0);
if (v_isShared_3786_ == 0)
{
lean_ctor_set(v___x_3785_, 0, v___x_3849_);
v___x_3851_ = v___x_3785_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v___x_3849_);
v___x_3851_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
return v___x_3851_;
}
}
}
}
else
{
lean_object* v_a_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3861_; 
lean_dec_ref(v___f_3781_);
lean_dec_ref(v_arg_3695_);
lean_dec_ref(v_arg_3694_);
v_a_3854_ = lean_ctor_get(v___x_3782_, 0);
v_isSharedCheck_3861_ = !lean_is_exclusive(v___x_3782_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3856_ = v___x_3782_;
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_a_3854_);
lean_dec(v___x_3782_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3859_; 
if (v_isShared_3857_ == 0)
{
v___x_3859_ = v___x_3856_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v_a_3854_);
v___x_3859_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
return v___x_3859_;
}
}
}
}
}
}
}
v___jp_3683_:
{
lean_object* v___x_3684_; lean_object* v___x_3686_; 
v___x_3684_ = lean_box(0);
if (v_isShared_3682_ == 0)
{
lean_ctor_set(v___x_3681_, 0, v___x_3684_);
v___x_3686_ = v___x_3681_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3687_; 
v_reuseFailAlloc_3687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3687_, 0, v___x_3684_);
v___x_3686_ = v_reuseFailAlloc_3687_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
return v___x_3686_;
}
}
}
}
else
{
lean_object* v_a_3863_; lean_object* v___x_3865_; uint8_t v_isShared_3866_; uint8_t v_isSharedCheck_3870_; 
lean_dec_ref(v___f_3677_);
lean_dec_ref(v___f_3676_);
lean_dec_ref(v_e_3663_);
v_a_3863_ = lean_ctor_get(v___x_3678_, 0);
v_isSharedCheck_3870_ = !lean_is_exclusive(v___x_3678_);
if (v_isSharedCheck_3870_ == 0)
{
v___x_3865_ = v___x_3678_;
v_isShared_3866_ = v_isSharedCheck_3870_;
goto v_resetjp_3864_;
}
else
{
lean_inc(v_a_3863_);
lean_dec(v___x_3678_);
v___x_3865_ = lean_box(0);
v_isShared_3866_ = v_isSharedCheck_3870_;
goto v_resetjp_3864_;
}
v_resetjp_3864_:
{
lean_object* v___x_3868_; 
if (v_isShared_3866_ == 0)
{
v___x_3868_ = v___x_3865_;
goto v_reusejp_3867_;
}
else
{
lean_object* v_reuseFailAlloc_3869_; 
v_reuseFailAlloc_3869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3869_, 0, v_a_3863_);
v___x_3868_ = v_reuseFailAlloc_3869_;
goto v_reusejp_3867_;
}
v_reusejp_3867_:
{
return v___x_3868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___boxed(lean_object* v_e_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_){
_start:
{
lean_object* v_res_3884_; 
v_res_3884_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(v_e_3871_, v___y_3872_, v___y_3873_, v___y_3874_, v___y_3875_, v___y_3876_, v___y_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_);
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
lean_dec(v___y_3880_);
lean_dec_ref(v___y_3879_);
lean_dec(v___y_3878_);
lean_dec_ref(v___y_3877_);
lean_dec(v___y_3876_);
lean_dec_ref(v___y_3875_);
lean_dec(v___y_3874_);
lean_dec(v___y_3873_);
lean_dec(v___y_3872_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0(lean_object* v_a_3885_, lean_object* v_s_3886_){
_start:
{
lean_object* v_toRing_3887_; lean_object* v_invFn_x3f_3888_; lean_object* v_divFn_x3f_3889_; lean_object* v_zpowFn_x3f_3890_; lean_object* v_semiringId_x3f_3891_; lean_object* v_commSemiringInst_3892_; lean_object* v_commRingInst_3893_; lean_object* v_noZeroDivInst_x3f_3894_; lean_object* v_fieldInst_x3f_3895_; lean_object* v_powIdentityInst_x3f_3896_; lean_object* v___x_3898_; uint8_t v_isShared_3899_; uint8_t v_isSharedCheck_3928_; 
v_toRing_3887_ = lean_ctor_get(v_s_3886_, 0);
v_invFn_x3f_3888_ = lean_ctor_get(v_s_3886_, 1);
v_divFn_x3f_3889_ = lean_ctor_get(v_s_3886_, 2);
v_zpowFn_x3f_3890_ = lean_ctor_get(v_s_3886_, 3);
v_semiringId_x3f_3891_ = lean_ctor_get(v_s_3886_, 4);
v_commSemiringInst_3892_ = lean_ctor_get(v_s_3886_, 5);
v_commRingInst_3893_ = lean_ctor_get(v_s_3886_, 6);
v_noZeroDivInst_x3f_3894_ = lean_ctor_get(v_s_3886_, 7);
v_fieldInst_x3f_3895_ = lean_ctor_get(v_s_3886_, 8);
v_powIdentityInst_x3f_3896_ = lean_ctor_get(v_s_3886_, 9);
v_isSharedCheck_3928_ = !lean_is_exclusive(v_s_3886_);
if (v_isSharedCheck_3928_ == 0)
{
v___x_3898_ = v_s_3886_;
v_isShared_3899_ = v_isSharedCheck_3928_;
goto v_resetjp_3897_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3896_);
lean_inc(v_fieldInst_x3f_3895_);
lean_inc(v_noZeroDivInst_x3f_3894_);
lean_inc(v_commRingInst_3893_);
lean_inc(v_commSemiringInst_3892_);
lean_inc(v_semiringId_x3f_3891_);
lean_inc(v_zpowFn_x3f_3890_);
lean_inc(v_divFn_x3f_3889_);
lean_inc(v_invFn_x3f_3888_);
lean_inc(v_toRing_3887_);
lean_dec(v_s_3886_);
v___x_3898_ = lean_box(0);
v_isShared_3899_ = v_isSharedCheck_3928_;
goto v_resetjp_3897_;
}
v_resetjp_3897_:
{
lean_object* v_id_3900_; lean_object* v_type_3901_; lean_object* v_u_3902_; lean_object* v_ringInst_3903_; lean_object* v_semiringInst_3904_; lean_object* v_charInst_x3f_3905_; uint8_t v_symbolicChar_3906_; lean_object* v_addFn_x3f_3907_; lean_object* v_mulFn_x3f_3908_; lean_object* v_subFn_x3f_3909_; lean_object* v_negFn_x3f_3910_; lean_object* v_powFn_x3f_3911_; lean_object* v_natCastFn_x3f_3912_; lean_object* v_natSMulFn_x3f_3913_; lean_object* v_intSMulFn_x3f_3914_; lean_object* v_one_x3f_3915_; lean_object* v___x_3917_; uint8_t v_isShared_3918_; uint8_t v_isSharedCheck_3926_; 
v_id_3900_ = lean_ctor_get(v_toRing_3887_, 0);
v_type_3901_ = lean_ctor_get(v_toRing_3887_, 1);
v_u_3902_ = lean_ctor_get(v_toRing_3887_, 2);
v_ringInst_3903_ = lean_ctor_get(v_toRing_3887_, 3);
v_semiringInst_3904_ = lean_ctor_get(v_toRing_3887_, 4);
v_charInst_x3f_3905_ = lean_ctor_get(v_toRing_3887_, 5);
v_symbolicChar_3906_ = lean_ctor_get_uint8(v_toRing_3887_, sizeof(void*)*16);
v_addFn_x3f_3907_ = lean_ctor_get(v_toRing_3887_, 6);
v_mulFn_x3f_3908_ = lean_ctor_get(v_toRing_3887_, 7);
v_subFn_x3f_3909_ = lean_ctor_get(v_toRing_3887_, 8);
v_negFn_x3f_3910_ = lean_ctor_get(v_toRing_3887_, 9);
v_powFn_x3f_3911_ = lean_ctor_get(v_toRing_3887_, 10);
v_natCastFn_x3f_3912_ = lean_ctor_get(v_toRing_3887_, 12);
v_natSMulFn_x3f_3913_ = lean_ctor_get(v_toRing_3887_, 13);
v_intSMulFn_x3f_3914_ = lean_ctor_get(v_toRing_3887_, 14);
v_one_x3f_3915_ = lean_ctor_get(v_toRing_3887_, 15);
v_isSharedCheck_3926_ = !lean_is_exclusive(v_toRing_3887_);
if (v_isSharedCheck_3926_ == 0)
{
lean_object* v_unused_3927_; 
v_unused_3927_ = lean_ctor_get(v_toRing_3887_, 11);
lean_dec(v_unused_3927_);
v___x_3917_ = v_toRing_3887_;
v_isShared_3918_ = v_isSharedCheck_3926_;
goto v_resetjp_3916_;
}
else
{
lean_inc(v_one_x3f_3915_);
lean_inc(v_intSMulFn_x3f_3914_);
lean_inc(v_natSMulFn_x3f_3913_);
lean_inc(v_natCastFn_x3f_3912_);
lean_inc(v_powFn_x3f_3911_);
lean_inc(v_negFn_x3f_3910_);
lean_inc(v_subFn_x3f_3909_);
lean_inc(v_mulFn_x3f_3908_);
lean_inc(v_addFn_x3f_3907_);
lean_inc(v_charInst_x3f_3905_);
lean_inc(v_semiringInst_3904_);
lean_inc(v_ringInst_3903_);
lean_inc(v_u_3902_);
lean_inc(v_type_3901_);
lean_inc(v_id_3900_);
lean_dec(v_toRing_3887_);
v___x_3917_ = lean_box(0);
v_isShared_3918_ = v_isSharedCheck_3926_;
goto v_resetjp_3916_;
}
v_resetjp_3916_:
{
lean_object* v___x_3919_; lean_object* v___x_3921_; 
v___x_3919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3919_, 0, v_a_3885_);
if (v_isShared_3918_ == 0)
{
lean_ctor_set(v___x_3917_, 11, v___x_3919_);
v___x_3921_ = v___x_3917_;
goto v_reusejp_3920_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v_id_3900_);
lean_ctor_set(v_reuseFailAlloc_3925_, 1, v_type_3901_);
lean_ctor_set(v_reuseFailAlloc_3925_, 2, v_u_3902_);
lean_ctor_set(v_reuseFailAlloc_3925_, 3, v_ringInst_3903_);
lean_ctor_set(v_reuseFailAlloc_3925_, 4, v_semiringInst_3904_);
lean_ctor_set(v_reuseFailAlloc_3925_, 5, v_charInst_x3f_3905_);
lean_ctor_set(v_reuseFailAlloc_3925_, 6, v_addFn_x3f_3907_);
lean_ctor_set(v_reuseFailAlloc_3925_, 7, v_mulFn_x3f_3908_);
lean_ctor_set(v_reuseFailAlloc_3925_, 8, v_subFn_x3f_3909_);
lean_ctor_set(v_reuseFailAlloc_3925_, 9, v_negFn_x3f_3910_);
lean_ctor_set(v_reuseFailAlloc_3925_, 10, v_powFn_x3f_3911_);
lean_ctor_set(v_reuseFailAlloc_3925_, 11, v___x_3919_);
lean_ctor_set(v_reuseFailAlloc_3925_, 12, v_natCastFn_x3f_3912_);
lean_ctor_set(v_reuseFailAlloc_3925_, 13, v_natSMulFn_x3f_3913_);
lean_ctor_set(v_reuseFailAlloc_3925_, 14, v_intSMulFn_x3f_3914_);
lean_ctor_set(v_reuseFailAlloc_3925_, 15, v_one_x3f_3915_);
lean_ctor_set_uint8(v_reuseFailAlloc_3925_, sizeof(void*)*16, v_symbolicChar_3906_);
v___x_3921_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3920_;
}
v_reusejp_3920_:
{
lean_object* v___x_3923_; 
if (v_isShared_3899_ == 0)
{
lean_ctor_set(v___x_3898_, 0, v___x_3921_);
v___x_3923_ = v___x_3898_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3924_; 
v_reuseFailAlloc_3924_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3924_, 0, v___x_3921_);
lean_ctor_set(v_reuseFailAlloc_3924_, 1, v_invFn_x3f_3888_);
lean_ctor_set(v_reuseFailAlloc_3924_, 2, v_divFn_x3f_3889_);
lean_ctor_set(v_reuseFailAlloc_3924_, 3, v_zpowFn_x3f_3890_);
lean_ctor_set(v_reuseFailAlloc_3924_, 4, v_semiringId_x3f_3891_);
lean_ctor_set(v_reuseFailAlloc_3924_, 5, v_commSemiringInst_3892_);
lean_ctor_set(v_reuseFailAlloc_3924_, 6, v_commRingInst_3893_);
lean_ctor_set(v_reuseFailAlloc_3924_, 7, v_noZeroDivInst_x3f_3894_);
lean_ctor_set(v_reuseFailAlloc_3924_, 8, v_fieldInst_x3f_3895_);
lean_ctor_set(v_reuseFailAlloc_3924_, 9, v_powIdentityInst_x3f_3896_);
v___x_3923_ = v_reuseFailAlloc_3924_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
return v___x_3923_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_){
_start:
{
lean_object* v___x_3941_; 
v___x_3941_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
if (lean_ptr_tag(v___x_3941_) == 0)
{
lean_object* v_a_3942_; lean_object* v___x_3944_; uint8_t v_isShared_3945_; uint8_t v_isSharedCheck_4018_; 
v_a_3942_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_4018_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_4018_ == 0)
{
v___x_3944_ = v___x_3941_;
v_isShared_3945_ = v_isSharedCheck_4018_;
goto v_resetjp_3943_;
}
else
{
lean_inc(v_a_3942_);
lean_dec(v___x_3941_);
v___x_3944_ = lean_box(0);
v_isShared_3945_ = v_isSharedCheck_4018_;
goto v_resetjp_3943_;
}
v_resetjp_3943_:
{
lean_object* v_toRing_3946_; lean_object* v_intCastFn_x3f_3947_; 
v_toRing_3946_ = lean_ctor_get(v_a_3942_, 0);
lean_inc_ref(v_toRing_3946_);
lean_dec(v_a_3942_);
v_intCastFn_x3f_3947_ = lean_ctor_get(v_toRing_3946_, 11);
if (lean_obj_tag(v_intCastFn_x3f_3947_) == 1)
{
lean_object* v_val_3948_; lean_object* v___x_3950_; 
lean_inc_ref(v_intCastFn_x3f_3947_);
lean_dec_ref(v_toRing_3946_);
v_val_3948_ = lean_ctor_get(v_intCastFn_x3f_3947_, 0);
lean_inc(v_val_3948_);
lean_dec_ref_known(v_intCastFn_x3f_3947_, 1);
if (v_isShared_3945_ == 0)
{
lean_ctor_set(v___x_3944_, 0, v_val_3948_);
v___x_3950_ = v___x_3944_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3951_; 
v_reuseFailAlloc_3951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3951_, 0, v_val_3948_);
v___x_3950_ = v_reuseFailAlloc_3951_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
return v___x_3950_;
}
}
else
{
lean_object* v_type_3952_; lean_object* v_u_3953_; lean_object* v_ringInst_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v_inst_x27_3959_; lean_object* v_inst_3961_; lean_object* v___y_3962_; lean_object* v___y_3963_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v_instType_3996_; lean_object* v___x_3997_; 
lean_del_object(v___x_3944_);
v_type_3952_ = lean_ctor_get(v_toRing_3946_, 1);
lean_inc_ref_n(v_type_3952_, 3);
v_u_3953_ = lean_ctor_get(v_toRing_3946_, 2);
lean_inc(v_u_3953_);
v_ringInst_3954_ = lean_ctor_get(v_toRing_3946_, 3);
lean_inc_ref(v_ringInst_3954_);
lean_dec_ref(v_toRing_3946_);
v___x_3955_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0));
v___x_3956_ = lean_box(0);
v___x_3957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3957_, 0, v_u_3953_);
lean_ctor_set(v___x_3957_, 1, v___x_3956_);
lean_inc_ref_n(v___x_3957_, 2);
v___x_3958_ = l_Lean_mkConst(v___x_3955_, v___x_3957_);
v_inst_x27_3959_ = l_Lean_mkAppB(v___x_3958_, v_type_3952_, v_ringInst_3954_);
v___x_3994_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1));
v___x_3995_ = l_Lean_mkConst(v___x_3994_, v___x_3957_);
v_instType_3996_ = l_Lean_Expr_app___override(v___x_3995_, v_type_3952_);
v___x_3997_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3996_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
if (lean_ptr_tag(v___x_3997_) == 0)
{
lean_object* v_a_3998_; 
v_a_3998_ = lean_ctor_get(v___x_3997_, 0);
lean_inc(v_a_3998_);
lean_dec_ref_known(v___x_3997_, 1);
if (!lean_is_scalar(v_a_3998_))
{
lean_object* v_val_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; 
v_val_3999_ = lean_ctor_get(v_a_3998_, 0);
lean_inc_n(v_val_3999_, 2);
lean_dec_ref_known(v_a_3998_, 1);
v___x_4000_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3));
v___x_4001_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_4000_, v_val_3999_, v_inst_x27_3959_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
if (lean_ptr_tag(v___x_4001_) == 0)
{
lean_dec_ref_known(v___x_4001_, 1);
v_inst_3961_ = v_val_3999_;
v___y_3962_ = v___y_3929_;
v___y_3963_ = v___y_3934_;
v___y_3964_ = v___y_3935_;
v___y_3965_ = v___y_3936_;
v___y_3966_ = v___y_3937_;
v___y_3967_ = v___y_3938_;
v___y_3968_ = v___y_3939_;
goto v___jp_3960_;
}
else
{
lean_object* v_a_4002_; lean_object* v___x_4004_; uint8_t v_isShared_4005_; uint8_t v_isSharedCheck_4009_; 
lean_dec(v_val_3999_);
lean_dec_ref_known(v___x_3957_, 2);
lean_dec_ref(v_type_3952_);
v_a_4002_ = lean_ctor_get(v___x_4001_, 0);
v_isSharedCheck_4009_ = !lean_is_exclusive(v___x_4001_);
if (v_isSharedCheck_4009_ == 0)
{
v___x_4004_ = v___x_4001_;
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
else
{
lean_inc(v_a_4002_);
lean_dec(v___x_4001_);
v___x_4004_ = lean_box(0);
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
v_resetjp_4003_:
{
lean_object* v___x_4007_; 
if (v_isShared_4005_ == 0)
{
v___x_4007_ = v___x_4004_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v_a_4002_);
v___x_4007_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
return v___x_4007_;
}
}
}
}
else
{
v_inst_3961_ = v_inst_x27_3959_;
v___y_3962_ = v___y_3929_;
v___y_3963_ = v___y_3934_;
v___y_3964_ = v___y_3935_;
v___y_3965_ = v___y_3936_;
v___y_3966_ = v___y_3937_;
v___y_3967_ = v___y_3938_;
v___y_3968_ = v___y_3939_;
goto v___jp_3960_;
}
}
else
{
lean_object* v_a_4010_; lean_object* v___x_4012_; uint8_t v_isShared_4013_; uint8_t v_isSharedCheck_4017_; 
lean_dec_ref(v_inst_x27_3959_);
lean_dec_ref_known(v___x_3957_, 2);
lean_dec_ref(v_type_3952_);
v_a_4010_ = lean_ctor_get(v___x_3997_, 0);
v_isSharedCheck_4017_ = !lean_is_exclusive(v___x_3997_);
if (v_isSharedCheck_4017_ == 0)
{
v___x_4012_ = v___x_3997_;
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
else
{
lean_inc(v_a_4010_);
lean_dec(v___x_3997_);
v___x_4012_ = lean_box(0);
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
v_resetjp_4011_:
{
lean_object* v___x_4015_; 
if (v_isShared_4013_ == 0)
{
v___x_4015_ = v___x_4012_;
goto v_reusejp_4014_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v_a_4010_);
v___x_4015_ = v_reuseFailAlloc_4016_;
goto v_reusejp_4014_;
}
v_reusejp_4014_:
{
return v___x_4015_;
}
}
}
v___jp_3960_:
{
lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; 
v___x_3969_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3970_ = l_Lean_mkConst(v___x_3969_, v___x_3957_);
v___x_3971_ = l_Lean_mkAppB(v___x_3970_, v_type_3952_, v_inst_3961_);
v___x_3972_ = l_Lean_Meta_Sym_canon(v___x_3971_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_, v___y_3968_);
if (lean_ptr_tag(v___x_3972_) == 0)
{
lean_object* v_a_3973_; lean_object* v___x_3974_; 
v_a_3973_ = lean_ctor_get(v___x_3972_, 0);
lean_inc(v_a_3973_);
lean_dec_ref_known(v___x_3972_, 1);
v___x_3974_ = l_Lean_Meta_Sym_shareCommon(v_a_3973_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_, v___y_3968_);
if (lean_ptr_tag(v___x_3974_) == 0)
{
lean_object* v_a_3975_; lean_object* v___f_3976_; lean_object* v___x_3977_; 
v_a_3975_ = lean_ctor_get(v___x_3974_, 0);
lean_inc_n(v_a_3975_, 2);
lean_dec_ref_known(v___x_3974_, 1);
v___f_3976_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_3976_, 0, v_a_3975_);
v___x_3977_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3976_, v___y_3962_, v___y_3964_);
if (lean_ptr_tag(v___x_3977_) == 0)
{
lean_object* v___x_3979_; uint8_t v_isShared_3980_; uint8_t v_isSharedCheck_3984_; 
v_isSharedCheck_3984_ = !lean_is_exclusive(v___x_3977_);
if (v_isSharedCheck_3984_ == 0)
{
lean_object* v_unused_3985_; 
v_unused_3985_ = lean_ctor_get(v___x_3977_, 0);
lean_dec(v_unused_3985_);
v___x_3979_ = v___x_3977_;
v_isShared_3980_ = v_isSharedCheck_3984_;
goto v_resetjp_3978_;
}
else
{
lean_dec(v___x_3977_);
v___x_3979_ = lean_box(0);
v_isShared_3980_ = v_isSharedCheck_3984_;
goto v_resetjp_3978_;
}
v_resetjp_3978_:
{
lean_object* v___x_3982_; 
if (v_isShared_3980_ == 0)
{
lean_ctor_set(v___x_3979_, 0, v_a_3975_);
v___x_3982_ = v___x_3979_;
goto v_reusejp_3981_;
}
else
{
lean_object* v_reuseFailAlloc_3983_; 
v_reuseFailAlloc_3983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3983_, 0, v_a_3975_);
v___x_3982_ = v_reuseFailAlloc_3983_;
goto v_reusejp_3981_;
}
v_reusejp_3981_:
{
return v___x_3982_;
}
}
}
else
{
lean_object* v_a_3986_; lean_object* v___x_3988_; uint8_t v_isShared_3989_; uint8_t v_isSharedCheck_3993_; 
lean_dec(v_a_3975_);
v_a_3986_ = lean_ctor_get(v___x_3977_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v___x_3977_);
if (v_isSharedCheck_3993_ == 0)
{
v___x_3988_ = v___x_3977_;
v_isShared_3989_ = v_isSharedCheck_3993_;
goto v_resetjp_3987_;
}
else
{
lean_inc(v_a_3986_);
lean_dec(v___x_3977_);
v___x_3988_ = lean_box(0);
v_isShared_3989_ = v_isSharedCheck_3993_;
goto v_resetjp_3987_;
}
v_resetjp_3987_:
{
lean_object* v___x_3991_; 
if (v_isShared_3989_ == 0)
{
v___x_3991_ = v___x_3988_;
goto v_reusejp_3990_;
}
else
{
lean_object* v_reuseFailAlloc_3992_; 
v_reuseFailAlloc_3992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3992_, 0, v_a_3986_);
v___x_3991_ = v_reuseFailAlloc_3992_;
goto v_reusejp_3990_;
}
v_reusejp_3990_:
{
return v___x_3991_;
}
}
}
}
else
{
return v___x_3974_;
}
}
else
{
return v___x_3972_;
}
}
}
}
}
else
{
lean_object* v_a_4019_; lean_object* v___x_4021_; uint8_t v_isShared_4022_; uint8_t v_isSharedCheck_4026_; 
v_a_4019_ = lean_ctor_get(v___x_3941_, 0);
v_isSharedCheck_4026_ = !lean_is_exclusive(v___x_3941_);
if (v_isSharedCheck_4026_ == 0)
{
v___x_4021_ = v___x_3941_;
v_isShared_4022_ = v_isSharedCheck_4026_;
goto v_resetjp_4020_;
}
else
{
lean_inc(v_a_4019_);
lean_dec(v___x_3941_);
v___x_4021_ = lean_box(0);
v_isShared_4022_ = v_isSharedCheck_4026_;
goto v_resetjp_4020_;
}
v_resetjp_4020_:
{
lean_object* v___x_4024_; 
if (v_isShared_4022_ == 0)
{
v___x_4024_ = v___x_4021_;
goto v_reusejp_4023_;
}
else
{
lean_object* v_reuseFailAlloc_4025_; 
v_reuseFailAlloc_4025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4025_, 0, v_a_4019_);
v___x_4024_ = v_reuseFailAlloc_4025_;
goto v_reusejp_4023_;
}
v_reusejp_4023_:
{
return v___x_4024_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___boxed(lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_){
_start:
{
lean_object* v_res_4039_; 
v_res_4039_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_);
lean_dec(v___y_4037_);
lean_dec_ref(v___y_4036_);
lean_dec(v___y_4035_);
lean_dec_ref(v___y_4034_);
lean_dec(v___y_4033_);
lean_dec_ref(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec_ref(v___y_4030_);
lean_dec(v___y_4029_);
lean_dec(v___y_4028_);
lean_dec_ref(v___y_4027_);
return v_res_4039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(uint8_t v___x_4040_, lean_object* v_s_4041_){
_start:
{
lean_object* v_toRingState_4042_; lean_object* v_denoteEntries_4043_; lean_object* v_nextId_4044_; lean_object* v_steps_4045_; lean_object* v_queue_4046_; lean_object* v_basis_4047_; lean_object* v_diseqs_4048_; uint8_t v_recheck_4049_; lean_object* v_invSet_4050_; lean_object* v_powIdentityVarCount_4051_; lean_object* v_numEq0_x3f_4052_; uint8_t v_numEq0Updated_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4075_; 
v_toRingState_4042_ = lean_ctor_get(v_s_4041_, 0);
v_denoteEntries_4043_ = lean_ctor_get(v_s_4041_, 1);
v_nextId_4044_ = lean_ctor_get(v_s_4041_, 2);
v_steps_4045_ = lean_ctor_get(v_s_4041_, 3);
v_queue_4046_ = lean_ctor_get(v_s_4041_, 4);
v_basis_4047_ = lean_ctor_get(v_s_4041_, 5);
v_diseqs_4048_ = lean_ctor_get(v_s_4041_, 6);
v_recheck_4049_ = lean_ctor_get_uint8(v_s_4041_, sizeof(void*)*10);
v_invSet_4050_ = lean_ctor_get(v_s_4041_, 7);
v_powIdentityVarCount_4051_ = lean_ctor_get(v_s_4041_, 8);
v_numEq0_x3f_4052_ = lean_ctor_get(v_s_4041_, 9);
v_numEq0Updated_4053_ = lean_ctor_get_uint8(v_s_4041_, sizeof(void*)*10 + 1);
v_isSharedCheck_4075_ = !lean_is_exclusive(v_s_4041_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_4055_ = v_s_4041_;
v_isShared_4056_ = v_isSharedCheck_4075_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_numEq0_x3f_4052_);
lean_inc(v_powIdentityVarCount_4051_);
lean_inc(v_invSet_4050_);
lean_inc(v_diseqs_4048_);
lean_inc(v_basis_4047_);
lean_inc(v_queue_4046_);
lean_inc(v_steps_4045_);
lean_inc(v_nextId_4044_);
lean_inc(v_denoteEntries_4043_);
lean_inc(v_toRingState_4042_);
lean_dec(v_s_4041_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4075_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v_vars_4057_; lean_object* v_varMap_4058_; lean_object* v_denote_4059_; lean_object* v_natCastSet_4060_; lean_object* v___x_4062_; uint8_t v_isShared_4063_; uint8_t v_isSharedCheck_4073_; 
v_vars_4057_ = lean_ctor_get(v_toRingState_4042_, 0);
v_varMap_4058_ = lean_ctor_get(v_toRingState_4042_, 1);
v_denote_4059_ = lean_ctor_get(v_toRingState_4042_, 2);
v_natCastSet_4060_ = lean_ctor_get(v_toRingState_4042_, 3);
v_isSharedCheck_4073_ = !lean_is_exclusive(v_toRingState_4042_);
if (v_isSharedCheck_4073_ == 0)
{
lean_object* v_unused_4074_; 
v_unused_4074_ = lean_ctor_get(v_toRingState_4042_, 4);
lean_dec(v_unused_4074_);
v___x_4062_ = v_toRingState_4042_;
v_isShared_4063_ = v_isSharedCheck_4073_;
goto v_resetjp_4061_;
}
else
{
lean_inc(v_natCastSet_4060_);
lean_inc(v_denote_4059_);
lean_inc(v_varMap_4058_);
lean_inc(v_vars_4057_);
lean_dec(v_toRingState_4042_);
v___x_4062_ = lean_box(0);
v_isShared_4063_ = v_isSharedCheck_4073_;
goto v_resetjp_4061_;
}
v_resetjp_4061_:
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4068_; 
v___x_4064_ = lean_unsigned_to_nat(32u);
v___x_4065_ = lean_mk_empty_array_with_capacity(v___x_4064_);
lean_dec_ref(v___x_4065_);
v___x_4066_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1);
if (v_isShared_4063_ == 0)
{
lean_ctor_set(v___x_4062_, 4, v___x_4066_);
v___x_4068_ = v___x_4062_;
goto v_reusejp_4067_;
}
else
{
lean_object* v_reuseFailAlloc_4072_; 
v_reuseFailAlloc_4072_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4072_, 0, v_vars_4057_);
lean_ctor_set(v_reuseFailAlloc_4072_, 1, v_varMap_4058_);
lean_ctor_set(v_reuseFailAlloc_4072_, 2, v_denote_4059_);
lean_ctor_set(v_reuseFailAlloc_4072_, 3, v_natCastSet_4060_);
lean_ctor_set(v_reuseFailAlloc_4072_, 4, v___x_4066_);
v___x_4068_ = v_reuseFailAlloc_4072_;
goto v_reusejp_4067_;
}
v_reusejp_4067_:
{
lean_object* v___x_4070_; 
lean_ctor_set_uint8(v___x_4068_, sizeof(void*)*5, v___x_4040_);
if (v_isShared_4056_ == 0)
{
lean_ctor_set(v___x_4055_, 0, v___x_4068_);
v___x_4070_ = v___x_4055_;
goto v_reusejp_4069_;
}
else
{
lean_object* v_reuseFailAlloc_4071_; 
v_reuseFailAlloc_4071_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4071_, 0, v___x_4068_);
lean_ctor_set(v_reuseFailAlloc_4071_, 1, v_denoteEntries_4043_);
lean_ctor_set(v_reuseFailAlloc_4071_, 2, v_nextId_4044_);
lean_ctor_set(v_reuseFailAlloc_4071_, 3, v_steps_4045_);
lean_ctor_set(v_reuseFailAlloc_4071_, 4, v_queue_4046_);
lean_ctor_set(v_reuseFailAlloc_4071_, 5, v_basis_4047_);
lean_ctor_set(v_reuseFailAlloc_4071_, 6, v_diseqs_4048_);
lean_ctor_set(v_reuseFailAlloc_4071_, 7, v_invSet_4050_);
lean_ctor_set(v_reuseFailAlloc_4071_, 8, v_powIdentityVarCount_4051_);
lean_ctor_set(v_reuseFailAlloc_4071_, 9, v_numEq0_x3f_4052_);
lean_ctor_set_uint8(v_reuseFailAlloc_4071_, sizeof(void*)*10, v_recheck_4049_);
lean_ctor_set_uint8(v_reuseFailAlloc_4071_, sizeof(void*)*10 + 1, v_numEq0Updated_4053_);
v___x_4070_ = v_reuseFailAlloc_4071_;
goto v_reusejp_4069_;
}
v_reusejp_4069_:
{
return v___x_4070_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed(lean_object* v___x_4076_, lean_object* v_s_4077_){
_start:
{
uint8_t v___x_113609__boxed_4078_; lean_object* v_res_4079_; 
v___x_113609__boxed_4078_ = lean_unbox(v___x_4076_);
v_res_4079_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(v___x_113609__boxed_4078_, v_s_4077_);
return v_res_4079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(lean_object* v_u_4080_, lean_object* v_type_4081_, lean_object* v_semiringInst_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_){
_start:
{
lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v_inst_x27_4094_; lean_object* v_inst_4096_; lean_object* v___y_4097_; lean_object* v___y_4098_; lean_object* v___y_4099_; lean_object* v___y_4100_; lean_object* v___y_4101_; lean_object* v___y_4102_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v_instType_4111_; lean_object* v___x_4112_; 
v___x_4090_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0));
v___x_4091_ = lean_box(0);
v___x_4092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4092_, 0, v_u_4080_);
lean_ctor_set(v___x_4092_, 1, v___x_4091_);
lean_inc_ref_n(v___x_4092_, 2);
v___x_4093_ = l_Lean_mkConst(v___x_4090_, v___x_4092_);
lean_inc_ref_n(v_type_4081_, 2);
v_inst_x27_4094_ = l_Lean_mkAppB(v___x_4093_, v_type_4081_, v_semiringInst_4082_);
v___x_4109_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1));
v___x_4110_ = l_Lean_mkConst(v___x_4109_, v___x_4092_);
v_instType_4111_ = l_Lean_Expr_app___override(v___x_4110_, v_type_4081_);
v___x_4112_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_4111_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
if (lean_ptr_tag(v___x_4112_) == 0)
{
lean_object* v_a_4113_; 
v_a_4113_ = lean_ctor_get(v___x_4112_, 0);
lean_inc(v_a_4113_);
lean_dec_ref_known(v___x_4112_, 1);
if (!lean_is_scalar(v_a_4113_))
{
lean_object* v_val_4114_; lean_object* v___x_4115_; lean_object* v___x_4116_; 
v_val_4114_ = lean_ctor_get(v_a_4113_, 0);
lean_inc_n(v_val_4114_, 2);
lean_dec_ref_known(v_a_4113_, 1);
v___x_4115_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4116_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_4115_, v_val_4114_, v_inst_x27_4094_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
if (lean_ptr_tag(v___x_4116_) == 0)
{
lean_dec_ref_known(v___x_4116_, 1);
v_inst_4096_ = v_val_4114_;
v___y_4097_ = v___y_4083_;
v___y_4098_ = v___y_4084_;
v___y_4099_ = v___y_4085_;
v___y_4100_ = v___y_4086_;
v___y_4101_ = v___y_4087_;
v___y_4102_ = v___y_4088_;
goto v___jp_4095_;
}
else
{
lean_object* v_a_4117_; lean_object* v___x_4119_; uint8_t v_isShared_4120_; uint8_t v_isSharedCheck_4124_; 
lean_dec(v_val_4114_);
lean_dec_ref_known(v___x_4092_, 2);
lean_dec_ref(v_type_4081_);
v_a_4117_ = lean_ctor_get(v___x_4116_, 0);
v_isSharedCheck_4124_ = !lean_is_exclusive(v___x_4116_);
if (v_isSharedCheck_4124_ == 0)
{
v___x_4119_ = v___x_4116_;
v_isShared_4120_ = v_isSharedCheck_4124_;
goto v_resetjp_4118_;
}
else
{
lean_inc(v_a_4117_);
lean_dec(v___x_4116_);
v___x_4119_ = lean_box(0);
v_isShared_4120_ = v_isSharedCheck_4124_;
goto v_resetjp_4118_;
}
v_resetjp_4118_:
{
lean_object* v___x_4122_; 
if (v_isShared_4120_ == 0)
{
v___x_4122_ = v___x_4119_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4123_; 
v_reuseFailAlloc_4123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4123_, 0, v_a_4117_);
v___x_4122_ = v_reuseFailAlloc_4123_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
return v___x_4122_;
}
}
}
}
else
{
v_inst_4096_ = v_inst_x27_4094_;
v___y_4097_ = v___y_4083_;
v___y_4098_ = v___y_4084_;
v___y_4099_ = v___y_4085_;
v___y_4100_ = v___y_4086_;
v___y_4101_ = v___y_4087_;
v___y_4102_ = v___y_4088_;
goto v___jp_4095_;
}
}
else
{
lean_object* v_a_4125_; lean_object* v___x_4127_; uint8_t v_isShared_4128_; uint8_t v_isSharedCheck_4132_; 
lean_dec_ref(v_inst_x27_4094_);
lean_dec_ref_known(v___x_4092_, 2);
lean_dec_ref(v_type_4081_);
v_a_4125_ = lean_ctor_get(v___x_4112_, 0);
v_isSharedCheck_4132_ = !lean_is_exclusive(v___x_4112_);
if (v_isSharedCheck_4132_ == 0)
{
v___x_4127_ = v___x_4112_;
v_isShared_4128_ = v_isSharedCheck_4132_;
goto v_resetjp_4126_;
}
else
{
lean_inc(v_a_4125_);
lean_dec(v___x_4112_);
v___x_4127_ = lean_box(0);
v_isShared_4128_ = v_isSharedCheck_4132_;
goto v_resetjp_4126_;
}
v_resetjp_4126_:
{
lean_object* v___x_4130_; 
if (v_isShared_4128_ == 0)
{
v___x_4130_ = v___x_4127_;
goto v_reusejp_4129_;
}
else
{
lean_object* v_reuseFailAlloc_4131_; 
v_reuseFailAlloc_4131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4131_, 0, v_a_4125_);
v___x_4130_ = v_reuseFailAlloc_4131_;
goto v_reusejp_4129_;
}
v_reusejp_4129_:
{
return v___x_4130_;
}
}
}
v___jp_4095_:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; 
v___x_4103_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4104_ = l_Lean_mkConst(v___x_4103_, v___x_4092_);
v___x_4105_ = l_Lean_mkAppB(v___x_4104_, v_type_4081_, v_inst_4096_);
v___x_4106_ = l_Lean_Meta_Sym_canon(v___x_4105_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_);
if (lean_ptr_tag(v___x_4106_) == 0)
{
lean_object* v_a_4107_; lean_object* v___x_4108_; 
v_a_4107_ = lean_ctor_get(v___x_4106_, 0);
lean_inc(v_a_4107_);
lean_dec_ref_known(v___x_4106_, 1);
v___x_4108_ = l_Lean_Meta_Sym_shareCommon(v_a_4107_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_);
return v___x_4108_;
}
else
{
return v___x_4106_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_u_4133_, lean_object* v_type_4134_, lean_object* v_semiringInst_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_){
_start:
{
lean_object* v_res_4143_; 
v_res_4143_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_4133_, v_type_4134_, v_semiringInst_4135_, v___y_4136_, v___y_4137_, v___y_4138_, v___y_4139_, v___y_4140_, v___y_4141_);
lean_dec(v___y_4141_);
lean_dec_ref(v___y_4140_);
lean_dec(v___y_4139_);
lean_dec_ref(v___y_4138_);
lean_dec(v___y_4137_);
lean_dec_ref(v___y_4136_);
return v_res_4143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0(lean_object* v_a_4144_, lean_object* v_s_4145_){
_start:
{
lean_object* v_toRing_4146_; lean_object* v_invFn_x3f_4147_; lean_object* v_divFn_x3f_4148_; lean_object* v_zpowFn_x3f_4149_; lean_object* v_semiringId_x3f_4150_; lean_object* v_commSemiringInst_4151_; lean_object* v_commRingInst_4152_; lean_object* v_noZeroDivInst_x3f_4153_; lean_object* v_fieldInst_x3f_4154_; lean_object* v_powIdentityInst_x3f_4155_; lean_object* v___x_4157_; uint8_t v_isShared_4158_; uint8_t v_isSharedCheck_4187_; 
v_toRing_4146_ = lean_ctor_get(v_s_4145_, 0);
v_invFn_x3f_4147_ = lean_ctor_get(v_s_4145_, 1);
v_divFn_x3f_4148_ = lean_ctor_get(v_s_4145_, 2);
v_zpowFn_x3f_4149_ = lean_ctor_get(v_s_4145_, 3);
v_semiringId_x3f_4150_ = lean_ctor_get(v_s_4145_, 4);
v_commSemiringInst_4151_ = lean_ctor_get(v_s_4145_, 5);
v_commRingInst_4152_ = lean_ctor_get(v_s_4145_, 6);
v_noZeroDivInst_x3f_4153_ = lean_ctor_get(v_s_4145_, 7);
v_fieldInst_x3f_4154_ = lean_ctor_get(v_s_4145_, 8);
v_powIdentityInst_x3f_4155_ = lean_ctor_get(v_s_4145_, 9);
v_isSharedCheck_4187_ = !lean_is_exclusive(v_s_4145_);
if (v_isSharedCheck_4187_ == 0)
{
v___x_4157_ = v_s_4145_;
v_isShared_4158_ = v_isSharedCheck_4187_;
goto v_resetjp_4156_;
}
else
{
lean_inc(v_powIdentityInst_x3f_4155_);
lean_inc(v_fieldInst_x3f_4154_);
lean_inc(v_noZeroDivInst_x3f_4153_);
lean_inc(v_commRingInst_4152_);
lean_inc(v_commSemiringInst_4151_);
lean_inc(v_semiringId_x3f_4150_);
lean_inc(v_zpowFn_x3f_4149_);
lean_inc(v_divFn_x3f_4148_);
lean_inc(v_invFn_x3f_4147_);
lean_inc(v_toRing_4146_);
lean_dec(v_s_4145_);
v___x_4157_ = lean_box(0);
v_isShared_4158_ = v_isSharedCheck_4187_;
goto v_resetjp_4156_;
}
v_resetjp_4156_:
{
lean_object* v_id_4159_; lean_object* v_type_4160_; lean_object* v_u_4161_; lean_object* v_ringInst_4162_; lean_object* v_semiringInst_4163_; lean_object* v_charInst_x3f_4164_; uint8_t v_symbolicChar_4165_; lean_object* v_addFn_x3f_4166_; lean_object* v_mulFn_x3f_4167_; lean_object* v_subFn_x3f_4168_; lean_object* v_negFn_x3f_4169_; lean_object* v_powFn_x3f_4170_; lean_object* v_intCastFn_x3f_4171_; lean_object* v_natSMulFn_x3f_4172_; lean_object* v_intSMulFn_x3f_4173_; lean_object* v_one_x3f_4174_; lean_object* v___x_4176_; uint8_t v_isShared_4177_; uint8_t v_isSharedCheck_4185_; 
v_id_4159_ = lean_ctor_get(v_toRing_4146_, 0);
v_type_4160_ = lean_ctor_get(v_toRing_4146_, 1);
v_u_4161_ = lean_ctor_get(v_toRing_4146_, 2);
v_ringInst_4162_ = lean_ctor_get(v_toRing_4146_, 3);
v_semiringInst_4163_ = lean_ctor_get(v_toRing_4146_, 4);
v_charInst_x3f_4164_ = lean_ctor_get(v_toRing_4146_, 5);
v_symbolicChar_4165_ = lean_ctor_get_uint8(v_toRing_4146_, sizeof(void*)*16);
v_addFn_x3f_4166_ = lean_ctor_get(v_toRing_4146_, 6);
v_mulFn_x3f_4167_ = lean_ctor_get(v_toRing_4146_, 7);
v_subFn_x3f_4168_ = lean_ctor_get(v_toRing_4146_, 8);
v_negFn_x3f_4169_ = lean_ctor_get(v_toRing_4146_, 9);
v_powFn_x3f_4170_ = lean_ctor_get(v_toRing_4146_, 10);
v_intCastFn_x3f_4171_ = lean_ctor_get(v_toRing_4146_, 11);
v_natSMulFn_x3f_4172_ = lean_ctor_get(v_toRing_4146_, 13);
v_intSMulFn_x3f_4173_ = lean_ctor_get(v_toRing_4146_, 14);
v_one_x3f_4174_ = lean_ctor_get(v_toRing_4146_, 15);
v_isSharedCheck_4185_ = !lean_is_exclusive(v_toRing_4146_);
if (v_isSharedCheck_4185_ == 0)
{
lean_object* v_unused_4186_; 
v_unused_4186_ = lean_ctor_get(v_toRing_4146_, 12);
lean_dec(v_unused_4186_);
v___x_4176_ = v_toRing_4146_;
v_isShared_4177_ = v_isSharedCheck_4185_;
goto v_resetjp_4175_;
}
else
{
lean_inc(v_one_x3f_4174_);
lean_inc(v_intSMulFn_x3f_4173_);
lean_inc(v_natSMulFn_x3f_4172_);
lean_inc(v_intCastFn_x3f_4171_);
lean_inc(v_powFn_x3f_4170_);
lean_inc(v_negFn_x3f_4169_);
lean_inc(v_subFn_x3f_4168_);
lean_inc(v_mulFn_x3f_4167_);
lean_inc(v_addFn_x3f_4166_);
lean_inc(v_charInst_x3f_4164_);
lean_inc(v_semiringInst_4163_);
lean_inc(v_ringInst_4162_);
lean_inc(v_u_4161_);
lean_inc(v_type_4160_);
lean_inc(v_id_4159_);
lean_dec(v_toRing_4146_);
v___x_4176_ = lean_box(0);
v_isShared_4177_ = v_isSharedCheck_4185_;
goto v_resetjp_4175_;
}
v_resetjp_4175_:
{
lean_object* v___x_4178_; lean_object* v___x_4180_; 
v___x_4178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4178_, 0, v_a_4144_);
if (v_isShared_4177_ == 0)
{
lean_ctor_set(v___x_4176_, 12, v___x_4178_);
v___x_4180_ = v___x_4176_;
goto v_reusejp_4179_;
}
else
{
lean_object* v_reuseFailAlloc_4184_; 
v_reuseFailAlloc_4184_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_4184_, 0, v_id_4159_);
lean_ctor_set(v_reuseFailAlloc_4184_, 1, v_type_4160_);
lean_ctor_set(v_reuseFailAlloc_4184_, 2, v_u_4161_);
lean_ctor_set(v_reuseFailAlloc_4184_, 3, v_ringInst_4162_);
lean_ctor_set(v_reuseFailAlloc_4184_, 4, v_semiringInst_4163_);
lean_ctor_set(v_reuseFailAlloc_4184_, 5, v_charInst_x3f_4164_);
lean_ctor_set(v_reuseFailAlloc_4184_, 6, v_addFn_x3f_4166_);
lean_ctor_set(v_reuseFailAlloc_4184_, 7, v_mulFn_x3f_4167_);
lean_ctor_set(v_reuseFailAlloc_4184_, 8, v_subFn_x3f_4168_);
lean_ctor_set(v_reuseFailAlloc_4184_, 9, v_negFn_x3f_4169_);
lean_ctor_set(v_reuseFailAlloc_4184_, 10, v_powFn_x3f_4170_);
lean_ctor_set(v_reuseFailAlloc_4184_, 11, v_intCastFn_x3f_4171_);
lean_ctor_set(v_reuseFailAlloc_4184_, 12, v___x_4178_);
lean_ctor_set(v_reuseFailAlloc_4184_, 13, v_natSMulFn_x3f_4172_);
lean_ctor_set(v_reuseFailAlloc_4184_, 14, v_intSMulFn_x3f_4173_);
lean_ctor_set(v_reuseFailAlloc_4184_, 15, v_one_x3f_4174_);
lean_ctor_set_uint8(v_reuseFailAlloc_4184_, sizeof(void*)*16, v_symbolicChar_4165_);
v___x_4180_ = v_reuseFailAlloc_4184_;
goto v_reusejp_4179_;
}
v_reusejp_4179_:
{
lean_object* v___x_4182_; 
if (v_isShared_4158_ == 0)
{
lean_ctor_set(v___x_4157_, 0, v___x_4180_);
v___x_4182_ = v___x_4157_;
goto v_reusejp_4181_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v___x_4180_);
lean_ctor_set(v_reuseFailAlloc_4183_, 1, v_invFn_x3f_4147_);
lean_ctor_set(v_reuseFailAlloc_4183_, 2, v_divFn_x3f_4148_);
lean_ctor_set(v_reuseFailAlloc_4183_, 3, v_zpowFn_x3f_4149_);
lean_ctor_set(v_reuseFailAlloc_4183_, 4, v_semiringId_x3f_4150_);
lean_ctor_set(v_reuseFailAlloc_4183_, 5, v_commSemiringInst_4151_);
lean_ctor_set(v_reuseFailAlloc_4183_, 6, v_commRingInst_4152_);
lean_ctor_set(v_reuseFailAlloc_4183_, 7, v_noZeroDivInst_x3f_4153_);
lean_ctor_set(v_reuseFailAlloc_4183_, 8, v_fieldInst_x3f_4154_);
lean_ctor_set(v_reuseFailAlloc_4183_, 9, v_powIdentityInst_x3f_4155_);
v___x_4182_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4181_;
}
v_reusejp_4181_:
{
return v___x_4182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_){
_start:
{
lean_object* v___x_4200_; 
v___x_4200_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_);
if (lean_ptr_tag(v___x_4200_) == 0)
{
lean_object* v_a_4201_; lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4234_; 
v_a_4201_ = lean_ctor_get(v___x_4200_, 0);
v_isSharedCheck_4234_ = !lean_is_exclusive(v___x_4200_);
if (v_isSharedCheck_4234_ == 0)
{
v___x_4203_ = v___x_4200_;
v_isShared_4204_ = v_isSharedCheck_4234_;
goto v_resetjp_4202_;
}
else
{
lean_inc(v_a_4201_);
lean_dec(v___x_4200_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4234_;
goto v_resetjp_4202_;
}
v_resetjp_4202_:
{
lean_object* v_toRing_4205_; lean_object* v_natCastFn_x3f_4206_; 
v_toRing_4205_ = lean_ctor_get(v_a_4201_, 0);
lean_inc_ref(v_toRing_4205_);
lean_dec(v_a_4201_);
v_natCastFn_x3f_4206_ = lean_ctor_get(v_toRing_4205_, 12);
if (lean_obj_tag(v_natCastFn_x3f_4206_) == 1)
{
lean_object* v_val_4207_; lean_object* v___x_4209_; 
lean_inc_ref(v_natCastFn_x3f_4206_);
lean_dec_ref(v_toRing_4205_);
v_val_4207_ = lean_ctor_get(v_natCastFn_x3f_4206_, 0);
lean_inc(v_val_4207_);
lean_dec_ref_known(v_natCastFn_x3f_4206_, 1);
if (v_isShared_4204_ == 0)
{
lean_ctor_set(v___x_4203_, 0, v_val_4207_);
v___x_4209_ = v___x_4203_;
goto v_reusejp_4208_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v_val_4207_);
v___x_4209_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4208_;
}
v_reusejp_4208_:
{
return v___x_4209_;
}
}
else
{
lean_object* v_type_4211_; lean_object* v_u_4212_; lean_object* v_semiringInst_4213_; lean_object* v___x_4214_; 
lean_del_object(v___x_4203_);
v_type_4211_ = lean_ctor_get(v_toRing_4205_, 1);
lean_inc_ref(v_type_4211_);
v_u_4212_ = lean_ctor_get(v_toRing_4205_, 2);
lean_inc(v_u_4212_);
v_semiringInst_4213_ = lean_ctor_get(v_toRing_4205_, 4);
lean_inc_ref(v_semiringInst_4213_);
lean_dec_ref(v_toRing_4205_);
v___x_4214_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_4212_, v_type_4211_, v_semiringInst_4213_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_);
if (lean_ptr_tag(v___x_4214_) == 0)
{
lean_object* v_a_4215_; lean_object* v___f_4216_; lean_object* v___x_4217_; 
v_a_4215_ = lean_ctor_get(v___x_4214_, 0);
lean_inc_n(v_a_4215_, 2);
lean_dec_ref_known(v___x_4214_, 1);
v___f_4216_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0), 2, 1);
lean_closure_set(v___f_4216_, 0, v_a_4215_);
v___x_4217_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_4216_, v___y_4188_, v___y_4194_);
if (lean_ptr_tag(v___x_4217_) == 0)
{
lean_object* v___x_4219_; uint8_t v_isShared_4220_; uint8_t v_isSharedCheck_4224_; 
v_isSharedCheck_4224_ = !lean_is_exclusive(v___x_4217_);
if (v_isSharedCheck_4224_ == 0)
{
lean_object* v_unused_4225_; 
v_unused_4225_ = lean_ctor_get(v___x_4217_, 0);
lean_dec(v_unused_4225_);
v___x_4219_ = v___x_4217_;
v_isShared_4220_ = v_isSharedCheck_4224_;
goto v_resetjp_4218_;
}
else
{
lean_dec(v___x_4217_);
v___x_4219_ = lean_box(0);
v_isShared_4220_ = v_isSharedCheck_4224_;
goto v_resetjp_4218_;
}
v_resetjp_4218_:
{
lean_object* v___x_4222_; 
if (v_isShared_4220_ == 0)
{
lean_ctor_set(v___x_4219_, 0, v_a_4215_);
v___x_4222_ = v___x_4219_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v_a_4215_);
v___x_4222_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
return v___x_4222_;
}
}
}
else
{
lean_object* v_a_4226_; lean_object* v___x_4228_; uint8_t v_isShared_4229_; uint8_t v_isSharedCheck_4233_; 
lean_dec(v_a_4215_);
v_a_4226_ = lean_ctor_get(v___x_4217_, 0);
v_isSharedCheck_4233_ = !lean_is_exclusive(v___x_4217_);
if (v_isSharedCheck_4233_ == 0)
{
v___x_4228_ = v___x_4217_;
v_isShared_4229_ = v_isSharedCheck_4233_;
goto v_resetjp_4227_;
}
else
{
lean_inc(v_a_4226_);
lean_dec(v___x_4217_);
v___x_4228_ = lean_box(0);
v_isShared_4229_ = v_isSharedCheck_4233_;
goto v_resetjp_4227_;
}
v_resetjp_4227_:
{
lean_object* v___x_4231_; 
if (v_isShared_4229_ == 0)
{
v___x_4231_ = v___x_4228_;
goto v_reusejp_4230_;
}
else
{
lean_object* v_reuseFailAlloc_4232_; 
v_reuseFailAlloc_4232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4232_, 0, v_a_4226_);
v___x_4231_ = v_reuseFailAlloc_4232_;
goto v_reusejp_4230_;
}
v_reusejp_4230_:
{
return v___x_4231_;
}
}
}
}
else
{
return v___x_4214_;
}
}
}
}
else
{
lean_object* v_a_4235_; lean_object* v___x_4237_; uint8_t v_isShared_4238_; uint8_t v_isSharedCheck_4242_; 
v_a_4235_ = lean_ctor_get(v___x_4200_, 0);
v_isSharedCheck_4242_ = !lean_is_exclusive(v___x_4200_);
if (v_isSharedCheck_4242_ == 0)
{
v___x_4237_ = v___x_4200_;
v_isShared_4238_ = v_isSharedCheck_4242_;
goto v_resetjp_4236_;
}
else
{
lean_inc(v_a_4235_);
lean_dec(v___x_4200_);
v___x_4237_ = lean_box(0);
v_isShared_4238_ = v_isSharedCheck_4242_;
goto v_resetjp_4236_;
}
v_resetjp_4236_:
{
lean_object* v___x_4240_; 
if (v_isShared_4238_ == 0)
{
v___x_4240_ = v___x_4237_;
goto v_reusejp_4239_;
}
else
{
lean_object* v_reuseFailAlloc_4241_; 
v_reuseFailAlloc_4241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4241_, 0, v_a_4235_);
v___x_4240_ = v_reuseFailAlloc_4241_;
goto v_reusejp_4239_;
}
v_reusejp_4239_:
{
return v___x_4240_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___boxed(lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_){
_start:
{
lean_object* v_res_4255_; 
v_res_4255_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_);
lean_dec(v___y_4253_);
lean_dec_ref(v___y_4252_);
lean_dec(v___y_4251_);
lean_dec_ref(v___y_4250_);
lean_dec(v___y_4249_);
lean_dec_ref(v___y_4248_);
lean_dec(v___y_4247_);
lean_dec_ref(v___y_4246_);
lean_dec(v___y_4245_);
lean_dec(v___y_4244_);
lean_dec_ref(v___y_4243_);
return v_res_4255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2(lean_object* v_e_4256_, lean_object* v_s_4257_){
_start:
{
lean_object* v_toRingState_4258_; lean_object* v_denoteEntries_4259_; lean_object* v_nextId_4260_; lean_object* v_steps_4261_; lean_object* v_queue_4262_; lean_object* v_basis_4263_; lean_object* v_diseqs_4264_; uint8_t v_recheck_4265_; lean_object* v_invSet_4266_; lean_object* v_powIdentityVarCount_4267_; lean_object* v_numEq0_x3f_4268_; uint8_t v_numEq0Updated_4269_; lean_object* v___x_4271_; uint8_t v_isShared_4272_; uint8_t v_isSharedCheck_4290_; 
v_toRingState_4258_ = lean_ctor_get(v_s_4257_, 0);
v_denoteEntries_4259_ = lean_ctor_get(v_s_4257_, 1);
v_nextId_4260_ = lean_ctor_get(v_s_4257_, 2);
v_steps_4261_ = lean_ctor_get(v_s_4257_, 3);
v_queue_4262_ = lean_ctor_get(v_s_4257_, 4);
v_basis_4263_ = lean_ctor_get(v_s_4257_, 5);
v_diseqs_4264_ = lean_ctor_get(v_s_4257_, 6);
v_recheck_4265_ = lean_ctor_get_uint8(v_s_4257_, sizeof(void*)*10);
v_invSet_4266_ = lean_ctor_get(v_s_4257_, 7);
v_powIdentityVarCount_4267_ = lean_ctor_get(v_s_4257_, 8);
v_numEq0_x3f_4268_ = lean_ctor_get(v_s_4257_, 9);
v_numEq0Updated_4269_ = lean_ctor_get_uint8(v_s_4257_, sizeof(void*)*10 + 1);
v_isSharedCheck_4290_ = !lean_is_exclusive(v_s_4257_);
if (v_isSharedCheck_4290_ == 0)
{
v___x_4271_ = v_s_4257_;
v_isShared_4272_ = v_isSharedCheck_4290_;
goto v_resetjp_4270_;
}
else
{
lean_inc(v_numEq0_x3f_4268_);
lean_inc(v_powIdentityVarCount_4267_);
lean_inc(v_invSet_4266_);
lean_inc(v_diseqs_4264_);
lean_inc(v_basis_4263_);
lean_inc(v_queue_4262_);
lean_inc(v_steps_4261_);
lean_inc(v_nextId_4260_);
lean_inc(v_denoteEntries_4259_);
lean_inc(v_toRingState_4258_);
lean_dec(v_s_4257_);
v___x_4271_ = lean_box(0);
v_isShared_4272_ = v_isSharedCheck_4290_;
goto v_resetjp_4270_;
}
v_resetjp_4270_:
{
lean_object* v_vars_4273_; lean_object* v_varMap_4274_; lean_object* v_denote_4275_; lean_object* v_natCastSet_4276_; lean_object* v_natCasts_4277_; uint8_t v_hasIntCast_4278_; lean_object* v___x_4280_; uint8_t v_isShared_4281_; uint8_t v_isSharedCheck_4289_; 
v_vars_4273_ = lean_ctor_get(v_toRingState_4258_, 0);
v_varMap_4274_ = lean_ctor_get(v_toRingState_4258_, 1);
v_denote_4275_ = lean_ctor_get(v_toRingState_4258_, 2);
v_natCastSet_4276_ = lean_ctor_get(v_toRingState_4258_, 3);
v_natCasts_4277_ = lean_ctor_get(v_toRingState_4258_, 4);
v_hasIntCast_4278_ = lean_ctor_get_uint8(v_toRingState_4258_, sizeof(void*)*5);
v_isSharedCheck_4289_ = !lean_is_exclusive(v_toRingState_4258_);
if (v_isSharedCheck_4289_ == 0)
{
v___x_4280_ = v_toRingState_4258_;
v_isShared_4281_ = v_isSharedCheck_4289_;
goto v_resetjp_4279_;
}
else
{
lean_inc(v_natCasts_4277_);
lean_inc(v_natCastSet_4276_);
lean_inc(v_denote_4275_);
lean_inc(v_varMap_4274_);
lean_inc(v_vars_4273_);
lean_dec(v_toRingState_4258_);
v___x_4280_ = lean_box(0);
v_isShared_4281_ = v_isSharedCheck_4289_;
goto v_resetjp_4279_;
}
v_resetjp_4279_:
{
lean_object* v___x_4282_; lean_object* v___x_4284_; 
v___x_4282_ = l_Lean_PersistentArray_push___redArg(v_natCasts_4277_, v_e_4256_);
if (v_isShared_4281_ == 0)
{
lean_ctor_set(v___x_4280_, 4, v___x_4282_);
v___x_4284_ = v___x_4280_;
goto v_reusejp_4283_;
}
else
{
lean_object* v_reuseFailAlloc_4288_; 
v_reuseFailAlloc_4288_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4288_, 0, v_vars_4273_);
lean_ctor_set(v_reuseFailAlloc_4288_, 1, v_varMap_4274_);
lean_ctor_set(v_reuseFailAlloc_4288_, 2, v_denote_4275_);
lean_ctor_set(v_reuseFailAlloc_4288_, 3, v_natCastSet_4276_);
lean_ctor_set(v_reuseFailAlloc_4288_, 4, v___x_4282_);
lean_ctor_set_uint8(v_reuseFailAlloc_4288_, sizeof(void*)*5, v_hasIntCast_4278_);
v___x_4284_ = v_reuseFailAlloc_4288_;
goto v_reusejp_4283_;
}
v_reusejp_4283_:
{
lean_object* v___x_4286_; 
if (v_isShared_4272_ == 0)
{
lean_ctor_set(v___x_4271_, 0, v___x_4284_);
v___x_4286_ = v___x_4271_;
goto v_reusejp_4285_;
}
else
{
lean_object* v_reuseFailAlloc_4287_; 
v_reuseFailAlloc_4287_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4287_, 0, v___x_4284_);
lean_ctor_set(v_reuseFailAlloc_4287_, 1, v_denoteEntries_4259_);
lean_ctor_set(v_reuseFailAlloc_4287_, 2, v_nextId_4260_);
lean_ctor_set(v_reuseFailAlloc_4287_, 3, v_steps_4261_);
lean_ctor_set(v_reuseFailAlloc_4287_, 4, v_queue_4262_);
lean_ctor_set(v_reuseFailAlloc_4287_, 5, v_basis_4263_);
lean_ctor_set(v_reuseFailAlloc_4287_, 6, v_diseqs_4264_);
lean_ctor_set(v_reuseFailAlloc_4287_, 7, v_invSet_4266_);
lean_ctor_set(v_reuseFailAlloc_4287_, 8, v_powIdentityVarCount_4267_);
lean_ctor_set(v_reuseFailAlloc_4287_, 9, v_numEq0_x3f_4268_);
lean_ctor_set_uint8(v_reuseFailAlloc_4287_, sizeof(void*)*10, v_recheck_4265_);
lean_ctor_set_uint8(v_reuseFailAlloc_4287_, sizeof(void*)*10 + 1, v_numEq0Updated_4269_);
v___x_4286_ = v_reuseFailAlloc_4287_;
goto v_reusejp_4285_;
}
v_reusejp_4285_:
{
return v___x_4286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(lean_object* v_____do__lift_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_){
_start:
{
lean_object* v_toRingState_4304_; lean_object* v___x_4305_; 
v_toRingState_4304_ = lean_ctor_get(v_____do__lift_4291_, 0);
lean_inc_ref(v_toRingState_4304_);
v___x_4305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4305_, 0, v_toRingState_4304_);
return v___x_4305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0___boxed(lean_object* v_____do__lift_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_){
_start:
{
lean_object* v_res_4319_; 
v_res_4319_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_____do__lift_4306_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_, v___y_4316_, v___y_4317_);
lean_dec(v___y_4317_);
lean_dec_ref(v___y_4316_);
lean_dec(v___y_4315_);
lean_dec_ref(v___y_4314_);
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
lean_dec(v___y_4311_);
lean_dec_ref(v___y_4310_);
lean_dec(v___y_4309_);
lean_dec(v___y_4308_);
lean_dec_ref(v___y_4307_);
lean_dec_ref(v_____do__lift_4306_);
return v_res_4319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(lean_object* v___x_4320_, lean_object* v_a_4321_, lean_object* v_as_4322_, size_t v_i_4323_, size_t v_stop_4324_, lean_object* v_b_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_){
_start:
{
uint8_t v___x_4334_; 
v___x_4334_ = lean_usize_dec_eq(v_i_4323_, v_stop_4324_);
if (v___x_4334_ == 0)
{
lean_object* v___x_4335_; lean_object* v___x_4336_; 
v___x_4335_ = lean_array_uget_borrowed(v_as_4322_, v_i_4323_);
lean_inc(v___x_4335_);
lean_inc_ref(v_a_4321_);
lean_inc_ref(v___x_4320_);
v___x_4336_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v___x_4320_, v_a_4321_, v___x_4335_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_, v___y_4330_, v___y_4331_, v___y_4332_);
if (lean_ptr_tag(v___x_4336_) == 0)
{
lean_object* v_a_4337_; size_t v___x_4338_; size_t v___x_4339_; 
v_a_4337_ = lean_ctor_get(v___x_4336_, 0);
lean_inc(v_a_4337_);
lean_dec_ref_known(v___x_4336_, 1);
v___x_4338_ = ((size_t)1ULL);
v___x_4339_ = lean_usize_add(v_i_4323_, v___x_4338_);
v_i_4323_ = v___x_4339_;
v_b_4325_ = v_a_4337_;
goto _start;
}
else
{
lean_dec_ref(v_a_4321_);
lean_dec_ref(v___x_4320_);
return v___x_4336_;
}
}
else
{
lean_object* v___x_4341_; 
lean_dec_ref(v_a_4321_);
lean_dec_ref(v___x_4320_);
v___x_4341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4341_, 0, v_b_4325_);
return v___x_4341_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg___boxed(lean_object* v___x_4342_, lean_object* v_a_4343_, lean_object* v_as_4344_, lean_object* v_i_4345_, lean_object* v_stop_4346_, lean_object* v_b_4347_, lean_object* v___y_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_){
_start:
{
size_t v_i_boxed_4356_; size_t v_stop_boxed_4357_; lean_object* v_res_4358_; 
v_i_boxed_4356_ = lean_unbox_usize(v_i_4345_);
lean_dec(v_i_4345_);
v_stop_boxed_4357_ = lean_unbox_usize(v_stop_4346_);
lean_dec(v_stop_4346_);
v_res_4358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4342_, v_a_4343_, v_as_4344_, v_i_boxed_4356_, v_stop_boxed_4357_, v_b_4347_, v___y_4348_, v___y_4349_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_, v___y_4354_);
lean_dec(v___y_4354_);
lean_dec_ref(v___y_4353_);
lean_dec(v___y_4352_);
lean_dec_ref(v___y_4351_);
lean_dec(v___y_4350_);
lean_dec_ref(v___y_4349_);
lean_dec(v___y_4348_);
lean_dec_ref(v_as_4344_);
return v_res_4358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(lean_object* v___x_4359_, lean_object* v_a_4360_, lean_object* v_x_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_){
_start:
{
if (lean_ptr_tag(v_x_4361_) == 0)
{
lean_object* v_cs_4374_; lean_object* v___x_4376_; uint8_t v_isShared_4377_; uint8_t v_isSharedCheck_4388_; 
v_cs_4374_ = lean_ctor_get(v_x_4361_, 0);
v_isSharedCheck_4388_ = !lean_is_exclusive(v_x_4361_);
if (v_isSharedCheck_4388_ == 0)
{
v___x_4376_ = v_x_4361_;
v_isShared_4377_ = v_isSharedCheck_4388_;
goto v_resetjp_4375_;
}
else
{
lean_inc(v_cs_4374_);
lean_dec(v_x_4361_);
v___x_4376_ = lean_box(0);
v_isShared_4377_ = v_isSharedCheck_4388_;
goto v_resetjp_4375_;
}
v_resetjp_4375_:
{
lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4378_ = lean_unsigned_to_nat(0u);
v___x_4379_ = lean_array_get_size(v_cs_4374_);
v___x_4380_ = lean_box(0);
v___x_4381_ = lean_nat_dec_lt(v___x_4378_, v___x_4379_);
if (v___x_4381_ == 0)
{
lean_object* v___x_4383_; 
lean_dec_ref(v_cs_4374_);
lean_dec_ref(v_a_4360_);
lean_dec_ref(v___x_4359_);
if (v_isShared_4377_ == 0)
{
lean_ctor_set(v___x_4376_, 0, v___x_4380_);
v___x_4383_ = v___x_4376_;
goto v_reusejp_4382_;
}
else
{
lean_object* v_reuseFailAlloc_4384_; 
v_reuseFailAlloc_4384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4384_, 0, v___x_4380_);
v___x_4383_ = v_reuseFailAlloc_4384_;
goto v_reusejp_4382_;
}
v_reusejp_4382_:
{
return v___x_4383_;
}
}
else
{
size_t v___x_4385_; size_t v___x_4386_; lean_object* v___x_4387_; 
lean_del_object(v___x_4376_);
v___x_4385_ = ((size_t)0ULL);
v___x_4386_ = lean_usize_of_nat(v___x_4379_);
v___x_4387_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_4359_, v_a_4360_, v_cs_4374_, v___x_4385_, v___x_4386_, v___x_4380_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_);
lean_dec_ref(v_cs_4374_);
return v___x_4387_;
}
}
}
else
{
lean_object* v_vs_4389_; lean_object* v___x_4391_; uint8_t v_isShared_4392_; uint8_t v_isSharedCheck_4403_; 
v_vs_4389_ = lean_ctor_get(v_x_4361_, 0);
v_isSharedCheck_4403_ = !lean_is_exclusive(v_x_4361_);
if (v_isSharedCheck_4403_ == 0)
{
v___x_4391_ = v_x_4361_;
v_isShared_4392_ = v_isSharedCheck_4403_;
goto v_resetjp_4390_;
}
else
{
lean_inc(v_vs_4389_);
lean_dec(v_x_4361_);
v___x_4391_ = lean_box(0);
v_isShared_4392_ = v_isSharedCheck_4403_;
goto v_resetjp_4390_;
}
v_resetjp_4390_:
{
lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; uint8_t v___x_4396_; 
v___x_4393_ = lean_unsigned_to_nat(0u);
v___x_4394_ = lean_array_get_size(v_vs_4389_);
v___x_4395_ = lean_box(0);
v___x_4396_ = lean_nat_dec_lt(v___x_4393_, v___x_4394_);
if (v___x_4396_ == 0)
{
lean_object* v___x_4398_; 
lean_dec_ref(v_vs_4389_);
lean_dec_ref(v_a_4360_);
lean_dec_ref(v___x_4359_);
if (v_isShared_4392_ == 0)
{
lean_ctor_set_tag(v___x_4391_, 0);
lean_ctor_set(v___x_4391_, 0, v___x_4395_);
v___x_4398_ = v___x_4391_;
goto v_reusejp_4397_;
}
else
{
lean_object* v_reuseFailAlloc_4399_; 
v_reuseFailAlloc_4399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4399_, 0, v___x_4395_);
v___x_4398_ = v_reuseFailAlloc_4399_;
goto v_reusejp_4397_;
}
v_reusejp_4397_:
{
return v___x_4398_;
}
}
else
{
size_t v___x_4400_; size_t v___x_4401_; lean_object* v___x_4402_; 
lean_del_object(v___x_4391_);
v___x_4400_ = ((size_t)0ULL);
v___x_4401_ = lean_usize_of_nat(v___x_4394_);
v___x_4402_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4359_, v_a_4360_, v_vs_4389_, v___x_4400_, v___x_4401_, v___x_4395_, v___y_4363_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_);
lean_dec_ref(v_vs_4389_);
return v___x_4402_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(lean_object* v___x_4404_, lean_object* v_a_4405_, lean_object* v_as_4406_, size_t v_i_4407_, size_t v_stop_4408_, lean_object* v_b_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_){
_start:
{
uint8_t v___x_4422_; 
v___x_4422_ = lean_usize_dec_eq(v_i_4407_, v_stop_4408_);
if (v___x_4422_ == 0)
{
lean_object* v___x_4423_; lean_object* v___x_4424_; 
v___x_4423_ = lean_array_uget_borrowed(v_as_4406_, v_i_4407_);
lean_inc(v___x_4423_);
lean_inc_ref(v_a_4405_);
lean_inc_ref(v___x_4404_);
v___x_4424_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_4404_, v_a_4405_, v___x_4423_, v___y_4410_, v___y_4411_, v___y_4412_, v___y_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_, v___y_4418_, v___y_4419_, v___y_4420_);
if (lean_ptr_tag(v___x_4424_) == 0)
{
lean_object* v_a_4425_; size_t v___x_4426_; size_t v___x_4427_; 
v_a_4425_ = lean_ctor_get(v___x_4424_, 0);
lean_inc(v_a_4425_);
lean_dec_ref_known(v___x_4424_, 1);
v___x_4426_ = ((size_t)1ULL);
v___x_4427_ = lean_usize_add(v_i_4407_, v___x_4426_);
v_i_4407_ = v___x_4427_;
v_b_4409_ = v_a_4425_;
goto _start;
}
else
{
lean_dec_ref(v_a_4405_);
lean_dec_ref(v___x_4404_);
return v___x_4424_;
}
}
else
{
lean_object* v___x_4429_; 
lean_dec_ref(v_a_4405_);
lean_dec_ref(v___x_4404_);
v___x_4429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4429_, 0, v_b_4409_);
return v___x_4429_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15___boxed(lean_object** _args){
lean_object* v___x_4430_ = _args[0];
lean_object* v_a_4431_ = _args[1];
lean_object* v_as_4432_ = _args[2];
lean_object* v_i_4433_ = _args[3];
lean_object* v_stop_4434_ = _args[4];
lean_object* v_b_4435_ = _args[5];
lean_object* v___y_4436_ = _args[6];
lean_object* v___y_4437_ = _args[7];
lean_object* v___y_4438_ = _args[8];
lean_object* v___y_4439_ = _args[9];
lean_object* v___y_4440_ = _args[10];
lean_object* v___y_4441_ = _args[11];
lean_object* v___y_4442_ = _args[12];
lean_object* v___y_4443_ = _args[13];
lean_object* v___y_4444_ = _args[14];
lean_object* v___y_4445_ = _args[15];
lean_object* v___y_4446_ = _args[16];
lean_object* v___y_4447_ = _args[17];
_start:
{
size_t v_i_boxed_4448_; size_t v_stop_boxed_4449_; lean_object* v_res_4450_; 
v_i_boxed_4448_ = lean_unbox_usize(v_i_4433_);
lean_dec(v_i_4433_);
v_stop_boxed_4449_ = lean_unbox_usize(v_stop_4434_);
lean_dec(v_stop_4434_);
v_res_4450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_4430_, v_a_4431_, v_as_4432_, v_i_boxed_4448_, v_stop_boxed_4449_, v_b_4435_, v___y_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
lean_dec(v___y_4442_);
lean_dec_ref(v___y_4441_);
lean_dec(v___y_4440_);
lean_dec_ref(v___y_4439_);
lean_dec(v___y_4438_);
lean_dec(v___y_4437_);
lean_dec_ref(v___y_4436_);
lean_dec_ref(v_as_4432_);
return v_res_4450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14___boxed(lean_object* v___x_4451_, lean_object* v_a_4452_, lean_object* v_x_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_, lean_object* v___y_4458_, lean_object* v___y_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_4451_, v_a_4452_, v_x_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_);
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
lean_dec(v___y_4460_);
lean_dec_ref(v___y_4459_);
lean_dec(v___y_4458_);
lean_dec_ref(v___y_4457_);
lean_dec(v___y_4456_);
lean_dec(v___y_4455_);
lean_dec_ref(v___y_4454_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(lean_object* v___x_4467_, lean_object* v_a_4468_, lean_object* v_x_4469_, size_t v_x_4470_, size_t v_x_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_){
_start:
{
if (lean_ptr_tag(v_x_4469_) == 0)
{
lean_object* v_cs_4484_; lean_object* v___x_4485_; size_t v___x_4486_; lean_object* v_j_4487_; lean_object* v___x_4488_; size_t v___x_4489_; size_t v___x_4490_; size_t v___x_4491_; size_t v___x_4492_; size_t v___x_4493_; size_t v___x_4494_; lean_object* v___x_4495_; 
v_cs_4484_ = lean_ctor_get(v_x_4469_, 0);
lean_inc_ref(v_cs_4484_);
lean_dec_ref_known(v_x_4469_, 1);
v___x_4485_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0);
v___x_4486_ = lean_usize_shift_right(v_x_4470_, v_x_4471_);
v_j_4487_ = lean_usize_to_nat(v___x_4486_);
v___x_4488_ = lean_array_get_borrowed(v___x_4485_, v_cs_4484_, v_j_4487_);
v___x_4489_ = ((size_t)1ULL);
v___x_4490_ = lean_usize_shift_left(v___x_4489_, v_x_4471_);
v___x_4491_ = lean_usize_sub(v___x_4490_, v___x_4489_);
v___x_4492_ = lean_usize_land(v_x_4470_, v___x_4491_);
v___x_4493_ = ((size_t)5ULL);
v___x_4494_ = lean_usize_sub(v_x_4471_, v___x_4493_);
lean_inc(v___x_4488_);
lean_inc_ref(v_a_4468_);
lean_inc_ref(v___x_4467_);
v___x_4495_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_4467_, v_a_4468_, v___x_4488_, v___x_4492_, v___x_4494_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_);
if (lean_ptr_tag(v___x_4495_) == 0)
{
lean_object* v___x_4497_; uint8_t v_isShared_4498_; uint8_t v_isSharedCheck_4510_; 
v_isSharedCheck_4510_ = !lean_is_exclusive(v___x_4495_);
if (v_isSharedCheck_4510_ == 0)
{
lean_object* v_unused_4511_; 
v_unused_4511_ = lean_ctor_get(v___x_4495_, 0);
lean_dec(v_unused_4511_);
v___x_4497_ = v___x_4495_;
v_isShared_4498_ = v_isSharedCheck_4510_;
goto v_resetjp_4496_;
}
else
{
lean_dec(v___x_4495_);
v___x_4497_ = lean_box(0);
v_isShared_4498_ = v_isSharedCheck_4510_;
goto v_resetjp_4496_;
}
v_resetjp_4496_:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; uint8_t v___x_4503_; 
v___x_4499_ = lean_unsigned_to_nat(1u);
v___x_4500_ = lean_nat_add(v_j_4487_, v___x_4499_);
lean_dec(v_j_4487_);
v___x_4501_ = lean_array_get_size(v_cs_4484_);
v___x_4502_ = lean_box(0);
v___x_4503_ = lean_nat_dec_lt(v___x_4500_, v___x_4501_);
if (v___x_4503_ == 0)
{
lean_object* v___x_4505_; 
lean_dec(v___x_4500_);
lean_dec_ref(v_cs_4484_);
lean_dec_ref(v_a_4468_);
lean_dec_ref(v___x_4467_);
if (v_isShared_4498_ == 0)
{
lean_ctor_set(v___x_4497_, 0, v___x_4502_);
v___x_4505_ = v___x_4497_;
goto v_reusejp_4504_;
}
else
{
lean_object* v_reuseFailAlloc_4506_; 
v_reuseFailAlloc_4506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4506_, 0, v___x_4502_);
v___x_4505_ = v_reuseFailAlloc_4506_;
goto v_reusejp_4504_;
}
v_reusejp_4504_:
{
return v___x_4505_;
}
}
else
{
size_t v___x_4507_; size_t v___x_4508_; lean_object* v___x_4509_; 
lean_del_object(v___x_4497_);
v___x_4507_ = lean_usize_of_nat(v___x_4500_);
lean_dec(v___x_4500_);
v___x_4508_ = lean_usize_of_nat(v___x_4501_);
v___x_4509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_4467_, v_a_4468_, v_cs_4484_, v___x_4507_, v___x_4508_, v___x_4502_, v___y_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_);
lean_dec_ref(v_cs_4484_);
return v___x_4509_;
}
}
}
else
{
lean_dec(v_j_4487_);
lean_dec_ref(v_cs_4484_);
lean_dec_ref(v_a_4468_);
lean_dec_ref(v___x_4467_);
return v___x_4495_;
}
}
else
{
lean_object* v_vs_4512_; lean_object* v___x_4514_; uint8_t v_isShared_4515_; uint8_t v_isSharedCheck_4526_; 
v_vs_4512_ = lean_ctor_get(v_x_4469_, 0);
v_isSharedCheck_4526_ = !lean_is_exclusive(v_x_4469_);
if (v_isSharedCheck_4526_ == 0)
{
v___x_4514_ = v_x_4469_;
v_isShared_4515_ = v_isSharedCheck_4526_;
goto v_resetjp_4513_;
}
else
{
lean_inc(v_vs_4512_);
lean_dec(v_x_4469_);
v___x_4514_ = lean_box(0);
v_isShared_4515_ = v_isSharedCheck_4526_;
goto v_resetjp_4513_;
}
v_resetjp_4513_:
{
lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; uint8_t v___x_4519_; 
v___x_4516_ = lean_usize_to_nat(v_x_4470_);
v___x_4517_ = lean_array_get_size(v_vs_4512_);
v___x_4518_ = lean_box(0);
v___x_4519_ = lean_nat_dec_lt(v___x_4516_, v___x_4517_);
if (v___x_4519_ == 0)
{
lean_object* v___x_4521_; 
lean_dec(v___x_4516_);
lean_dec_ref(v_vs_4512_);
lean_dec_ref(v_a_4468_);
lean_dec_ref(v___x_4467_);
if (v_isShared_4515_ == 0)
{
lean_ctor_set_tag(v___x_4514_, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4518_);
v___x_4521_ = v___x_4514_;
goto v_reusejp_4520_;
}
else
{
lean_object* v_reuseFailAlloc_4522_; 
v_reuseFailAlloc_4522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4522_, 0, v___x_4518_);
v___x_4521_ = v_reuseFailAlloc_4522_;
goto v_reusejp_4520_;
}
v_reusejp_4520_:
{
return v___x_4521_;
}
}
else
{
size_t v___x_4523_; size_t v___x_4524_; lean_object* v___x_4525_; 
lean_del_object(v___x_4514_);
v___x_4523_ = lean_usize_of_nat(v___x_4516_);
lean_dec(v___x_4516_);
v___x_4524_ = lean_usize_of_nat(v___x_4517_);
v___x_4525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4467_, v_a_4468_, v_vs_4512_, v___x_4523_, v___x_4524_, v___x_4518_, v___y_4473_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_);
lean_dec_ref(v_vs_4512_);
return v___x_4525_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8___boxed(lean_object** _args){
lean_object* v___x_4527_ = _args[0];
lean_object* v_a_4528_ = _args[1];
lean_object* v_x_4529_ = _args[2];
lean_object* v_x_4530_ = _args[3];
lean_object* v_x_4531_ = _args[4];
lean_object* v___y_4532_ = _args[5];
lean_object* v___y_4533_ = _args[6];
lean_object* v___y_4534_ = _args[7];
lean_object* v___y_4535_ = _args[8];
lean_object* v___y_4536_ = _args[9];
lean_object* v___y_4537_ = _args[10];
lean_object* v___y_4538_ = _args[11];
lean_object* v___y_4539_ = _args[12];
lean_object* v___y_4540_ = _args[13];
lean_object* v___y_4541_ = _args[14];
lean_object* v___y_4542_ = _args[15];
lean_object* v___y_4543_ = _args[16];
_start:
{
size_t v_x_114211__boxed_4544_; size_t v_x_114212__boxed_4545_; lean_object* v_res_4546_; 
v_x_114211__boxed_4544_ = lean_unbox_usize(v_x_4530_);
lean_dec(v_x_4530_);
v_x_114212__boxed_4545_ = lean_unbox_usize(v_x_4531_);
lean_dec(v_x_4531_);
v_res_4546_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_4527_, v_a_4528_, v_x_4529_, v_x_114211__boxed_4544_, v_x_114212__boxed_4545_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
lean_dec(v___y_4542_);
lean_dec_ref(v___y_4541_);
lean_dec(v___y_4540_);
lean_dec_ref(v___y_4539_);
lean_dec(v___y_4538_);
lean_dec_ref(v___y_4537_);
lean_dec(v___y_4536_);
lean_dec_ref(v___y_4535_);
lean_dec(v___y_4534_);
lean_dec(v___y_4533_);
lean_dec_ref(v___y_4532_);
return v_res_4546_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(lean_object* v___x_4547_, lean_object* v_a_4548_, lean_object* v_t_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_){
_start:
{
lean_object* v_root_4562_; lean_object* v_tail_4563_; lean_object* v___x_4564_; 
v_root_4562_ = lean_ctor_get(v_t_4549_, 0);
lean_inc_ref(v_root_4562_);
v_tail_4563_ = lean_ctor_get(v_t_4549_, 1);
lean_inc_ref(v_tail_4563_);
lean_dec_ref(v_t_4549_);
lean_inc_ref(v_a_4548_);
lean_inc_ref(v___x_4547_);
v___x_4564_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_4547_, v_a_4548_, v_root_4562_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_);
if (lean_ptr_tag(v___x_4564_) == 0)
{
lean_object* v___x_4566_; uint8_t v_isShared_4567_; uint8_t v_isSharedCheck_4578_; 
v_isSharedCheck_4578_ = !lean_is_exclusive(v___x_4564_);
if (v_isSharedCheck_4578_ == 0)
{
lean_object* v_unused_4579_; 
v_unused_4579_ = lean_ctor_get(v___x_4564_, 0);
lean_dec(v_unused_4579_);
v___x_4566_ = v___x_4564_;
v_isShared_4567_ = v_isSharedCheck_4578_;
goto v_resetjp_4565_;
}
else
{
lean_dec(v___x_4564_);
v___x_4566_ = lean_box(0);
v_isShared_4567_ = v_isSharedCheck_4578_;
goto v_resetjp_4565_;
}
v_resetjp_4565_:
{
lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; uint8_t v___x_4571_; 
v___x_4568_ = lean_unsigned_to_nat(0u);
v___x_4569_ = lean_array_get_size(v_tail_4563_);
v___x_4570_ = lean_box(0);
v___x_4571_ = lean_nat_dec_lt(v___x_4568_, v___x_4569_);
if (v___x_4571_ == 0)
{
lean_object* v___x_4573_; 
lean_dec_ref(v_tail_4563_);
lean_dec_ref(v_a_4548_);
lean_dec_ref(v___x_4547_);
if (v_isShared_4567_ == 0)
{
lean_ctor_set(v___x_4566_, 0, v___x_4570_);
v___x_4573_ = v___x_4566_;
goto v_reusejp_4572_;
}
else
{
lean_object* v_reuseFailAlloc_4574_; 
v_reuseFailAlloc_4574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4574_, 0, v___x_4570_);
v___x_4573_ = v_reuseFailAlloc_4574_;
goto v_reusejp_4572_;
}
v_reusejp_4572_:
{
return v___x_4573_;
}
}
else
{
size_t v___x_4575_; size_t v___x_4576_; lean_object* v___x_4577_; 
lean_del_object(v___x_4566_);
v___x_4575_ = ((size_t)0ULL);
v___x_4576_ = lean_usize_of_nat(v___x_4569_);
v___x_4577_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4547_, v_a_4548_, v_tail_4563_, v___x_4575_, v___x_4576_, v___x_4570_, v___y_4551_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_);
lean_dec_ref(v_tail_4563_);
return v___x_4577_;
}
}
}
else
{
lean_dec_ref(v_tail_4563_);
lean_dec_ref(v_a_4548_);
lean_dec_ref(v___x_4547_);
return v___x_4564_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10___boxed(lean_object* v___x_4580_, lean_object* v_a_4581_, lean_object* v_t_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_){
_start:
{
lean_object* v_res_4595_; 
v_res_4595_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(v___x_4580_, v_a_4581_, v_t_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
lean_dec(v___y_4593_);
lean_dec_ref(v___y_4592_);
lean_dec(v___y_4591_);
lean_dec_ref(v___y_4590_);
lean_dec(v___y_4589_);
lean_dec_ref(v___y_4588_);
lean_dec(v___y_4587_);
lean_dec_ref(v___y_4586_);
lean_dec(v___y_4585_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
return v_res_4595_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(lean_object* v___x_4596_, lean_object* v_a_4597_, lean_object* v_t_4598_, lean_object* v_start_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_){
_start:
{
lean_object* v___x_4612_; uint8_t v___x_4613_; 
v___x_4612_ = lean_unsigned_to_nat(0u);
v___x_4613_ = lean_nat_dec_eq(v_start_4599_, v___x_4612_);
if (v___x_4613_ == 0)
{
lean_object* v_root_4614_; lean_object* v_tail_4615_; size_t v_shift_4616_; lean_object* v_tailOff_4617_; uint8_t v___x_4618_; 
v_root_4614_ = lean_ctor_get(v_t_4598_, 0);
lean_inc_ref(v_root_4614_);
v_tail_4615_ = lean_ctor_get(v_t_4598_, 1);
lean_inc_ref(v_tail_4615_);
v_shift_4616_ = lean_ctor_get_usize(v_t_4598_, 4);
v_tailOff_4617_ = lean_ctor_get(v_t_4598_, 3);
lean_inc(v_tailOff_4617_);
lean_dec_ref(v_t_4598_);
v___x_4618_ = lean_nat_dec_le(v_tailOff_4617_, v_start_4599_);
if (v___x_4618_ == 0)
{
size_t v___x_4619_; lean_object* v___x_4620_; 
lean_dec(v_tailOff_4617_);
v___x_4619_ = lean_usize_of_nat(v_start_4599_);
lean_inc_ref(v_a_4597_);
lean_inc_ref(v___x_4596_);
v___x_4620_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_4596_, v_a_4597_, v_root_4614_, v___x_4619_, v_shift_4616_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, v___y_4604_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_);
if (lean_ptr_tag(v___x_4620_) == 0)
{
lean_object* v___x_4622_; uint8_t v_isShared_4623_; uint8_t v_isSharedCheck_4633_; 
v_isSharedCheck_4633_ = !lean_is_exclusive(v___x_4620_);
if (v_isSharedCheck_4633_ == 0)
{
lean_object* v_unused_4634_; 
v_unused_4634_ = lean_ctor_get(v___x_4620_, 0);
lean_dec(v_unused_4634_);
v___x_4622_ = v___x_4620_;
v_isShared_4623_ = v_isSharedCheck_4633_;
goto v_resetjp_4621_;
}
else
{
lean_dec(v___x_4620_);
v___x_4622_ = lean_box(0);
v_isShared_4623_ = v_isSharedCheck_4633_;
goto v_resetjp_4621_;
}
v_resetjp_4621_:
{
lean_object* v___x_4624_; lean_object* v___x_4625_; uint8_t v___x_4626_; 
v___x_4624_ = lean_array_get_size(v_tail_4615_);
v___x_4625_ = lean_box(0);
v___x_4626_ = lean_nat_dec_lt(v___x_4612_, v___x_4624_);
if (v___x_4626_ == 0)
{
lean_object* v___x_4628_; 
lean_dec_ref(v_tail_4615_);
lean_dec_ref(v_a_4597_);
lean_dec_ref(v___x_4596_);
if (v_isShared_4623_ == 0)
{
lean_ctor_set(v___x_4622_, 0, v___x_4625_);
v___x_4628_ = v___x_4622_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4629_; 
v_reuseFailAlloc_4629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4629_, 0, v___x_4625_);
v___x_4628_ = v_reuseFailAlloc_4629_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
return v___x_4628_;
}
}
else
{
size_t v___x_4630_; size_t v___x_4631_; lean_object* v___x_4632_; 
lean_del_object(v___x_4622_);
v___x_4630_ = ((size_t)0ULL);
v___x_4631_ = lean_usize_of_nat(v___x_4624_);
v___x_4632_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4596_, v_a_4597_, v_tail_4615_, v___x_4630_, v___x_4631_, v___x_4625_, v___y_4601_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_);
lean_dec_ref(v_tail_4615_);
return v___x_4632_;
}
}
}
else
{
lean_dec_ref(v_tail_4615_);
lean_dec_ref(v_a_4597_);
lean_dec_ref(v___x_4596_);
return v___x_4620_;
}
}
else
{
lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; uint8_t v___x_4638_; 
lean_dec_ref(v_root_4614_);
v___x_4635_ = lean_nat_sub(v_start_4599_, v_tailOff_4617_);
lean_dec(v_tailOff_4617_);
v___x_4636_ = lean_array_get_size(v_tail_4615_);
v___x_4637_ = lean_box(0);
v___x_4638_ = lean_nat_dec_lt(v___x_4635_, v___x_4636_);
if (v___x_4638_ == 0)
{
lean_object* v___x_4639_; 
lean_dec(v___x_4635_);
lean_dec_ref(v_tail_4615_);
lean_dec_ref(v_a_4597_);
lean_dec_ref(v___x_4596_);
v___x_4639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4639_, 0, v___x_4637_);
return v___x_4639_;
}
else
{
size_t v___x_4640_; size_t v___x_4641_; lean_object* v___x_4642_; 
v___x_4640_ = lean_usize_of_nat(v___x_4635_);
lean_dec(v___x_4635_);
v___x_4641_ = lean_usize_of_nat(v___x_4636_);
v___x_4642_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4596_, v_a_4597_, v_tail_4615_, v___x_4640_, v___x_4641_, v___x_4637_, v___y_4601_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_);
lean_dec_ref(v_tail_4615_);
return v___x_4642_;
}
}
}
else
{
lean_object* v___x_4643_; 
v___x_4643_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(v___x_4596_, v_a_4597_, v_t_4598_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, v___y_4604_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_);
return v___x_4643_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4___boxed(lean_object* v___x_4644_, lean_object* v_a_4645_, lean_object* v_t_4646_, lean_object* v_start_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_, lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_){
_start:
{
lean_object* v_res_4660_; 
v_res_4660_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(v___x_4644_, v_a_4645_, v_t_4646_, v_start_4647_, v___y_4648_, v___y_4649_, v___y_4650_, v___y_4651_, v___y_4652_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_);
lean_dec(v___y_4658_);
lean_dec_ref(v___y_4657_);
lean_dec(v___y_4656_);
lean_dec_ref(v___y_4655_);
lean_dec(v___y_4654_);
lean_dec_ref(v___y_4653_);
lean_dec(v___y_4652_);
lean_dec_ref(v___y_4651_);
lean_dec(v___y_4650_);
lean_dec(v___y_4649_);
lean_dec_ref(v___y_4648_);
lean_dec(v_start_4647_);
return v_res_4660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1(lean_object* v_e_4661_, lean_object* v_s_4662_){
_start:
{
lean_object* v_toRingState_4663_; lean_object* v_denoteEntries_4664_; lean_object* v_nextId_4665_; lean_object* v_steps_4666_; lean_object* v_queue_4667_; lean_object* v_basis_4668_; lean_object* v_diseqs_4669_; uint8_t v_recheck_4670_; lean_object* v_invSet_4671_; lean_object* v_powIdentityVarCount_4672_; lean_object* v_numEq0_x3f_4673_; uint8_t v_numEq0Updated_4674_; lean_object* v___x_4676_; uint8_t v_isShared_4677_; uint8_t v_isSharedCheck_4696_; 
v_toRingState_4663_ = lean_ctor_get(v_s_4662_, 0);
v_denoteEntries_4664_ = lean_ctor_get(v_s_4662_, 1);
v_nextId_4665_ = lean_ctor_get(v_s_4662_, 2);
v_steps_4666_ = lean_ctor_get(v_s_4662_, 3);
v_queue_4667_ = lean_ctor_get(v_s_4662_, 4);
v_basis_4668_ = lean_ctor_get(v_s_4662_, 5);
v_diseqs_4669_ = lean_ctor_get(v_s_4662_, 6);
v_recheck_4670_ = lean_ctor_get_uint8(v_s_4662_, sizeof(void*)*10);
v_invSet_4671_ = lean_ctor_get(v_s_4662_, 7);
v_powIdentityVarCount_4672_ = lean_ctor_get(v_s_4662_, 8);
v_numEq0_x3f_4673_ = lean_ctor_get(v_s_4662_, 9);
v_numEq0Updated_4674_ = lean_ctor_get_uint8(v_s_4662_, sizeof(void*)*10 + 1);
v_isSharedCheck_4696_ = !lean_is_exclusive(v_s_4662_);
if (v_isSharedCheck_4696_ == 0)
{
v___x_4676_ = v_s_4662_;
v_isShared_4677_ = v_isSharedCheck_4696_;
goto v_resetjp_4675_;
}
else
{
lean_inc(v_numEq0_x3f_4673_);
lean_inc(v_powIdentityVarCount_4672_);
lean_inc(v_invSet_4671_);
lean_inc(v_diseqs_4669_);
lean_inc(v_basis_4668_);
lean_inc(v_queue_4667_);
lean_inc(v_steps_4666_);
lean_inc(v_nextId_4665_);
lean_inc(v_denoteEntries_4664_);
lean_inc(v_toRingState_4663_);
lean_dec(v_s_4662_);
v___x_4676_ = lean_box(0);
v_isShared_4677_ = v_isSharedCheck_4696_;
goto v_resetjp_4675_;
}
v_resetjp_4675_:
{
lean_object* v_vars_4678_; lean_object* v_varMap_4679_; lean_object* v_denote_4680_; lean_object* v_natCastSet_4681_; lean_object* v_natCasts_4682_; uint8_t v_hasIntCast_4683_; lean_object* v___x_4685_; uint8_t v_isShared_4686_; uint8_t v_isSharedCheck_4695_; 
v_vars_4678_ = lean_ctor_get(v_toRingState_4663_, 0);
v_varMap_4679_ = lean_ctor_get(v_toRingState_4663_, 1);
v_denote_4680_ = lean_ctor_get(v_toRingState_4663_, 2);
v_natCastSet_4681_ = lean_ctor_get(v_toRingState_4663_, 3);
v_natCasts_4682_ = lean_ctor_get(v_toRingState_4663_, 4);
v_hasIntCast_4683_ = lean_ctor_get_uint8(v_toRingState_4663_, sizeof(void*)*5);
v_isSharedCheck_4695_ = !lean_is_exclusive(v_toRingState_4663_);
if (v_isSharedCheck_4695_ == 0)
{
v___x_4685_ = v_toRingState_4663_;
v_isShared_4686_ = v_isSharedCheck_4695_;
goto v_resetjp_4684_;
}
else
{
lean_inc(v_natCasts_4682_);
lean_inc(v_natCastSet_4681_);
lean_inc(v_denote_4680_);
lean_inc(v_varMap_4679_);
lean_inc(v_vars_4678_);
lean_dec(v_toRingState_4663_);
v___x_4685_ = lean_box(0);
v_isShared_4686_ = v_isSharedCheck_4695_;
goto v_resetjp_4684_;
}
v_resetjp_4684_:
{
lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4690_; 
v___x_4687_ = lean_box(0);
v___x_4688_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_natCastSet_4681_, v_e_4661_, v___x_4687_);
if (v_isShared_4686_ == 0)
{
lean_ctor_set(v___x_4685_, 3, v___x_4688_);
v___x_4690_ = v___x_4685_;
goto v_reusejp_4689_;
}
else
{
lean_object* v_reuseFailAlloc_4694_; 
v_reuseFailAlloc_4694_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4694_, 0, v_vars_4678_);
lean_ctor_set(v_reuseFailAlloc_4694_, 1, v_varMap_4679_);
lean_ctor_set(v_reuseFailAlloc_4694_, 2, v_denote_4680_);
lean_ctor_set(v_reuseFailAlloc_4694_, 3, v___x_4688_);
lean_ctor_set(v_reuseFailAlloc_4694_, 4, v_natCasts_4682_);
lean_ctor_set_uint8(v_reuseFailAlloc_4694_, sizeof(void*)*5, v_hasIntCast_4683_);
v___x_4690_ = v_reuseFailAlloc_4694_;
goto v_reusejp_4689_;
}
v_reusejp_4689_:
{
lean_object* v___x_4692_; 
if (v_isShared_4677_ == 0)
{
lean_ctor_set(v___x_4676_, 0, v___x_4690_);
v___x_4692_ = v___x_4676_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4693_; 
v_reuseFailAlloc_4693_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4693_, 0, v___x_4690_);
lean_ctor_set(v_reuseFailAlloc_4693_, 1, v_denoteEntries_4664_);
lean_ctor_set(v_reuseFailAlloc_4693_, 2, v_nextId_4665_);
lean_ctor_set(v_reuseFailAlloc_4693_, 3, v_steps_4666_);
lean_ctor_set(v_reuseFailAlloc_4693_, 4, v_queue_4667_);
lean_ctor_set(v_reuseFailAlloc_4693_, 5, v_basis_4668_);
lean_ctor_set(v_reuseFailAlloc_4693_, 6, v_diseqs_4669_);
lean_ctor_set(v_reuseFailAlloc_4693_, 7, v_invSet_4671_);
lean_ctor_set(v_reuseFailAlloc_4693_, 8, v_powIdentityVarCount_4672_);
lean_ctor_set(v_reuseFailAlloc_4693_, 9, v_numEq0_x3f_4673_);
lean_ctor_set_uint8(v_reuseFailAlloc_4693_, sizeof(void*)*10, v_recheck_4670_);
lean_ctor_set_uint8(v_reuseFailAlloc_4693_, sizeof(void*)*10 + 1, v_numEq0Updated_4674_);
v___x_4692_ = v_reuseFailAlloc_4693_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
return v___x_4692_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(lean_object* v_e_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_, lean_object* v___y_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_){
_start:
{
lean_object* v___f_4710_; lean_object* v___f_4711_; lean_object* v___x_4712_; 
lean_inc_ref_n(v_e_4697_, 3);
v___f_4710_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1), 2, 1);
lean_closure_set(v___f_4710_, 0, v_e_4697_);
v___f_4711_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2), 2, 1);
lean_closure_set(v___f_4711_, 0, v_e_4697_);
v___x_4712_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4697_, v___y_4706_);
if (lean_ptr_tag(v___x_4712_) == 0)
{
lean_object* v_a_4713_; lean_object* v___x_4715_; uint8_t v_isShared_4716_; uint8_t v_isSharedCheck_4906_; 
v_a_4713_ = lean_ctor_get(v___x_4712_, 0);
v_isSharedCheck_4906_ = !lean_is_exclusive(v___x_4712_);
if (v_isSharedCheck_4906_ == 0)
{
v___x_4715_ = v___x_4712_;
v_isShared_4716_ = v_isSharedCheck_4906_;
goto v_resetjp_4714_;
}
else
{
lean_inc(v_a_4713_);
lean_dec(v___x_4712_);
v___x_4715_ = lean_box(0);
v_isShared_4716_ = v_isSharedCheck_4906_;
goto v_resetjp_4714_;
}
v_resetjp_4714_:
{
lean_object* v___x_4722_; uint8_t v___x_4723_; 
v___x_4722_ = l_Lean_Expr_cleanupAnnotations(v_a_4713_);
lean_dec(v_a_4713_);
v___x_4723_ = l_Lean_Expr_isApp(v___x_4722_);
if (v___x_4723_ == 0)
{
lean_dec_ref(v___x_4722_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
goto v___jp_4717_;
}
else
{
lean_object* v___x_4724_; uint8_t v___x_4725_; 
v___x_4724_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4722_);
v___x_4725_ = l_Lean_Expr_isApp(v___x_4724_);
if (v___x_4725_ == 0)
{
lean_dec_ref(v___x_4724_);
lean_dec_ref(v___x_4722_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
goto v___jp_4717_;
}
else
{
lean_object* v___x_4726_; uint8_t v___x_4727_; 
v___x_4726_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4724_);
v___x_4727_ = l_Lean_Expr_isApp(v___x_4726_);
if (v___x_4727_ == 0)
{
lean_dec_ref(v___x_4726_);
lean_dec_ref(v___x_4724_);
lean_dec_ref(v___x_4722_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
goto v___jp_4717_;
}
else
{
lean_object* v_arg_4728_; lean_object* v_arg_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; uint8_t v___x_4732_; 
v_arg_4728_ = lean_ctor_get(v___x_4722_, 1);
lean_inc_ref(v_arg_4728_);
lean_dec_ref(v___x_4722_);
v_arg_4729_ = lean_ctor_get(v___x_4724_, 1);
lean_inc_ref(v_arg_4729_);
lean_dec_ref(v___x_4724_);
v___x_4730_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4726_);
lean_dec_ref(v___x_4726_);
v___x_4731_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_4732_ = l_Lean_Expr_isConstOf(v___x_4730_, v___x_4731_);
if (v___x_4732_ == 0)
{
lean_object* v___x_4733_; uint8_t v___x_4734_; 
v___x_4733_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4734_ = l_Lean_Expr_isConstOf(v___x_4730_, v___x_4733_);
lean_dec_ref(v___x_4730_);
if (v___x_4734_ == 0)
{
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v_arg_4728_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
goto v___jp_4717_;
}
else
{
uint8_t v___x_4735_; 
lean_del_object(v___x_4715_);
v___x_4735_ = l_Lean_Meta_Sym_isNatValue(v_arg_4728_);
lean_dec_ref(v_arg_4728_);
if (v___x_4735_ == 0)
{
lean_object* v___x_4736_; 
v___x_4736_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4698_, v___y_4699_, v___y_4707_);
if (lean_ptr_tag(v___x_4736_) == 0)
{
lean_object* v_a_4737_; lean_object* v___x_4738_; lean_object* v_a_4739_; lean_object* v___x_4741_; uint8_t v_isShared_4742_; uint8_t v_isSharedCheck_4808_; 
v_a_4737_ = lean_ctor_get(v___x_4736_, 0);
lean_inc(v_a_4737_);
lean_dec_ref_known(v___x_4736_, 1);
v___x_4738_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4737_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
lean_dec(v_a_4737_);
v_a_4739_ = lean_ctor_get(v___x_4738_, 0);
v_isSharedCheck_4808_ = !lean_is_exclusive(v___x_4738_);
if (v_isSharedCheck_4808_ == 0)
{
v___x_4741_ = v___x_4738_;
v_isShared_4742_ = v_isSharedCheck_4808_;
goto v_resetjp_4740_;
}
else
{
lean_inc(v_a_4739_);
lean_dec(v___x_4738_);
v___x_4741_ = lean_box(0);
v_isShared_4742_ = v_isSharedCheck_4808_;
goto v_resetjp_4740_;
}
v_resetjp_4740_:
{
lean_object* v_natCastSet_4743_; uint8_t v___x_4744_; 
v_natCastSet_4743_ = lean_ctor_get(v_a_4739_, 3);
lean_inc_ref(v_natCastSet_4743_);
lean_dec(v_a_4739_);
v___x_4744_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_natCastSet_4743_, v_e_4697_);
lean_dec_ref(v_natCastSet_4743_);
if (v___x_4744_ == 0)
{
lean_object* v___x_4745_; 
lean_del_object(v___x_4741_);
v___x_4745_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
if (lean_ptr_tag(v___x_4745_) == 0)
{
lean_object* v_a_4746_; lean_object* v___x_4748_; uint8_t v_isShared_4749_; uint8_t v_isSharedCheck_4795_; 
v_a_4746_ = lean_ctor_get(v___x_4745_, 0);
v_isSharedCheck_4795_ = !lean_is_exclusive(v___x_4745_);
if (v_isSharedCheck_4795_ == 0)
{
v___x_4748_ = v___x_4745_;
v_isShared_4749_ = v_isSharedCheck_4795_;
goto v_resetjp_4747_;
}
else
{
lean_inc(v_a_4746_);
lean_dec(v___x_4745_);
v___x_4748_ = lean_box(0);
v_isShared_4749_ = v_isSharedCheck_4795_;
goto v_resetjp_4747_;
}
v_resetjp_4747_:
{
lean_object* v___x_4750_; size_t v___x_4751_; size_t v___x_4752_; uint8_t v___x_4753_; 
v___x_4750_ = l_Lean_Expr_appArg_x21(v_a_4746_);
lean_dec(v_a_4746_);
v___x_4751_ = lean_ptr_addr(v___x_4750_);
lean_dec_ref(v___x_4750_);
v___x_4752_ = lean_ptr_addr(v_arg_4729_);
lean_dec_ref(v_arg_4729_);
v___x_4753_ = lean_usize_dec_eq(v___x_4751_, v___x_4752_);
if (v___x_4753_ == 0)
{
lean_object* v___x_4754_; lean_object* v___x_4756_; 
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v___x_4754_ = lean_box(0);
if (v_isShared_4749_ == 0)
{
lean_ctor_set(v___x_4748_, 0, v___x_4754_);
v___x_4756_ = v___x_4748_;
goto v_reusejp_4755_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v___x_4754_);
v___x_4756_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4755_;
}
v_reusejp_4755_:
{
return v___x_4756_;
}
}
else
{
lean_object* v___x_4758_; 
lean_del_object(v___x_4748_);
v___x_4758_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4710_, v___y_4698_, v___y_4699_);
if (lean_ptr_tag(v___x_4758_) == 0)
{
lean_object* v___x_4759_; 
lean_dec_ref_known(v___x_4758_, 1);
v___x_4759_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4698_, v___y_4699_, v___y_4707_);
if (lean_ptr_tag(v___x_4759_) == 0)
{
lean_object* v_a_4760_; lean_object* v___x_4761_; lean_object* v_a_4762_; uint8_t v_hasIntCast_4763_; 
v_a_4760_ = lean_ctor_get(v___x_4759_, 0);
lean_inc(v_a_4760_);
lean_dec_ref_known(v___x_4759_, 1);
v___x_4761_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4760_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
lean_dec(v_a_4760_);
v_a_4762_ = lean_ctor_get(v___x_4761_, 0);
lean_inc(v_a_4762_);
lean_dec_ref(v___x_4761_);
v_hasIntCast_4763_ = lean_ctor_get_uint8(v_a_4762_, sizeof(void*)*5);
lean_dec(v_a_4762_);
if (v_hasIntCast_4763_ == 0)
{
lean_object* v___x_4764_; 
lean_dec_ref(v_e_4697_);
v___x_4764_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4711_, v___y_4698_, v___y_4699_);
return v___x_4764_;
}
else
{
lean_object* v___x_4765_; 
lean_dec_ref(v___f_4711_);
v___x_4765_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
if (lean_ptr_tag(v___x_4765_) == 0)
{
lean_object* v_a_4766_; lean_object* v_toRing_4767_; lean_object* v___x_4768_; 
v_a_4766_ = lean_ctor_get(v___x_4765_, 0);
lean_inc(v_a_4766_);
lean_dec_ref_known(v___x_4765_, 1);
v_toRing_4767_ = lean_ctor_get(v_a_4766_, 0);
lean_inc_ref(v_toRing_4767_);
lean_dec(v_a_4766_);
v___x_4768_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
if (lean_ptr_tag(v___x_4768_) == 0)
{
lean_object* v_a_4769_; lean_object* v___x_4770_; 
v_a_4769_ = lean_ctor_get(v___x_4768_, 0);
lean_inc(v_a_4769_);
lean_dec_ref_known(v___x_4768_, 1);
v___x_4770_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_toRing_4767_, v_a_4769_, v_e_4697_, v___y_4699_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
return v___x_4770_;
}
else
{
lean_object* v_a_4771_; lean_object* v___x_4773_; uint8_t v_isShared_4774_; uint8_t v_isSharedCheck_4778_; 
lean_dec_ref(v_toRing_4767_);
lean_dec_ref(v_e_4697_);
v_a_4771_ = lean_ctor_get(v___x_4768_, 0);
v_isSharedCheck_4778_ = !lean_is_exclusive(v___x_4768_);
if (v_isSharedCheck_4778_ == 0)
{
v___x_4773_ = v___x_4768_;
v_isShared_4774_ = v_isSharedCheck_4778_;
goto v_resetjp_4772_;
}
else
{
lean_inc(v_a_4771_);
lean_dec(v___x_4768_);
v___x_4773_ = lean_box(0);
v_isShared_4774_ = v_isSharedCheck_4778_;
goto v_resetjp_4772_;
}
v_resetjp_4772_:
{
lean_object* v___x_4776_; 
if (v_isShared_4774_ == 0)
{
v___x_4776_ = v___x_4773_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v_a_4771_);
v___x_4776_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
return v___x_4776_;
}
}
}
}
else
{
lean_object* v_a_4779_; lean_object* v___x_4781_; uint8_t v_isShared_4782_; uint8_t v_isSharedCheck_4786_; 
lean_dec_ref(v_e_4697_);
v_a_4779_ = lean_ctor_get(v___x_4765_, 0);
v_isSharedCheck_4786_ = !lean_is_exclusive(v___x_4765_);
if (v_isSharedCheck_4786_ == 0)
{
v___x_4781_ = v___x_4765_;
v_isShared_4782_ = v_isSharedCheck_4786_;
goto v_resetjp_4780_;
}
else
{
lean_inc(v_a_4779_);
lean_dec(v___x_4765_);
v___x_4781_ = lean_box(0);
v_isShared_4782_ = v_isSharedCheck_4786_;
goto v_resetjp_4780_;
}
v_resetjp_4780_:
{
lean_object* v___x_4784_; 
if (v_isShared_4782_ == 0)
{
v___x_4784_ = v___x_4781_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4785_; 
v_reuseFailAlloc_4785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4785_, 0, v_a_4779_);
v___x_4784_ = v_reuseFailAlloc_4785_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
return v___x_4784_;
}
}
}
}
}
else
{
lean_object* v_a_4787_; lean_object* v___x_4789_; uint8_t v_isShared_4790_; uint8_t v_isSharedCheck_4794_; 
lean_dec_ref(v___f_4711_);
lean_dec_ref(v_e_4697_);
v_a_4787_ = lean_ctor_get(v___x_4759_, 0);
v_isSharedCheck_4794_ = !lean_is_exclusive(v___x_4759_);
if (v_isSharedCheck_4794_ == 0)
{
v___x_4789_ = v___x_4759_;
v_isShared_4790_ = v_isSharedCheck_4794_;
goto v_resetjp_4788_;
}
else
{
lean_inc(v_a_4787_);
lean_dec(v___x_4759_);
v___x_4789_ = lean_box(0);
v_isShared_4790_ = v_isSharedCheck_4794_;
goto v_resetjp_4788_;
}
v_resetjp_4788_:
{
lean_object* v___x_4792_; 
if (v_isShared_4790_ == 0)
{
v___x_4792_ = v___x_4789_;
goto v_reusejp_4791_;
}
else
{
lean_object* v_reuseFailAlloc_4793_; 
v_reuseFailAlloc_4793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4793_, 0, v_a_4787_);
v___x_4792_ = v_reuseFailAlloc_4793_;
goto v_reusejp_4791_;
}
v_reusejp_4791_:
{
return v___x_4792_;
}
}
}
}
else
{
lean_dec_ref(v___f_4711_);
lean_dec_ref(v_e_4697_);
return v___x_4758_;
}
}
}
}
else
{
lean_object* v_a_4796_; lean_object* v___x_4798_; uint8_t v_isShared_4799_; uint8_t v_isSharedCheck_4803_; 
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v_a_4796_ = lean_ctor_get(v___x_4745_, 0);
v_isSharedCheck_4803_ = !lean_is_exclusive(v___x_4745_);
if (v_isSharedCheck_4803_ == 0)
{
v___x_4798_ = v___x_4745_;
v_isShared_4799_ = v_isSharedCheck_4803_;
goto v_resetjp_4797_;
}
else
{
lean_inc(v_a_4796_);
lean_dec(v___x_4745_);
v___x_4798_ = lean_box(0);
v_isShared_4799_ = v_isSharedCheck_4803_;
goto v_resetjp_4797_;
}
v_resetjp_4797_:
{
lean_object* v___x_4801_; 
if (v_isShared_4799_ == 0)
{
v___x_4801_ = v___x_4798_;
goto v_reusejp_4800_;
}
else
{
lean_object* v_reuseFailAlloc_4802_; 
v_reuseFailAlloc_4802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4802_, 0, v_a_4796_);
v___x_4801_ = v_reuseFailAlloc_4802_;
goto v_reusejp_4800_;
}
v_reusejp_4800_:
{
return v___x_4801_;
}
}
}
}
else
{
lean_object* v___x_4804_; lean_object* v___x_4806_; 
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v___x_4804_ = lean_box(0);
if (v_isShared_4742_ == 0)
{
lean_ctor_set(v___x_4741_, 0, v___x_4804_);
v___x_4806_ = v___x_4741_;
goto v_reusejp_4805_;
}
else
{
lean_object* v_reuseFailAlloc_4807_; 
v_reuseFailAlloc_4807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4807_, 0, v___x_4804_);
v___x_4806_ = v_reuseFailAlloc_4807_;
goto v_reusejp_4805_;
}
v_reusejp_4805_:
{
return v___x_4806_;
}
}
}
}
else
{
lean_object* v_a_4809_; lean_object* v___x_4811_; uint8_t v_isShared_4812_; uint8_t v_isSharedCheck_4816_; 
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v_a_4809_ = lean_ctor_get(v___x_4736_, 0);
v_isSharedCheck_4816_ = !lean_is_exclusive(v___x_4736_);
if (v_isSharedCheck_4816_ == 0)
{
v___x_4811_ = v___x_4736_;
v_isShared_4812_ = v_isSharedCheck_4816_;
goto v_resetjp_4810_;
}
else
{
lean_inc(v_a_4809_);
lean_dec(v___x_4736_);
v___x_4811_ = lean_box(0);
v_isShared_4812_ = v_isSharedCheck_4816_;
goto v_resetjp_4810_;
}
v_resetjp_4810_:
{
lean_object* v___x_4814_; 
if (v_isShared_4812_ == 0)
{
v___x_4814_ = v___x_4811_;
goto v_reusejp_4813_;
}
else
{
lean_object* v_reuseFailAlloc_4815_; 
v_reuseFailAlloc_4815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4815_, 0, v_a_4809_);
v___x_4814_ = v_reuseFailAlloc_4815_;
goto v_reusejp_4813_;
}
v_reusejp_4813_:
{
return v___x_4814_;
}
}
}
}
else
{
lean_object* v___x_4817_; lean_object* v___x_4818_; 
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v___x_4817_ = lean_box(0);
v___x_4818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4818_, 0, v___x_4817_);
return v___x_4818_;
}
}
}
else
{
lean_object* v___x_4819_; lean_object* v___f_4820_; lean_object* v___x_4821_; 
lean_dec_ref(v___x_4730_);
lean_del_object(v___x_4715_);
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v___x_4819_ = lean_box(v___x_4732_);
v___f_4820_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed), 2, 1);
lean_closure_set(v___f_4820_, 0, v___x_4819_);
v___x_4821_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4698_, v___y_4699_, v___y_4707_);
if (lean_ptr_tag(v___x_4821_) == 0)
{
lean_object* v_a_4822_; lean_object* v___x_4823_; lean_object* v_a_4824_; lean_object* v___x_4826_; uint8_t v_isShared_4827_; uint8_t v_isSharedCheck_4897_; 
v_a_4822_ = lean_ctor_get(v___x_4821_, 0);
lean_inc(v_a_4822_);
lean_dec_ref_known(v___x_4821_, 1);
v___x_4823_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4822_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
lean_dec(v_a_4822_);
v_a_4824_ = lean_ctor_get(v___x_4823_, 0);
v_isSharedCheck_4897_ = !lean_is_exclusive(v___x_4823_);
if (v_isSharedCheck_4897_ == 0)
{
v___x_4826_ = v___x_4823_;
v_isShared_4827_ = v_isSharedCheck_4897_;
goto v_resetjp_4825_;
}
else
{
lean_inc(v_a_4824_);
lean_dec(v___x_4823_);
v___x_4826_ = lean_box(0);
v_isShared_4827_ = v_isSharedCheck_4897_;
goto v_resetjp_4825_;
}
v_resetjp_4825_:
{
uint8_t v_hasIntCast_4828_; 
v_hasIntCast_4828_ = lean_ctor_get_uint8(v_a_4824_, sizeof(void*)*5);
lean_dec(v_a_4824_);
if (v_hasIntCast_4828_ == 0)
{
lean_object* v___x_4829_; 
v___x_4829_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_4728_);
lean_dec_ref(v_arg_4728_);
if (!lean_is_scalar(v___x_4829_))
{
lean_object* v___x_4889_; lean_object* v___x_4891_; 
lean_dec_ref_known(v___x_4829_, 1);
lean_dec_ref(v___f_4820_);
lean_dec_ref(v_arg_4729_);
v___x_4889_ = lean_box(0);
if (v_isShared_4827_ == 0)
{
lean_ctor_set(v___x_4826_, 0, v___x_4889_);
v___x_4891_ = v___x_4826_;
goto v_reusejp_4890_;
}
else
{
lean_object* v_reuseFailAlloc_4892_; 
v_reuseFailAlloc_4892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4892_, 0, v___x_4889_);
v___x_4891_ = v_reuseFailAlloc_4892_;
goto v_reusejp_4890_;
}
v_reusejp_4890_:
{
return v___x_4891_;
}
}
else
{
lean_object* v___x_4830_; 
lean_del_object(v___x_4826_);
v___x_4830_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
if (lean_ptr_tag(v___x_4830_) == 0)
{
lean_object* v_a_4831_; lean_object* v___x_4833_; uint8_t v_isShared_4834_; uint8_t v_isSharedCheck_4880_; 
v_a_4831_ = lean_ctor_get(v___x_4830_, 0);
v_isSharedCheck_4880_ = !lean_is_exclusive(v___x_4830_);
if (v_isSharedCheck_4880_ == 0)
{
v___x_4833_ = v___x_4830_;
v_isShared_4834_ = v_isSharedCheck_4880_;
goto v_resetjp_4832_;
}
else
{
lean_inc(v_a_4831_);
lean_dec(v___x_4830_);
v___x_4833_ = lean_box(0);
v_isShared_4834_ = v_isSharedCheck_4880_;
goto v_resetjp_4832_;
}
v_resetjp_4832_:
{
lean_object* v___x_4835_; size_t v___x_4836_; size_t v___x_4837_; uint8_t v___x_4838_; 
v___x_4835_ = l_Lean_Expr_appArg_x21(v_a_4831_);
lean_dec(v_a_4831_);
v___x_4836_ = lean_ptr_addr(v___x_4835_);
lean_dec_ref(v___x_4835_);
v___x_4837_ = lean_ptr_addr(v_arg_4729_);
lean_dec_ref(v_arg_4729_);
v___x_4838_ = lean_usize_dec_eq(v___x_4836_, v___x_4837_);
if (v___x_4838_ == 0)
{
lean_object* v___x_4839_; lean_object* v___x_4841_; 
lean_dec_ref(v___f_4820_);
v___x_4839_ = lean_box(0);
if (v_isShared_4834_ == 0)
{
lean_ctor_set(v___x_4833_, 0, v___x_4839_);
v___x_4841_ = v___x_4833_;
goto v_reusejp_4840_;
}
else
{
lean_object* v_reuseFailAlloc_4842_; 
v_reuseFailAlloc_4842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4842_, 0, v___x_4839_);
v___x_4841_ = v_reuseFailAlloc_4842_;
goto v_reusejp_4840_;
}
v_reusejp_4840_:
{
return v___x_4841_;
}
}
else
{
lean_object* v___x_4843_; 
lean_del_object(v___x_4833_);
v___x_4843_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4698_, v___y_4699_, v___y_4707_);
if (lean_ptr_tag(v___x_4843_) == 0)
{
lean_object* v_a_4844_; lean_object* v___x_4845_; lean_object* v_a_4846_; lean_object* v_natCasts_4847_; lean_object* v___x_4848_; 
v_a_4844_ = lean_ctor_get(v___x_4843_, 0);
lean_inc(v_a_4844_);
lean_dec_ref_known(v___x_4843_, 1);
v___x_4845_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4844_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
lean_dec(v_a_4844_);
v_a_4846_ = lean_ctor_get(v___x_4845_, 0);
lean_inc(v_a_4846_);
lean_dec_ref(v___x_4845_);
v_natCasts_4847_ = lean_ctor_get(v_a_4846_, 4);
lean_inc_ref(v_natCasts_4847_);
lean_dec(v_a_4846_);
v___x_4848_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4820_, v___y_4698_, v___y_4699_);
if (lean_ptr_tag(v___x_4848_) == 0)
{
lean_object* v___x_4849_; 
lean_dec_ref_known(v___x_4848_, 1);
v___x_4849_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
if (lean_ptr_tag(v___x_4849_) == 0)
{
lean_object* v_a_4850_; lean_object* v_toRing_4851_; lean_object* v___x_4852_; 
v_a_4850_ = lean_ctor_get(v___x_4849_, 0);
lean_inc(v_a_4850_);
lean_dec_ref_known(v___x_4849_, 1);
v_toRing_4851_ = lean_ctor_get(v_a_4850_, 0);
lean_inc_ref(v_toRing_4851_);
lean_dec(v_a_4850_);
v___x_4852_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
if (lean_ptr_tag(v___x_4852_) == 0)
{
lean_object* v_a_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; 
v_a_4853_ = lean_ctor_get(v___x_4852_, 0);
lean_inc(v_a_4853_);
lean_dec_ref_known(v___x_4852_, 1);
v___x_4854_ = lean_unsigned_to_nat(0u);
v___x_4855_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(v_toRing_4851_, v_a_4853_, v_natCasts_4847_, v___x_4854_, v___y_4698_, v___y_4699_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
return v___x_4855_;
}
else
{
lean_object* v_a_4856_; lean_object* v___x_4858_; uint8_t v_isShared_4859_; uint8_t v_isSharedCheck_4863_; 
lean_dec_ref(v_toRing_4851_);
lean_dec_ref(v_natCasts_4847_);
v_a_4856_ = lean_ctor_get(v___x_4852_, 0);
v_isSharedCheck_4863_ = !lean_is_exclusive(v___x_4852_);
if (v_isSharedCheck_4863_ == 0)
{
v___x_4858_ = v___x_4852_;
v_isShared_4859_ = v_isSharedCheck_4863_;
goto v_resetjp_4857_;
}
else
{
lean_inc(v_a_4856_);
lean_dec(v___x_4852_);
v___x_4858_ = lean_box(0);
v_isShared_4859_ = v_isSharedCheck_4863_;
goto v_resetjp_4857_;
}
v_resetjp_4857_:
{
lean_object* v___x_4861_; 
if (v_isShared_4859_ == 0)
{
v___x_4861_ = v___x_4858_;
goto v_reusejp_4860_;
}
else
{
lean_object* v_reuseFailAlloc_4862_; 
v_reuseFailAlloc_4862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4862_, 0, v_a_4856_);
v___x_4861_ = v_reuseFailAlloc_4862_;
goto v_reusejp_4860_;
}
v_reusejp_4860_:
{
return v___x_4861_;
}
}
}
}
else
{
lean_object* v_a_4864_; lean_object* v___x_4866_; uint8_t v_isShared_4867_; uint8_t v_isSharedCheck_4871_; 
lean_dec_ref(v_natCasts_4847_);
v_a_4864_ = lean_ctor_get(v___x_4849_, 0);
v_isSharedCheck_4871_ = !lean_is_exclusive(v___x_4849_);
if (v_isSharedCheck_4871_ == 0)
{
v___x_4866_ = v___x_4849_;
v_isShared_4867_ = v_isSharedCheck_4871_;
goto v_resetjp_4865_;
}
else
{
lean_inc(v_a_4864_);
lean_dec(v___x_4849_);
v___x_4866_ = lean_box(0);
v_isShared_4867_ = v_isSharedCheck_4871_;
goto v_resetjp_4865_;
}
v_resetjp_4865_:
{
lean_object* v___x_4869_; 
if (v_isShared_4867_ == 0)
{
v___x_4869_ = v___x_4866_;
goto v_reusejp_4868_;
}
else
{
lean_object* v_reuseFailAlloc_4870_; 
v_reuseFailAlloc_4870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4870_, 0, v_a_4864_);
v___x_4869_ = v_reuseFailAlloc_4870_;
goto v_reusejp_4868_;
}
v_reusejp_4868_:
{
return v___x_4869_;
}
}
}
}
else
{
lean_dec_ref(v_natCasts_4847_);
return v___x_4848_;
}
}
else
{
lean_object* v_a_4872_; lean_object* v___x_4874_; uint8_t v_isShared_4875_; uint8_t v_isSharedCheck_4879_; 
lean_dec_ref(v___f_4820_);
v_a_4872_ = lean_ctor_get(v___x_4843_, 0);
v_isSharedCheck_4879_ = !lean_is_exclusive(v___x_4843_);
if (v_isSharedCheck_4879_ == 0)
{
v___x_4874_ = v___x_4843_;
v_isShared_4875_ = v_isSharedCheck_4879_;
goto v_resetjp_4873_;
}
else
{
lean_inc(v_a_4872_);
lean_dec(v___x_4843_);
v___x_4874_ = lean_box(0);
v_isShared_4875_ = v_isSharedCheck_4879_;
goto v_resetjp_4873_;
}
v_resetjp_4873_:
{
lean_object* v___x_4877_; 
if (v_isShared_4875_ == 0)
{
v___x_4877_ = v___x_4874_;
goto v_reusejp_4876_;
}
else
{
lean_object* v_reuseFailAlloc_4878_; 
v_reuseFailAlloc_4878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4878_, 0, v_a_4872_);
v___x_4877_ = v_reuseFailAlloc_4878_;
goto v_reusejp_4876_;
}
v_reusejp_4876_:
{
return v___x_4877_;
}
}
}
}
}
}
else
{
lean_object* v_a_4881_; lean_object* v___x_4883_; uint8_t v_isShared_4884_; uint8_t v_isSharedCheck_4888_; 
lean_dec_ref(v___f_4820_);
lean_dec_ref(v_arg_4729_);
v_a_4881_ = lean_ctor_get(v___x_4830_, 0);
v_isSharedCheck_4888_ = !lean_is_exclusive(v___x_4830_);
if (v_isSharedCheck_4888_ == 0)
{
v___x_4883_ = v___x_4830_;
v_isShared_4884_ = v_isSharedCheck_4888_;
goto v_resetjp_4882_;
}
else
{
lean_inc(v_a_4881_);
lean_dec(v___x_4830_);
v___x_4883_ = lean_box(0);
v_isShared_4884_ = v_isSharedCheck_4888_;
goto v_resetjp_4882_;
}
v_resetjp_4882_:
{
lean_object* v___x_4886_; 
if (v_isShared_4884_ == 0)
{
v___x_4886_ = v___x_4883_;
goto v_reusejp_4885_;
}
else
{
lean_object* v_reuseFailAlloc_4887_; 
v_reuseFailAlloc_4887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4887_, 0, v_a_4881_);
v___x_4886_ = v_reuseFailAlloc_4887_;
goto v_reusejp_4885_;
}
v_reusejp_4885_:
{
return v___x_4886_;
}
}
}
}
}
else
{
lean_object* v___x_4893_; lean_object* v___x_4895_; 
lean_dec_ref(v___f_4820_);
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v_arg_4728_);
v___x_4893_ = lean_box(0);
if (v_isShared_4827_ == 0)
{
lean_ctor_set(v___x_4826_, 0, v___x_4893_);
v___x_4895_ = v___x_4826_;
goto v_reusejp_4894_;
}
else
{
lean_object* v_reuseFailAlloc_4896_; 
v_reuseFailAlloc_4896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4896_, 0, v___x_4893_);
v___x_4895_ = v_reuseFailAlloc_4896_;
goto v_reusejp_4894_;
}
v_reusejp_4894_:
{
return v___x_4895_;
}
}
}
}
else
{
lean_object* v_a_4898_; lean_object* v___x_4900_; uint8_t v_isShared_4901_; uint8_t v_isSharedCheck_4905_; 
lean_dec_ref(v___f_4820_);
lean_dec_ref(v_arg_4729_);
lean_dec_ref(v_arg_4728_);
v_a_4898_ = lean_ctor_get(v___x_4821_, 0);
v_isSharedCheck_4905_ = !lean_is_exclusive(v___x_4821_);
if (v_isSharedCheck_4905_ == 0)
{
v___x_4900_ = v___x_4821_;
v_isShared_4901_ = v_isSharedCheck_4905_;
goto v_resetjp_4899_;
}
else
{
lean_inc(v_a_4898_);
lean_dec(v___x_4821_);
v___x_4900_ = lean_box(0);
v_isShared_4901_ = v_isSharedCheck_4905_;
goto v_resetjp_4899_;
}
v_resetjp_4899_:
{
lean_object* v___x_4903_; 
if (v_isShared_4901_ == 0)
{
v___x_4903_ = v___x_4900_;
goto v_reusejp_4902_;
}
else
{
lean_object* v_reuseFailAlloc_4904_; 
v_reuseFailAlloc_4904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4904_, 0, v_a_4898_);
v___x_4903_ = v_reuseFailAlloc_4904_;
goto v_reusejp_4902_;
}
v_reusejp_4902_:
{
return v___x_4903_;
}
}
}
}
}
}
}
v___jp_4717_:
{
lean_object* v___x_4718_; lean_object* v___x_4720_; 
v___x_4718_ = lean_box(0);
if (v_isShared_4716_ == 0)
{
lean_ctor_set(v___x_4715_, 0, v___x_4718_);
v___x_4720_ = v___x_4715_;
goto v_reusejp_4719_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4718_);
v___x_4720_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4719_;
}
v_reusejp_4719_:
{
return v___x_4720_;
}
}
}
}
else
{
lean_object* v_a_4907_; lean_object* v___x_4909_; uint8_t v_isShared_4910_; uint8_t v_isSharedCheck_4914_; 
lean_dec_ref(v___f_4711_);
lean_dec_ref(v___f_4710_);
lean_dec_ref(v_e_4697_);
v_a_4907_ = lean_ctor_get(v___x_4712_, 0);
v_isSharedCheck_4914_ = !lean_is_exclusive(v___x_4712_);
if (v_isSharedCheck_4914_ == 0)
{
v___x_4909_ = v___x_4712_;
v_isShared_4910_ = v_isSharedCheck_4914_;
goto v_resetjp_4908_;
}
else
{
lean_inc(v_a_4907_);
lean_dec(v___x_4712_);
v___x_4909_ = lean_box(0);
v_isShared_4910_ = v_isSharedCheck_4914_;
goto v_resetjp_4908_;
}
v_resetjp_4908_:
{
lean_object* v___x_4912_; 
if (v_isShared_4910_ == 0)
{
v___x_4912_ = v___x_4909_;
goto v_reusejp_4911_;
}
else
{
lean_object* v_reuseFailAlloc_4913_; 
v_reuseFailAlloc_4913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4913_, 0, v_a_4907_);
v___x_4912_ = v_reuseFailAlloc_4913_;
goto v_reusejp_4911_;
}
v_reusejp_4911_:
{
return v___x_4912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___boxed(lean_object* v_e_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_, lean_object* v___y_4921_, lean_object* v___y_4922_, lean_object* v___y_4923_, lean_object* v___y_4924_, lean_object* v___y_4925_, lean_object* v___y_4926_, lean_object* v___y_4927_){
_start:
{
lean_object* v_res_4928_; 
v_res_4928_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(v_e_4915_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_, v___y_4925_, v___y_4926_);
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4925_);
lean_dec(v___y_4924_);
lean_dec_ref(v___y_4923_);
lean_dec(v___y_4922_);
lean_dec_ref(v___y_4921_);
lean_dec(v___y_4920_);
lean_dec_ref(v___y_4919_);
lean_dec(v___y_4918_);
lean_dec(v___y_4917_);
lean_dec_ref(v___y_4916_);
return v_res_4928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(lean_object* v_e_4929_, lean_object* v_a_4930_, lean_object* v_a_4931_, lean_object* v_a_4932_, lean_object* v_a_4933_, lean_object* v_a_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_, lean_object* v_a_4939_){
_start:
{
lean_object* v_00_u03b1_4945_; lean_object* v___y_4946_; lean_object* v___y_4947_; lean_object* v___y_4948_; lean_object* v___y_4949_; lean_object* v___y_4950_; lean_object* v___y_4951_; lean_object* v___y_4952_; lean_object* v___y_4953_; lean_object* v___y_4954_; lean_object* v___y_4955_; lean_object* v___x_4993_; 
lean_inc_ref(v_e_4929_);
v___x_4993_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4929_, v_a_4937_);
if (lean_ptr_tag(v___x_4993_) == 0)
{
lean_object* v_a_4994_; lean_object* v___x_4995_; uint8_t v___x_4996_; 
v_a_4994_ = lean_ctor_get(v___x_4993_, 0);
lean_inc(v_a_4994_);
lean_dec_ref_known(v___x_4993_, 1);
v___x_4995_ = l_Lean_Expr_cleanupAnnotations(v_a_4994_);
lean_dec(v_a_4994_);
v___x_4996_ = l_Lean_Expr_isApp(v___x_4995_);
if (v___x_4996_ == 0)
{
lean_dec_ref(v___x_4995_);
lean_dec_ref(v_e_4929_);
goto v___jp_4941_;
}
else
{
lean_object* v___x_4997_; uint8_t v___x_4998_; 
v___x_4997_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4995_);
lean_dec_ref(v___x_4995_);
v___x_4998_ = l_Lean_Expr_isApp(v___x_4997_);
if (v___x_4998_ == 0)
{
lean_dec_ref(v___x_4997_);
lean_dec_ref(v_e_4929_);
goto v___jp_4941_;
}
else
{
lean_object* v___x_4999_; uint8_t v___x_5000_; 
v___x_4999_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4997_);
lean_dec_ref(v___x_4997_);
v___x_5000_ = l_Lean_Expr_isApp(v___x_4999_);
if (v___x_5000_ == 0)
{
lean_dec_ref(v___x_4999_);
lean_dec_ref(v_e_4929_);
goto v___jp_4941_;
}
else
{
lean_object* v_arg_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; uint8_t v___x_5004_; 
v_arg_5001_ = lean_ctor_get(v___x_4999_, 1);
lean_inc_ref(v_arg_5001_);
v___x_5002_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4999_);
lean_dec_ref(v___x_4999_);
v___x_5003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_5004_ = l_Lean_Expr_isConstOf(v___x_5002_, v___x_5003_);
if (v___x_5004_ == 0)
{
lean_object* v___x_5005_; uint8_t v___x_5006_; 
v___x_5005_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_5006_ = l_Lean_Expr_isConstOf(v___x_5002_, v___x_5005_);
lean_dec_ref(v___x_5002_);
if (v___x_5006_ == 0)
{
lean_dec_ref(v_arg_5001_);
lean_dec_ref(v_e_4929_);
goto v___jp_4941_;
}
else
{
v_00_u03b1_4945_ = v_arg_5001_;
v___y_4946_ = v_a_4930_;
v___y_4947_ = v_a_4931_;
v___y_4948_ = v_a_4932_;
v___y_4949_ = v_a_4933_;
v___y_4950_ = v_a_4934_;
v___y_4951_ = v_a_4935_;
v___y_4952_ = v_a_4936_;
v___y_4953_ = v_a_4937_;
v___y_4954_ = v_a_4938_;
v___y_4955_ = v_a_4939_;
goto v___jp_4944_;
}
}
else
{
lean_dec_ref(v___x_5002_);
v_00_u03b1_4945_ = v_arg_5001_;
v___y_4946_ = v_a_4930_;
v___y_4947_ = v_a_4931_;
v___y_4948_ = v_a_4932_;
v___y_4949_ = v_a_4933_;
v___y_4950_ = v_a_4934_;
v___y_4951_ = v_a_4935_;
v___y_4952_ = v_a_4936_;
v___y_4953_ = v_a_4937_;
v___y_4954_ = v_a_4938_;
v___y_4955_ = v_a_4939_;
goto v___jp_4944_;
}
}
}
}
}
else
{
lean_object* v_a_5007_; lean_object* v___x_5009_; uint8_t v_isShared_5010_; uint8_t v_isSharedCheck_5014_; 
lean_dec_ref(v_e_4929_);
v_a_5007_ = lean_ctor_get(v___x_4993_, 0);
v_isSharedCheck_5014_ = !lean_is_exclusive(v___x_4993_);
if (v_isSharedCheck_5014_ == 0)
{
v___x_5009_ = v___x_4993_;
v_isShared_5010_ = v_isSharedCheck_5014_;
goto v_resetjp_5008_;
}
else
{
lean_inc(v_a_5007_);
lean_dec(v___x_4993_);
v___x_5009_ = lean_box(0);
v_isShared_5010_ = v_isSharedCheck_5014_;
goto v_resetjp_5008_;
}
v_resetjp_5008_:
{
lean_object* v___x_5012_; 
if (v_isShared_5010_ == 0)
{
v___x_5012_ = v___x_5009_;
goto v_reusejp_5011_;
}
else
{
lean_object* v_reuseFailAlloc_5013_; 
v_reuseFailAlloc_5013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5013_, 0, v_a_5007_);
v___x_5012_ = v_reuseFailAlloc_5013_;
goto v_reusejp_5011_;
}
v_reusejp_5011_:
{
return v___x_5012_;
}
}
}
v___jp_4941_:
{
lean_object* v___x_4942_; lean_object* v___x_4943_; 
v___x_4942_ = lean_box(0);
v___x_4943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4943_, 0, v___x_4942_);
return v___x_4943_;
}
v___jp_4944_:
{
lean_object* v___x_4956_; uint8_t v___x_4957_; 
v___x_4956_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28));
v___x_4957_ = l_Lean_Expr_isConstOf(v_00_u03b1_4945_, v___x_4956_);
if (v___x_4957_ == 0)
{
lean_object* v___x_4958_; 
lean_inc_ref(v_00_u03b1_4945_);
v___x_4958_ = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_00_u03b1_4945_, v___y_4950_, v___y_4951_, v___y_4952_, v___y_4953_, v___y_4954_, v___y_4955_);
if (lean_ptr_tag(v___x_4958_) == 0)
{
lean_object* v_a_4959_; 
v_a_4959_ = lean_ctor_get(v___x_4958_, 0);
lean_inc(v_a_4959_);
lean_dec_ref_known(v___x_4958_, 1);
if (lean_obj_tag(v_a_4959_) == 1)
{
lean_object* v_val_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; 
lean_dec_ref(v_00_u03b1_4945_);
v_val_4960_ = lean_ctor_get(v_a_4959_, 0);
lean_inc(v_val_4960_);
lean_dec_ref_known(v_a_4959_, 1);
v___x_4961_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4961_, 0, v_val_4960_);
lean_ctor_set_uint8(v___x_4961_, sizeof(void*)*1, v___x_4957_);
v___x_4962_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(v_e_4929_, v___x_4961_, v___y_4946_, v___y_4947_, v___y_4948_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_, v___y_4953_, v___y_4954_, v___y_4955_);
lean_dec_ref_known(v___x_4961_, 1);
return v___x_4962_;
}
else
{
lean_object* v___x_4963_; 
lean_dec(v_a_4959_);
v___x_4963_ = l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(v_00_u03b1_4945_, v___y_4950_, v___y_4951_, v___y_4952_, v___y_4953_, v___y_4954_, v___y_4955_);
if (lean_ptr_tag(v___x_4963_) == 0)
{
lean_object* v_a_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4974_; 
v_a_4964_ = lean_ctor_get(v___x_4963_, 0);
v_isSharedCheck_4974_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_4974_ == 0)
{
v___x_4966_ = v___x_4963_;
v_isShared_4967_ = v_isSharedCheck_4974_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_a_4964_);
lean_dec(v___x_4963_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_4974_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
if (lean_obj_tag(v_a_4964_) == 1)
{
lean_object* v_val_4968_; lean_object* v___x_4969_; 
lean_del_object(v___x_4966_);
v_val_4968_ = lean_ctor_get(v_a_4964_, 0);
lean_inc(v_val_4968_);
lean_dec_ref_known(v_a_4964_, 1);
v___x_4969_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(v_e_4929_, v_val_4968_, v___y_4946_, v___y_4947_, v___y_4948_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_, v___y_4953_, v___y_4954_, v___y_4955_);
lean_dec(v_val_4968_);
return v___x_4969_;
}
else
{
lean_object* v___x_4970_; lean_object* v___x_4972_; 
lean_dec(v_a_4964_);
lean_dec_ref(v_e_4929_);
v___x_4970_ = lean_box(0);
if (v_isShared_4967_ == 0)
{
lean_ctor_set(v___x_4966_, 0, v___x_4970_);
v___x_4972_ = v___x_4966_;
goto v_reusejp_4971_;
}
else
{
lean_object* v_reuseFailAlloc_4973_; 
v_reuseFailAlloc_4973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4973_, 0, v___x_4970_);
v___x_4972_ = v_reuseFailAlloc_4973_;
goto v_reusejp_4971_;
}
v_reusejp_4971_:
{
return v___x_4972_;
}
}
}
}
else
{
lean_object* v_a_4975_; lean_object* v___x_4977_; uint8_t v_isShared_4978_; uint8_t v_isSharedCheck_4982_; 
lean_dec_ref(v_e_4929_);
v_a_4975_ = lean_ctor_get(v___x_4963_, 0);
v_isSharedCheck_4982_ = !lean_is_exclusive(v___x_4963_);
if (v_isSharedCheck_4982_ == 0)
{
v___x_4977_ = v___x_4963_;
v_isShared_4978_ = v_isSharedCheck_4982_;
goto v_resetjp_4976_;
}
else
{
lean_inc(v_a_4975_);
lean_dec(v___x_4963_);
v___x_4977_ = lean_box(0);
v_isShared_4978_ = v_isSharedCheck_4982_;
goto v_resetjp_4976_;
}
v_resetjp_4976_:
{
lean_object* v___x_4980_; 
if (v_isShared_4978_ == 0)
{
v___x_4980_ = v___x_4977_;
goto v_reusejp_4979_;
}
else
{
lean_object* v_reuseFailAlloc_4981_; 
v_reuseFailAlloc_4981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4981_, 0, v_a_4975_);
v___x_4980_ = v_reuseFailAlloc_4981_;
goto v_reusejp_4979_;
}
v_reusejp_4979_:
{
return v___x_4980_;
}
}
}
}
}
else
{
lean_object* v_a_4983_; lean_object* v___x_4985_; uint8_t v_isShared_4986_; uint8_t v_isSharedCheck_4990_; 
lean_dec_ref(v_00_u03b1_4945_);
lean_dec_ref(v_e_4929_);
v_a_4983_ = lean_ctor_get(v___x_4958_, 0);
v_isSharedCheck_4990_ = !lean_is_exclusive(v___x_4958_);
if (v_isSharedCheck_4990_ == 0)
{
v___x_4985_ = v___x_4958_;
v_isShared_4986_ = v_isSharedCheck_4990_;
goto v_resetjp_4984_;
}
else
{
lean_inc(v_a_4983_);
lean_dec(v___x_4958_);
v___x_4985_ = lean_box(0);
v_isShared_4986_ = v_isSharedCheck_4990_;
goto v_resetjp_4984_;
}
v_resetjp_4984_:
{
lean_object* v___x_4988_; 
if (v_isShared_4986_ == 0)
{
v___x_4988_ = v___x_4985_;
goto v_reusejp_4987_;
}
else
{
lean_object* v_reuseFailAlloc_4989_; 
v_reuseFailAlloc_4989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4989_, 0, v_a_4983_);
v___x_4988_ = v_reuseFailAlloc_4989_;
goto v_reusejp_4987_;
}
v_reusejp_4987_:
{
return v___x_4988_;
}
}
}
}
else
{
lean_object* v___x_4991_; lean_object* v___x_4992_; 
lean_dec_ref(v_00_u03b1_4945_);
lean_dec_ref(v_e_4929_);
v___x_4991_ = lean_box(0);
v___x_4992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4992_, 0, v___x_4991_);
return v___x_4992_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast___boxed(lean_object* v_e_5015_, lean_object* v_a_5016_, lean_object* v_a_5017_, lean_object* v_a_5018_, lean_object* v_a_5019_, lean_object* v_a_5020_, lean_object* v_a_5021_, lean_object* v_a_5022_, lean_object* v_a_5023_, lean_object* v_a_5024_, lean_object* v_a_5025_, lean_object* v_a_5026_){
_start:
{
lean_object* v_res_5027_; 
v_res_5027_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(v_e_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_, v_a_5025_);
lean_dec(v_a_5025_);
lean_dec_ref(v_a_5024_);
lean_dec(v_a_5023_);
lean_dec_ref(v_a_5022_);
lean_dec(v_a_5021_);
lean_dec_ref(v_a_5020_);
lean_dec(v_a_5019_);
lean_dec_ref(v_a_5018_);
lean_dec(v_a_5017_);
lean_dec(v_a_5016_);
return v_res_5027_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(lean_object* v_00_u03b2_5028_, lean_object* v_x_5029_, lean_object* v_x_5030_){
_start:
{
uint8_t v___x_5031_; 
v___x_5031_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_x_5029_, v_x_5030_);
return v___x_5031_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___boxed(lean_object* v_00_u03b2_5032_, lean_object* v_x_5033_, lean_object* v_x_5034_){
_start:
{
uint8_t v_res_5035_; lean_object* v_r_5036_; 
v_res_5035_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(v_00_u03b2_5032_, v_x_5033_, v_x_5034_);
lean_dec_ref(v_x_5034_);
lean_dec_ref(v_x_5033_);
v_r_5036_ = lean_box(v_res_5035_);
return v_r_5036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(lean_object* v_u_5037_, lean_object* v_type_5038_, lean_object* v_semiringInst_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_, lean_object* v___y_5045_, lean_object* v___y_5046_, lean_object* v___y_5047_, lean_object* v___y_5048_, lean_object* v___y_5049_, lean_object* v___y_5050_){
_start:
{
lean_object* v___x_5052_; 
v___x_5052_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_5037_, v_type_5038_, v_semiringInst_5039_, v___y_5045_, v___y_5046_, v___y_5047_, v___y_5048_, v___y_5049_, v___y_5050_);
return v___x_5052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___boxed(lean_object* v_u_5053_, lean_object* v_type_5054_, lean_object* v_semiringInst_5055_, lean_object* v___y_5056_, lean_object* v___y_5057_, lean_object* v___y_5058_, lean_object* v___y_5059_, lean_object* v___y_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_){
_start:
{
lean_object* v_res_5068_; 
v_res_5068_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(v_u_5053_, v_type_5054_, v_semiringInst_5055_, v___y_5056_, v___y_5057_, v___y_5058_, v___y_5059_, v___y_5060_, v___y_5061_, v___y_5062_, v___y_5063_, v___y_5064_, v___y_5065_, v___y_5066_);
lean_dec(v___y_5066_);
lean_dec_ref(v___y_5065_);
lean_dec(v___y_5064_);
lean_dec_ref(v___y_5063_);
lean_dec(v___y_5062_);
lean_dec_ref(v___y_5061_);
lean_dec(v___y_5060_);
lean_dec_ref(v___y_5059_);
lean_dec(v___y_5058_);
lean_dec(v___y_5057_);
lean_dec_ref(v___y_5056_);
return v_res_5068_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2(lean_object* v_00_u03b2_5069_, lean_object* v_x_5070_, lean_object* v_x_5071_, lean_object* v_x_5072_){
_start:
{
lean_object* v___x_5073_; 
v___x_5073_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_x_5070_, v_x_5071_, v_x_5072_);
return v___x_5073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(lean_object* v_u_5074_, lean_object* v_type_5075_, lean_object* v_semiringInst_5076_, lean_object* v___y_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_){
_start:
{
lean_object* v___x_5089_; 
v___x_5089_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_5074_, v_type_5075_, v_semiringInst_5076_, v___y_5082_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_, v___y_5087_);
return v___x_5089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___boxed(lean_object* v_u_5090_, lean_object* v_type_5091_, lean_object* v_semiringInst_5092_, lean_object* v___y_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_, lean_object* v___y_5096_, lean_object* v___y_5097_, lean_object* v___y_5098_, lean_object* v___y_5099_, lean_object* v___y_5100_, lean_object* v___y_5101_, lean_object* v___y_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_){
_start:
{
lean_object* v_res_5105_; 
v_res_5105_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(v_u_5090_, v_type_5091_, v_semiringInst_5092_, v___y_5093_, v___y_5094_, v___y_5095_, v___y_5096_, v___y_5097_, v___y_5098_, v___y_5099_, v___y_5100_, v___y_5101_, v___y_5102_, v___y_5103_);
lean_dec(v___y_5103_);
lean_dec_ref(v___y_5102_);
lean_dec(v___y_5101_);
lean_dec_ref(v___y_5100_);
lean_dec(v___y_5099_);
lean_dec_ref(v___y_5098_);
lean_dec(v___y_5097_);
lean_dec_ref(v___y_5096_);
lean_dec(v___y_5095_);
lean_dec(v___y_5094_);
lean_dec(v___y_5093_);
return v_res_5105_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_5106_, lean_object* v_x_5107_, size_t v_x_5108_, lean_object* v_x_5109_){
_start:
{
uint8_t v___x_5110_; 
v___x_5110_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_5107_, v_x_5108_, v_x_5109_);
return v___x_5110_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_5111_, lean_object* v_x_5112_, lean_object* v_x_5113_, lean_object* v_x_5114_){
_start:
{
size_t v_x_115272__boxed_5115_; uint8_t v_res_5116_; lean_object* v_r_5117_; 
v_x_115272__boxed_5115_ = lean_unbox_usize(v_x_5113_);
lean_dec(v_x_5113_);
v_res_5116_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(v_00_u03b2_5111_, v_x_5112_, v_x_115272__boxed_5115_, v_x_5114_);
lean_dec_ref(v_x_5114_);
lean_dec_ref(v_x_5112_);
v_r_5117_ = lean_box(v_res_5116_);
return v_r_5117_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_5118_, lean_object* v_x_5119_, size_t v_x_5120_, size_t v_x_5121_, lean_object* v_x_5122_, lean_object* v_x_5123_){
_start:
{
lean_object* v___x_5124_; 
v___x_5124_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_5119_, v_x_5120_, v_x_5121_, v_x_5122_, v_x_5123_);
return v___x_5124_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_5125_, lean_object* v_x_5126_, lean_object* v_x_5127_, lean_object* v_x_5128_, lean_object* v_x_5129_, lean_object* v_x_5130_){
_start:
{
size_t v_x_115283__boxed_5131_; size_t v_x_115284__boxed_5132_; lean_object* v_res_5133_; 
v_x_115283__boxed_5131_ = lean_unbox_usize(v_x_5127_);
lean_dec(v_x_5127_);
v_x_115284__boxed_5132_ = lean_unbox_usize(v_x_5128_);
lean_dec(v_x_5128_);
v_res_5133_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(v_00_u03b2_5125_, v_x_5126_, v_x_115283__boxed_5131_, v_x_115284__boxed_5132_, v_x_5129_, v_x_5130_);
return v_res_5133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(lean_object* v___x_5134_, lean_object* v_a_5135_, lean_object* v_as_5136_, size_t v_i_5137_, size_t v_stop_5138_, lean_object* v_b_5139_, lean_object* v___y_5140_, lean_object* v___y_5141_, lean_object* v___y_5142_, lean_object* v___y_5143_, lean_object* v___y_5144_, lean_object* v___y_5145_, lean_object* v___y_5146_, lean_object* v___y_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_){
_start:
{
lean_object* v___x_5152_; 
v___x_5152_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_5134_, v_a_5135_, v_as_5136_, v_i_5137_, v_stop_5138_, v_b_5139_, v___y_5141_, v___y_5145_, v___y_5146_, v___y_5147_, v___y_5148_, v___y_5149_, v___y_5150_);
return v___x_5152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___boxed(lean_object** _args){
lean_object* v___x_5153_ = _args[0];
lean_object* v_a_5154_ = _args[1];
lean_object* v_as_5155_ = _args[2];
lean_object* v_i_5156_ = _args[3];
lean_object* v_stop_5157_ = _args[4];
lean_object* v_b_5158_ = _args[5];
lean_object* v___y_5159_ = _args[6];
lean_object* v___y_5160_ = _args[7];
lean_object* v___y_5161_ = _args[8];
lean_object* v___y_5162_ = _args[9];
lean_object* v___y_5163_ = _args[10];
lean_object* v___y_5164_ = _args[11];
lean_object* v___y_5165_ = _args[12];
lean_object* v___y_5166_ = _args[13];
lean_object* v___y_5167_ = _args[14];
lean_object* v___y_5168_ = _args[15];
lean_object* v___y_5169_ = _args[16];
lean_object* v___y_5170_ = _args[17];
_start:
{
size_t v_i_boxed_5171_; size_t v_stop_boxed_5172_; lean_object* v_res_5173_; 
v_i_boxed_5171_ = lean_unbox_usize(v_i_5156_);
lean_dec(v_i_5156_);
v_stop_boxed_5172_ = lean_unbox_usize(v_stop_5157_);
lean_dec(v_stop_5157_);
v_res_5173_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(v___x_5153_, v_a_5154_, v_as_5155_, v_i_boxed_5171_, v_stop_boxed_5172_, v_b_5158_, v___y_5159_, v___y_5160_, v___y_5161_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_);
lean_dec(v___y_5169_);
lean_dec_ref(v___y_5168_);
lean_dec(v___y_5167_);
lean_dec_ref(v___y_5166_);
lean_dec(v___y_5165_);
lean_dec_ref(v___y_5164_);
lean_dec(v___y_5163_);
lean_dec_ref(v___y_5162_);
lean_dec(v___y_5161_);
lean_dec(v___y_5160_);
lean_dec_ref(v___y_5159_);
lean_dec_ref(v_as_5155_);
return v_res_5173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(lean_object* v_a_5174_, lean_object* v_a_5175_, lean_object* v_as_5176_, size_t v_i_5177_, size_t v_stop_5178_, lean_object* v_b_5179_, lean_object* v___y_5180_, lean_object* v___y_5181_, lean_object* v___y_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_, lean_object* v___y_5186_, lean_object* v___y_5187_, lean_object* v___y_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_){
_start:
{
lean_object* v___x_5192_; 
v___x_5192_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_5174_, v_a_5175_, v_as_5176_, v_i_5177_, v_stop_5178_, v_b_5179_, v___y_5181_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_);
return v___x_5192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___boxed(lean_object** _args){
lean_object* v_a_5193_ = _args[0];
lean_object* v_a_5194_ = _args[1];
lean_object* v_as_5195_ = _args[2];
lean_object* v_i_5196_ = _args[3];
lean_object* v_stop_5197_ = _args[4];
lean_object* v_b_5198_ = _args[5];
lean_object* v___y_5199_ = _args[6];
lean_object* v___y_5200_ = _args[7];
lean_object* v___y_5201_ = _args[8];
lean_object* v___y_5202_ = _args[9];
lean_object* v___y_5203_ = _args[10];
lean_object* v___y_5204_ = _args[11];
lean_object* v___y_5205_ = _args[12];
lean_object* v___y_5206_ = _args[13];
lean_object* v___y_5207_ = _args[14];
lean_object* v___y_5208_ = _args[15];
lean_object* v___y_5209_ = _args[16];
lean_object* v___y_5210_ = _args[17];
_start:
{
size_t v_i_boxed_5211_; size_t v_stop_boxed_5212_; lean_object* v_res_5213_; 
v_i_boxed_5211_ = lean_unbox_usize(v_i_5196_);
lean_dec(v_i_5196_);
v_stop_boxed_5212_ = lean_unbox_usize(v_stop_5197_);
lean_dec(v_stop_5197_);
v_res_5213_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(v_a_5193_, v_a_5194_, v_as_5195_, v_i_boxed_5211_, v_stop_boxed_5212_, v_b_5198_, v___y_5199_, v___y_5200_, v___y_5201_, v___y_5202_, v___y_5203_, v___y_5204_, v___y_5205_, v___y_5206_, v___y_5207_, v___y_5208_, v___y_5209_);
lean_dec(v___y_5209_);
lean_dec_ref(v___y_5208_);
lean_dec(v___y_5207_);
lean_dec_ref(v___y_5206_);
lean_dec(v___y_5205_);
lean_dec_ref(v___y_5204_);
lean_dec(v___y_5203_);
lean_dec_ref(v___y_5202_);
lean_dec(v___y_5201_);
lean_dec(v___y_5200_);
lean_dec(v___y_5199_);
lean_dec_ref(v_as_5195_);
return v_res_5213_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_5214_, lean_object* v_keys_5215_, lean_object* v_vals_5216_, lean_object* v_heq_5217_, lean_object* v_k_5218_, uint8_t v_miss_5219_, size_t v_i_5220_){
_start:
{
uint8_t v___x_5221_; 
v___x_5221_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_keys_5215_, v_k_5218_, v_miss_5219_, v_i_5220_);
return v___x_5221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b2_5222_, lean_object* v_keys_5223_, lean_object* v_vals_5224_, lean_object* v_heq_5225_, lean_object* v_k_5226_, lean_object* v_miss_5227_, lean_object* v_i_5228_){
_start:
{
uint8_t v_miss_boxed_5229_; size_t v_i_boxed_5230_; uint8_t v_res_5231_; lean_object* v_r_5232_; 
v_miss_boxed_5229_ = lean_unbox(v_miss_5227_);
v_i_boxed_5230_ = lean_unbox_usize(v_i_5228_);
lean_dec(v_i_5228_);
v_res_5231_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(v_00_u03b2_5222_, v_keys_5223_, v_vals_5224_, v_heq_5225_, v_k_5226_, v_miss_boxed_5229_, v_i_boxed_5230_);
lean_dec_ref(v_k_5226_);
lean_dec_ref(v_vals_5224_);
lean_dec_ref(v_keys_5223_);
v_r_5232_ = lean_box(v_res_5231_);
return v_r_5232_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10(lean_object* v_00_u03b2_5233_, lean_object* v_n_5234_, lean_object* v_k_5235_, lean_object* v_v_5236_){
_start:
{
lean_object* v___x_5237_; 
v___x_5237_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(v_n_5234_, v_k_5235_, v_v_5236_);
return v___x_5237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(lean_object* v_00_u03b2_5238_, size_t v_depth_5239_, lean_object* v_keys_5240_, lean_object* v_vals_5241_, lean_object* v_heq_5242_, lean_object* v_i_5243_, lean_object* v_entries_5244_){
_start:
{
lean_object* v___x_5245_; 
v___x_5245_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_depth_5239_, v_keys_5240_, v_vals_5241_, v_i_5243_, v_entries_5244_);
return v___x_5245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___boxed(lean_object* v_00_u03b2_5246_, lean_object* v_depth_5247_, lean_object* v_keys_5248_, lean_object* v_vals_5249_, lean_object* v_heq_5250_, lean_object* v_i_5251_, lean_object* v_entries_5252_){
_start:
{
size_t v_depth_boxed_5253_; lean_object* v_res_5254_; 
v_depth_boxed_5253_ = lean_unbox_usize(v_depth_5247_);
lean_dec(v_depth_5247_);
v_res_5254_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(v_00_u03b2_5246_, v_depth_boxed_5253_, v_keys_5248_, v_vals_5249_, v_heq_5250_, v_i_5251_, v_entries_5252_);
lean_dec_ref(v_vals_5249_);
lean_dec_ref(v_keys_5248_);
return v_res_5254_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15(lean_object* v_00_u03b2_5255_, lean_object* v_x_5256_, lean_object* v_x_5257_, lean_object* v_x_5258_, lean_object* v_x_5259_){
_start:
{
lean_object* v___x_5260_; 
v___x_5260_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(v_x_5256_, v_x_5257_, v_x_5258_, v_x_5259_);
return v___x_5260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(lean_object* v_e_5261_, lean_object* v_a_5262_, lean_object* v_a_5263_, lean_object* v_a_5264_, lean_object* v_a_5265_, lean_object* v_a_5266_, lean_object* v_a_5267_, lean_object* v_a_5268_, lean_object* v_a_5269_, lean_object* v_a_5270_, lean_object* v_a_5271_){
_start:
{
lean_object* v___x_5277_; 
lean_inc_ref(v_e_5261_);
v___x_5277_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_5261_, v_a_5269_);
if (lean_ptr_tag(v___x_5277_) == 0)
{
lean_object* v_a_5278_; lean_object* v___x_5279_; uint8_t v___x_5280_; 
v_a_5278_ = lean_ctor_get(v___x_5277_, 0);
lean_inc(v_a_5278_);
lean_dec_ref_known(v___x_5277_, 1);
v___x_5279_ = l_Lean_Expr_cleanupAnnotations(v_a_5278_);
lean_dec(v_a_5278_);
v___x_5280_ = l_Lean_Expr_isApp(v___x_5279_);
if (v___x_5280_ == 0)
{
lean_dec_ref(v___x_5279_);
lean_dec_ref(v_e_5261_);
goto v___jp_5273_;
}
else
{
lean_object* v___x_5281_; uint8_t v___x_5282_; 
v___x_5281_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5279_);
v___x_5282_ = l_Lean_Expr_isApp(v___x_5281_);
if (v___x_5282_ == 0)
{
lean_dec_ref(v___x_5281_);
lean_dec_ref(v___x_5279_);
lean_dec_ref(v_e_5261_);
goto v___jp_5273_;
}
else
{
lean_object* v___x_5283_; uint8_t v___x_5284_; 
v___x_5283_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5281_);
v___x_5284_ = l_Lean_Expr_isApp(v___x_5283_);
if (v___x_5284_ == 0)
{
lean_dec_ref(v___x_5283_);
lean_dec_ref(v___x_5281_);
lean_dec_ref(v___x_5279_);
lean_dec_ref(v_e_5261_);
goto v___jp_5273_;
}
else
{
lean_object* v___x_5285_; lean_object* v___x_5286_; uint8_t v___x_5287_; 
v___x_5285_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5283_);
v___x_5286_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6));
v___x_5287_ = l_Lean_Expr_isConstOf(v___x_5285_, v___x_5286_);
lean_dec_ref(v___x_5285_);
if (v___x_5287_ == 0)
{
lean_dec_ref(v___x_5283_);
lean_dec_ref(v___x_5281_);
lean_dec_ref(v___x_5279_);
lean_dec_ref(v_e_5261_);
goto v___jp_5273_;
}
else
{
lean_object* v_arg_5288_; lean_object* v_arg_5289_; lean_object* v_arg_5290_; lean_object* v___x_5291_; 
v_arg_5288_ = lean_ctor_get(v___x_5279_, 1);
lean_inc_ref(v_arg_5288_);
lean_dec_ref(v___x_5279_);
v_arg_5289_ = lean_ctor_get(v___x_5281_, 1);
lean_inc_ref(v_arg_5289_);
lean_dec_ref(v___x_5281_);
v_arg_5290_ = lean_ctor_get(v___x_5283_, 1);
lean_inc_ref(v_arg_5290_);
lean_dec_ref(v___x_5283_);
v___x_5291_ = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_arg_5290_, v_a_5266_, v_a_5267_, v_a_5268_, v_a_5269_, v_a_5270_, v_a_5271_);
if (lean_ptr_tag(v___x_5291_) == 0)
{
lean_object* v_a_5292_; lean_object* v___x_5294_; uint8_t v_isShared_5295_; uint8_t v_isSharedCheck_5321_; 
v_a_5292_ = lean_ctor_get(v___x_5291_, 0);
v_isSharedCheck_5321_ = !lean_is_exclusive(v___x_5291_);
if (v_isSharedCheck_5321_ == 0)
{
v___x_5294_ = v___x_5291_;
v_isShared_5295_ = v_isSharedCheck_5321_;
goto v_resetjp_5293_;
}
else
{
lean_inc(v_a_5292_);
lean_dec(v___x_5291_);
v___x_5294_ = lean_box(0);
v_isShared_5295_ = v_isSharedCheck_5321_;
goto v_resetjp_5293_;
}
v_resetjp_5293_:
{
if (lean_obj_tag(v_a_5292_) == 1)
{
lean_object* v_val_5296_; uint8_t v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; 
lean_del_object(v___x_5294_);
v_val_5296_ = lean_ctor_get(v_a_5292_, 0);
lean_inc(v_val_5296_);
lean_dec_ref_known(v_a_5292_, 1);
v___x_5297_ = 0;
v___x_5298_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5298_, 0, v_val_5296_);
lean_ctor_set_uint8(v___x_5298_, sizeof(void*)*1, v___x_5297_);
v___x_5299_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(v_e_5261_, v_arg_5289_, v_arg_5288_, v___x_5298_, v_a_5262_, v_a_5263_, v_a_5264_, v_a_5265_, v_a_5266_, v_a_5267_, v_a_5268_, v_a_5269_, v_a_5270_, v_a_5271_);
lean_dec_ref_known(v___x_5298_, 1);
lean_dec_ref(v_arg_5289_);
if (lean_ptr_tag(v___x_5299_) == 0)
{
lean_object* v___x_5301_; uint8_t v_isShared_5302_; uint8_t v_isSharedCheck_5307_; 
v_isSharedCheck_5307_ = !lean_is_exclusive(v___x_5299_);
if (v_isSharedCheck_5307_ == 0)
{
lean_object* v_unused_5308_; 
v_unused_5308_ = lean_ctor_get(v___x_5299_, 0);
lean_dec(v_unused_5308_);
v___x_5301_ = v___x_5299_;
v_isShared_5302_ = v_isSharedCheck_5307_;
goto v_resetjp_5300_;
}
else
{
lean_dec(v___x_5299_);
v___x_5301_ = lean_box(0);
v_isShared_5302_ = v_isSharedCheck_5307_;
goto v_resetjp_5300_;
}
v_resetjp_5300_:
{
lean_object* v___x_5303_; lean_object* v___x_5305_; 
v___x_5303_ = lean_box(v___x_5287_);
if (v_isShared_5302_ == 0)
{
lean_ctor_set(v___x_5301_, 0, v___x_5303_);
v___x_5305_ = v___x_5301_;
goto v_reusejp_5304_;
}
else
{
lean_object* v_reuseFailAlloc_5306_; 
v_reuseFailAlloc_5306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5306_, 0, v___x_5303_);
v___x_5305_ = v_reuseFailAlloc_5306_;
goto v_reusejp_5304_;
}
v_reusejp_5304_:
{
return v___x_5305_;
}
}
}
else
{
lean_object* v_a_5309_; lean_object* v___x_5311_; uint8_t v_isShared_5312_; uint8_t v_isSharedCheck_5316_; 
v_a_5309_ = lean_ctor_get(v___x_5299_, 0);
v_isSharedCheck_5316_ = !lean_is_exclusive(v___x_5299_);
if (v_isSharedCheck_5316_ == 0)
{
v___x_5311_ = v___x_5299_;
v_isShared_5312_ = v_isSharedCheck_5316_;
goto v_resetjp_5310_;
}
else
{
lean_inc(v_a_5309_);
lean_dec(v___x_5299_);
v___x_5311_ = lean_box(0);
v_isShared_5312_ = v_isSharedCheck_5316_;
goto v_resetjp_5310_;
}
v_resetjp_5310_:
{
lean_object* v___x_5314_; 
if (v_isShared_5312_ == 0)
{
v___x_5314_ = v___x_5311_;
goto v_reusejp_5313_;
}
else
{
lean_object* v_reuseFailAlloc_5315_; 
v_reuseFailAlloc_5315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5315_, 0, v_a_5309_);
v___x_5314_ = v_reuseFailAlloc_5315_;
goto v_reusejp_5313_;
}
v_reusejp_5313_:
{
return v___x_5314_;
}
}
}
}
else
{
lean_object* v___x_5317_; lean_object* v___x_5319_; 
lean_dec(v_a_5292_);
lean_dec_ref(v_arg_5289_);
lean_dec_ref(v_arg_5288_);
lean_dec_ref(v_e_5261_);
v___x_5317_ = lean_box(v___x_5287_);
if (v_isShared_5295_ == 0)
{
lean_ctor_set(v___x_5294_, 0, v___x_5317_);
v___x_5319_ = v___x_5294_;
goto v_reusejp_5318_;
}
else
{
lean_object* v_reuseFailAlloc_5320_; 
v_reuseFailAlloc_5320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5320_, 0, v___x_5317_);
v___x_5319_ = v_reuseFailAlloc_5320_;
goto v_reusejp_5318_;
}
v_reusejp_5318_:
{
return v___x_5319_;
}
}
}
}
else
{
lean_object* v_a_5322_; lean_object* v___x_5324_; uint8_t v_isShared_5325_; uint8_t v_isSharedCheck_5329_; 
lean_dec_ref(v_arg_5289_);
lean_dec_ref(v_arg_5288_);
lean_dec_ref(v_e_5261_);
v_a_5322_ = lean_ctor_get(v___x_5291_, 0);
v_isSharedCheck_5329_ = !lean_is_exclusive(v___x_5291_);
if (v_isSharedCheck_5329_ == 0)
{
v___x_5324_ = v___x_5291_;
v_isShared_5325_ = v_isSharedCheck_5329_;
goto v_resetjp_5323_;
}
else
{
lean_inc(v_a_5322_);
lean_dec(v___x_5291_);
v___x_5324_ = lean_box(0);
v_isShared_5325_ = v_isSharedCheck_5329_;
goto v_resetjp_5323_;
}
v_resetjp_5323_:
{
lean_object* v___x_5327_; 
if (v_isShared_5325_ == 0)
{
v___x_5327_ = v___x_5324_;
goto v_reusejp_5326_;
}
else
{
lean_object* v_reuseFailAlloc_5328_; 
v_reuseFailAlloc_5328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5328_, 0, v_a_5322_);
v___x_5327_ = v_reuseFailAlloc_5328_;
goto v_reusejp_5326_;
}
v_reusejp_5326_:
{
return v___x_5327_;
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
lean_object* v_a_5330_; lean_object* v___x_5332_; uint8_t v_isShared_5333_; uint8_t v_isSharedCheck_5337_; 
lean_dec_ref(v_e_5261_);
v_a_5330_ = lean_ctor_get(v___x_5277_, 0);
v_isSharedCheck_5337_ = !lean_is_exclusive(v___x_5277_);
if (v_isSharedCheck_5337_ == 0)
{
v___x_5332_ = v___x_5277_;
v_isShared_5333_ = v_isSharedCheck_5337_;
goto v_resetjp_5331_;
}
else
{
lean_inc(v_a_5330_);
lean_dec(v___x_5277_);
v___x_5332_ = lean_box(0);
v_isShared_5333_ = v_isSharedCheck_5337_;
goto v_resetjp_5331_;
}
v_resetjp_5331_:
{
lean_object* v___x_5335_; 
if (v_isShared_5333_ == 0)
{
v___x_5335_ = v___x_5332_;
goto v_reusejp_5334_;
}
else
{
lean_object* v_reuseFailAlloc_5336_; 
v_reuseFailAlloc_5336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5336_, 0, v_a_5330_);
v___x_5335_ = v_reuseFailAlloc_5336_;
goto v_reusejp_5334_;
}
v_reusejp_5334_:
{
return v___x_5335_;
}
}
}
v___jp_5273_:
{
uint8_t v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; 
v___x_5274_ = 0;
v___x_5275_ = lean_box(v___x_5274_);
v___x_5276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5276_, 0, v___x_5275_);
return v___x_5276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv___boxed(lean_object* v_e_5338_, lean_object* v_a_5339_, lean_object* v_a_5340_, lean_object* v_a_5341_, lean_object* v_a_5342_, lean_object* v_a_5343_, lean_object* v_a_5344_, lean_object* v_a_5345_, lean_object* v_a_5346_, lean_object* v_a_5347_, lean_object* v_a_5348_, lean_object* v_a_5349_){
_start:
{
lean_object* v_res_5350_; 
v_res_5350_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(v_e_5338_, v_a_5339_, v_a_5340_, v_a_5341_, v_a_5342_, v_a_5343_, v_a_5344_, v_a_5345_, v_a_5346_, v_a_5347_, v_a_5348_);
lean_dec(v_a_5348_);
lean_dec_ref(v_a_5347_);
lean_dec(v_a_5346_);
lean_dec_ref(v_a_5345_);
lean_dec(v_a_5344_);
lean_dec_ref(v_a_5343_);
lean_dec(v_a_5342_);
lean_dec_ref(v_a_5341_);
lean_dec(v_a_5340_);
lean_dec(v_a_5339_);
return v_res_5350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0(lean_object* v_e_5351_, lean_object* v_val_5352_, lean_object* v_s_5353_){
_start:
{
lean_object* v_toRingState_5354_; lean_object* v_denoteEntries_5355_; lean_object* v_nextId_5356_; lean_object* v_steps_5357_; lean_object* v_queue_5358_; lean_object* v_basis_5359_; lean_object* v_diseqs_5360_; uint8_t v_recheck_5361_; lean_object* v_invSet_5362_; lean_object* v_powIdentityVarCount_5363_; lean_object* v_numEq0_x3f_5364_; uint8_t v_numEq0Updated_5365_; lean_object* v___x_5367_; uint8_t v_isShared_5368_; uint8_t v_isSharedCheck_5388_; 
v_toRingState_5354_ = lean_ctor_get(v_s_5353_, 0);
v_denoteEntries_5355_ = lean_ctor_get(v_s_5353_, 1);
v_nextId_5356_ = lean_ctor_get(v_s_5353_, 2);
v_steps_5357_ = lean_ctor_get(v_s_5353_, 3);
v_queue_5358_ = lean_ctor_get(v_s_5353_, 4);
v_basis_5359_ = lean_ctor_get(v_s_5353_, 5);
v_diseqs_5360_ = lean_ctor_get(v_s_5353_, 6);
v_recheck_5361_ = lean_ctor_get_uint8(v_s_5353_, sizeof(void*)*10);
v_invSet_5362_ = lean_ctor_get(v_s_5353_, 7);
v_powIdentityVarCount_5363_ = lean_ctor_get(v_s_5353_, 8);
v_numEq0_x3f_5364_ = lean_ctor_get(v_s_5353_, 9);
v_numEq0Updated_5365_ = lean_ctor_get_uint8(v_s_5353_, sizeof(void*)*10 + 1);
v_isSharedCheck_5388_ = !lean_is_exclusive(v_s_5353_);
if (v_isSharedCheck_5388_ == 0)
{
v___x_5367_ = v_s_5353_;
v_isShared_5368_ = v_isSharedCheck_5388_;
goto v_resetjp_5366_;
}
else
{
lean_inc(v_numEq0_x3f_5364_);
lean_inc(v_powIdentityVarCount_5363_);
lean_inc(v_invSet_5362_);
lean_inc(v_diseqs_5360_);
lean_inc(v_basis_5359_);
lean_inc(v_queue_5358_);
lean_inc(v_steps_5357_);
lean_inc(v_nextId_5356_);
lean_inc(v_denoteEntries_5355_);
lean_inc(v_toRingState_5354_);
lean_dec(v_s_5353_);
v___x_5367_ = lean_box(0);
v_isShared_5368_ = v_isSharedCheck_5388_;
goto v_resetjp_5366_;
}
v_resetjp_5366_:
{
lean_object* v_vars_5369_; lean_object* v_varMap_5370_; lean_object* v_denote_5371_; lean_object* v_natCastSet_5372_; lean_object* v_natCasts_5373_; uint8_t v_hasIntCast_5374_; lean_object* v___x_5376_; uint8_t v_isShared_5377_; uint8_t v_isSharedCheck_5387_; 
v_vars_5369_ = lean_ctor_get(v_toRingState_5354_, 0);
v_varMap_5370_ = lean_ctor_get(v_toRingState_5354_, 1);
v_denote_5371_ = lean_ctor_get(v_toRingState_5354_, 2);
v_natCastSet_5372_ = lean_ctor_get(v_toRingState_5354_, 3);
v_natCasts_5373_ = lean_ctor_get(v_toRingState_5354_, 4);
v_hasIntCast_5374_ = lean_ctor_get_uint8(v_toRingState_5354_, sizeof(void*)*5);
v_isSharedCheck_5387_ = !lean_is_exclusive(v_toRingState_5354_);
if (v_isSharedCheck_5387_ == 0)
{
v___x_5376_ = v_toRingState_5354_;
v_isShared_5377_ = v_isSharedCheck_5387_;
goto v_resetjp_5375_;
}
else
{
lean_inc(v_natCasts_5373_);
lean_inc(v_natCastSet_5372_);
lean_inc(v_denote_5371_);
lean_inc(v_varMap_5370_);
lean_inc(v_vars_5369_);
lean_dec(v_toRingState_5354_);
v___x_5376_ = lean_box(0);
v_isShared_5377_ = v_isSharedCheck_5387_;
goto v_resetjp_5375_;
}
v_resetjp_5375_:
{
lean_object* v___x_5378_; lean_object* v___x_5380_; 
lean_inc_ref(v_val_5352_);
lean_inc_ref(v_e_5351_);
v___x_5378_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_5371_, v_e_5351_, v_val_5352_);
if (v_isShared_5377_ == 0)
{
lean_ctor_set(v___x_5376_, 2, v___x_5378_);
v___x_5380_ = v___x_5376_;
goto v_reusejp_5379_;
}
else
{
lean_object* v_reuseFailAlloc_5386_; 
v_reuseFailAlloc_5386_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5386_, 0, v_vars_5369_);
lean_ctor_set(v_reuseFailAlloc_5386_, 1, v_varMap_5370_);
lean_ctor_set(v_reuseFailAlloc_5386_, 2, v___x_5378_);
lean_ctor_set(v_reuseFailAlloc_5386_, 3, v_natCastSet_5372_);
lean_ctor_set(v_reuseFailAlloc_5386_, 4, v_natCasts_5373_);
lean_ctor_set_uint8(v_reuseFailAlloc_5386_, sizeof(void*)*5, v_hasIntCast_5374_);
v___x_5380_ = v_reuseFailAlloc_5386_;
goto v_reusejp_5379_;
}
v_reusejp_5379_:
{
lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5384_; 
v___x_5381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5381_, 0, v_e_5351_);
lean_ctor_set(v___x_5381_, 1, v_val_5352_);
v___x_5382_ = l_Lean_PersistentArray_push___redArg(v_denoteEntries_5355_, v___x_5381_);
if (v_isShared_5368_ == 0)
{
lean_ctor_set(v___x_5367_, 1, v___x_5382_);
lean_ctor_set(v___x_5367_, 0, v___x_5380_);
v___x_5384_ = v___x_5367_;
goto v_reusejp_5383_;
}
else
{
lean_object* v_reuseFailAlloc_5385_; 
v_reuseFailAlloc_5385_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_5385_, 0, v___x_5380_);
lean_ctor_set(v_reuseFailAlloc_5385_, 1, v___x_5382_);
lean_ctor_set(v_reuseFailAlloc_5385_, 2, v_nextId_5356_);
lean_ctor_set(v_reuseFailAlloc_5385_, 3, v_steps_5357_);
lean_ctor_set(v_reuseFailAlloc_5385_, 4, v_queue_5358_);
lean_ctor_set(v_reuseFailAlloc_5385_, 5, v_basis_5359_);
lean_ctor_set(v_reuseFailAlloc_5385_, 6, v_diseqs_5360_);
lean_ctor_set(v_reuseFailAlloc_5385_, 7, v_invSet_5362_);
lean_ctor_set(v_reuseFailAlloc_5385_, 8, v_powIdentityVarCount_5363_);
lean_ctor_set(v_reuseFailAlloc_5385_, 9, v_numEq0_x3f_5364_);
lean_ctor_set_uint8(v_reuseFailAlloc_5385_, sizeof(void*)*10, v_recheck_5361_);
lean_ctor_set_uint8(v_reuseFailAlloc_5385_, sizeof(void*)*10 + 1, v_numEq0Updated_5365_);
v___x_5384_ = v_reuseFailAlloc_5385_;
goto v_reusejp_5383_;
}
v_reusejp_5383_:
{
return v___x_5384_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1(lean_object* v_e_5389_, lean_object* v_val_5390_, lean_object* v_s_5391_){
_start:
{
lean_object* v_denote_5392_; lean_object* v_vars_5393_; lean_object* v_varMap_5394_; lean_object* v___x_5396_; uint8_t v_isShared_5397_; uint8_t v_isSharedCheck_5402_; 
v_denote_5392_ = lean_ctor_get(v_s_5391_, 0);
v_vars_5393_ = lean_ctor_get(v_s_5391_, 1);
v_varMap_5394_ = lean_ctor_get(v_s_5391_, 2);
v_isSharedCheck_5402_ = !lean_is_exclusive(v_s_5391_);
if (v_isSharedCheck_5402_ == 0)
{
v___x_5396_ = v_s_5391_;
v_isShared_5397_ = v_isSharedCheck_5402_;
goto v_resetjp_5395_;
}
else
{
lean_inc(v_varMap_5394_);
lean_inc(v_vars_5393_);
lean_inc(v_denote_5392_);
lean_dec(v_s_5391_);
v___x_5396_ = lean_box(0);
v_isShared_5397_ = v_isSharedCheck_5402_;
goto v_resetjp_5395_;
}
v_resetjp_5395_:
{
lean_object* v___x_5398_; lean_object* v___x_5400_; 
v___x_5398_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_5392_, v_e_5389_, v_val_5390_);
if (v_isShared_5397_ == 0)
{
lean_ctor_set(v___x_5396_, 0, v___x_5398_);
v___x_5400_ = v___x_5396_;
goto v_reusejp_5399_;
}
else
{
lean_object* v_reuseFailAlloc_5401_; 
v_reuseFailAlloc_5401_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5401_, 0, v___x_5398_);
lean_ctor_set(v_reuseFailAlloc_5401_, 1, v_vars_5393_);
lean_ctor_set(v_reuseFailAlloc_5401_, 2, v_varMap_5394_);
v___x_5400_ = v_reuseFailAlloc_5401_;
goto v_reusejp_5399_;
}
v_reusejp_5399_:
{
return v___x_5400_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2(lean_object* v_e_5403_, lean_object* v_val_5404_, lean_object* v_s_5405_){
_start:
{
lean_object* v_vars_5406_; lean_object* v_varMap_5407_; lean_object* v_denote_5408_; lean_object* v_natCastSet_5409_; lean_object* v_natCasts_5410_; uint8_t v_hasIntCast_5411_; lean_object* v___x_5413_; uint8_t v_isShared_5414_; uint8_t v_isSharedCheck_5419_; 
v_vars_5406_ = lean_ctor_get(v_s_5405_, 0);
v_varMap_5407_ = lean_ctor_get(v_s_5405_, 1);
v_denote_5408_ = lean_ctor_get(v_s_5405_, 2);
v_natCastSet_5409_ = lean_ctor_get(v_s_5405_, 3);
v_natCasts_5410_ = lean_ctor_get(v_s_5405_, 4);
v_hasIntCast_5411_ = lean_ctor_get_uint8(v_s_5405_, sizeof(void*)*5);
v_isSharedCheck_5419_ = !lean_is_exclusive(v_s_5405_);
if (v_isSharedCheck_5419_ == 0)
{
v___x_5413_ = v_s_5405_;
v_isShared_5414_ = v_isSharedCheck_5419_;
goto v_resetjp_5412_;
}
else
{
lean_inc(v_natCasts_5410_);
lean_inc(v_natCastSet_5409_);
lean_inc(v_denote_5408_);
lean_inc(v_varMap_5407_);
lean_inc(v_vars_5406_);
lean_dec(v_s_5405_);
v___x_5413_ = lean_box(0);
v_isShared_5414_ = v_isSharedCheck_5419_;
goto v_resetjp_5412_;
}
v_resetjp_5412_:
{
lean_object* v___x_5415_; lean_object* v___x_5417_; 
v___x_5415_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_5408_, v_e_5403_, v_val_5404_);
if (v_isShared_5414_ == 0)
{
lean_ctor_set(v___x_5413_, 2, v___x_5415_);
v___x_5417_ = v___x_5413_;
goto v_reusejp_5416_;
}
else
{
lean_object* v_reuseFailAlloc_5418_; 
v_reuseFailAlloc_5418_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5418_, 0, v_vars_5406_);
lean_ctor_set(v_reuseFailAlloc_5418_, 1, v_varMap_5407_);
lean_ctor_set(v_reuseFailAlloc_5418_, 2, v___x_5415_);
lean_ctor_set(v_reuseFailAlloc_5418_, 3, v_natCastSet_5409_);
lean_ctor_set(v_reuseFailAlloc_5418_, 4, v_natCasts_5410_);
lean_ctor_set_uint8(v_reuseFailAlloc_5418_, sizeof(void*)*5, v_hasIntCast_5411_);
v___x_5417_ = v_reuseFailAlloc_5418_;
goto v_reusejp_5416_;
}
v_reusejp_5416_:
{
return v___x_5417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(lean_object* v_cls_5420_, lean_object* v_msg_5421_, lean_object* v___y_5422_, lean_object* v___y_5423_, lean_object* v___y_5424_, lean_object* v___y_5425_){
_start:
{
lean_object* v_ref_5427_; lean_object* v___x_5428_; lean_object* v_a_5429_; lean_object* v___x_5431_; uint8_t v_isShared_5432_; uint8_t v_isSharedCheck_5474_; 
v_ref_5427_ = lean_ctor_get(v___y_5424_, 2);
v___x_5428_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5421_, v___y_5422_, v___y_5423_, v___y_5424_, v___y_5425_);
v_a_5429_ = lean_ctor_get(v___x_5428_, 0);
v_isSharedCheck_5474_ = !lean_is_exclusive(v___x_5428_);
if (v_isSharedCheck_5474_ == 0)
{
v___x_5431_ = v___x_5428_;
v_isShared_5432_ = v_isSharedCheck_5474_;
goto v_resetjp_5430_;
}
else
{
lean_inc(v_a_5429_);
lean_dec(v___x_5428_);
v___x_5431_ = lean_box(0);
v_isShared_5432_ = v_isSharedCheck_5474_;
goto v_resetjp_5430_;
}
v_resetjp_5430_:
{
lean_object* v___x_5433_; lean_object* v_traceState_5434_; lean_object* v_env_5435_; lean_object* v_nextMacroScope_5436_; lean_object* v_ngen_5437_; lean_object* v_auxDeclNGen_5438_; lean_object* v_cache_5439_; lean_object* v_recordedDeps_5440_; lean_object* v_messages_5441_; lean_object* v_infoState_5442_; lean_object* v_snapshotTasks_5443_; lean_object* v___x_5445_; uint8_t v_isShared_5446_; uint8_t v_isSharedCheck_5473_; 
v___x_5433_ = lean_st_ref_take(v___y_5425_);
v_traceState_5434_ = lean_ctor_get(v___x_5433_, 4);
v_env_5435_ = lean_ctor_get(v___x_5433_, 0);
v_nextMacroScope_5436_ = lean_ctor_get(v___x_5433_, 1);
v_ngen_5437_ = lean_ctor_get(v___x_5433_, 2);
v_auxDeclNGen_5438_ = lean_ctor_get(v___x_5433_, 3);
v_cache_5439_ = lean_ctor_get(v___x_5433_, 5);
v_recordedDeps_5440_ = lean_ctor_get(v___x_5433_, 6);
v_messages_5441_ = lean_ctor_get(v___x_5433_, 7);
v_infoState_5442_ = lean_ctor_get(v___x_5433_, 8);
v_snapshotTasks_5443_ = lean_ctor_get(v___x_5433_, 9);
v_isSharedCheck_5473_ = !lean_is_exclusive(v___x_5433_);
if (v_isSharedCheck_5473_ == 0)
{
v___x_5445_ = v___x_5433_;
v_isShared_5446_ = v_isSharedCheck_5473_;
goto v_resetjp_5444_;
}
else
{
lean_inc(v_snapshotTasks_5443_);
lean_inc(v_infoState_5442_);
lean_inc(v_messages_5441_);
lean_inc(v_recordedDeps_5440_);
lean_inc(v_cache_5439_);
lean_inc(v_traceState_5434_);
lean_inc(v_auxDeclNGen_5438_);
lean_inc(v_ngen_5437_);
lean_inc(v_nextMacroScope_5436_);
lean_inc(v_env_5435_);
lean_dec(v___x_5433_);
v___x_5445_ = lean_box(0);
v_isShared_5446_ = v_isSharedCheck_5473_;
goto v_resetjp_5444_;
}
v_resetjp_5444_:
{
uint64_t v_tid_5447_; lean_object* v_traces_5448_; lean_object* v___x_5450_; uint8_t v_isShared_5451_; uint8_t v_isSharedCheck_5472_; 
v_tid_5447_ = lean_ctor_get_uint64(v_traceState_5434_, sizeof(void*)*1);
v_traces_5448_ = lean_ctor_get(v_traceState_5434_, 0);
v_isSharedCheck_5472_ = !lean_is_exclusive(v_traceState_5434_);
if (v_isSharedCheck_5472_ == 0)
{
v___x_5450_ = v_traceState_5434_;
v_isShared_5451_ = v_isSharedCheck_5472_;
goto v_resetjp_5449_;
}
else
{
lean_inc(v_traces_5448_);
lean_dec(v_traceState_5434_);
v___x_5450_ = lean_box(0);
v_isShared_5451_ = v_isSharedCheck_5472_;
goto v_resetjp_5449_;
}
v_resetjp_5449_:
{
lean_object* v___x_5452_; lean_object* v___x_5453_; double v___x_5454_; uint8_t v___x_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; lean_object* v___x_5458_; lean_object* v___x_5459_; lean_object* v___x_5460_; lean_object* v___x_5461_; lean_object* v___x_5463_; 
v___x_5452_ = lean_box(0);
v___x_5453_ = lean_box(0);
v___x_5454_ = lean_float_of_bits(0ULL);
v___x_5455_ = 0;
v___x_5456_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_5457_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5457_, 0, v_cls_5420_);
lean_ctor_set(v___x_5457_, 1, v___x_5453_);
lean_ctor_set(v___x_5457_, 2, v___x_5456_);
lean_ctor_set_float(v___x_5457_, sizeof(void*)*3, v___x_5454_);
lean_ctor_set_float(v___x_5457_, sizeof(void*)*3 + 8, v___x_5454_);
lean_ctor_set_uint8(v___x_5457_, sizeof(void*)*3 + 16, v___x_5455_);
v___x_5458_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_5459_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5459_, 0, v___x_5457_);
lean_ctor_set(v___x_5459_, 1, v_a_5429_);
lean_ctor_set(v___x_5459_, 2, v___x_5458_);
lean_inc(v_ref_5427_);
v___x_5460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5460_, 0, v_ref_5427_);
lean_ctor_set(v___x_5460_, 1, v___x_5459_);
v___x_5461_ = l_Lean_PersistentArray_push___redArg(v_traces_5448_, v___x_5460_);
if (v_isShared_5451_ == 0)
{
lean_ctor_set(v___x_5450_, 0, v___x_5461_);
v___x_5463_ = v___x_5450_;
goto v_reusejp_5462_;
}
else
{
lean_object* v_reuseFailAlloc_5471_; 
v_reuseFailAlloc_5471_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5471_, 0, v___x_5461_);
lean_ctor_set_uint64(v_reuseFailAlloc_5471_, sizeof(void*)*1, v_tid_5447_);
v___x_5463_ = v_reuseFailAlloc_5471_;
goto v_reusejp_5462_;
}
v_reusejp_5462_:
{
lean_object* v___x_5465_; 
if (v_isShared_5446_ == 0)
{
lean_ctor_set(v___x_5445_, 4, v___x_5463_);
v___x_5465_ = v___x_5445_;
goto v_reusejp_5464_;
}
else
{
lean_object* v_reuseFailAlloc_5470_; 
v_reuseFailAlloc_5470_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5470_, 0, v_env_5435_);
lean_ctor_set(v_reuseFailAlloc_5470_, 1, v_nextMacroScope_5436_);
lean_ctor_set(v_reuseFailAlloc_5470_, 2, v_ngen_5437_);
lean_ctor_set(v_reuseFailAlloc_5470_, 3, v_auxDeclNGen_5438_);
lean_ctor_set(v_reuseFailAlloc_5470_, 4, v___x_5463_);
lean_ctor_set(v_reuseFailAlloc_5470_, 5, v_cache_5439_);
lean_ctor_set(v_reuseFailAlloc_5470_, 6, v_recordedDeps_5440_);
lean_ctor_set(v_reuseFailAlloc_5470_, 7, v_messages_5441_);
lean_ctor_set(v_reuseFailAlloc_5470_, 8, v_infoState_5442_);
lean_ctor_set(v_reuseFailAlloc_5470_, 9, v_snapshotTasks_5443_);
v___x_5465_ = v_reuseFailAlloc_5470_;
goto v_reusejp_5464_;
}
v_reusejp_5464_:
{
lean_object* v___x_5466_; lean_object* v___x_5468_; 
v___x_5466_ = lean_st_ref_put(v___y_5425_, v___x_5465_);
if (v_isShared_5432_ == 0)
{
lean_ctor_set(v___x_5431_, 0, v___x_5452_);
v___x_5468_ = v___x_5431_;
goto v_reusejp_5467_;
}
else
{
lean_object* v_reuseFailAlloc_5469_; 
v_reuseFailAlloc_5469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5469_, 0, v___x_5452_);
v___x_5468_ = v_reuseFailAlloc_5469_;
goto v_reusejp_5467_;
}
v_reusejp_5467_:
{
return v___x_5468_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg___boxed(lean_object* v_cls_5475_, lean_object* v_msg_5476_, lean_object* v___y_5477_, lean_object* v___y_5478_, lean_object* v___y_5479_, lean_object* v___y_5480_, lean_object* v___y_5481_){
_start:
{
lean_object* v_res_5482_; 
v_res_5482_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v_cls_5475_, v_msg_5476_, v___y_5477_, v___y_5478_, v___y_5479_, v___y_5480_);
lean_dec(v___y_5480_);
lean_dec_ref(v___y_5479_);
lean_dec(v___y_5478_);
lean_dec_ref(v___y_5477_);
return v_res_5482_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(lean_object* v_cls_5483_, lean_object* v_msg_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_, lean_object* v___y_5487_, lean_object* v___y_5488_){
_start:
{
lean_object* v_ref_5490_; lean_object* v___x_5491_; lean_object* v_a_5492_; lean_object* v___x_5494_; uint8_t v_isShared_5495_; uint8_t v_isSharedCheck_5537_; 
v_ref_5490_ = lean_ctor_get(v___y_5487_, 2);
v___x_5491_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5484_, v___y_5485_, v___y_5486_, v___y_5487_, v___y_5488_);
v_a_5492_ = lean_ctor_get(v___x_5491_, 0);
v_isSharedCheck_5537_ = !lean_is_exclusive(v___x_5491_);
if (v_isSharedCheck_5537_ == 0)
{
v___x_5494_ = v___x_5491_;
v_isShared_5495_ = v_isSharedCheck_5537_;
goto v_resetjp_5493_;
}
else
{
lean_inc(v_a_5492_);
lean_dec(v___x_5491_);
v___x_5494_ = lean_box(0);
v_isShared_5495_ = v_isSharedCheck_5537_;
goto v_resetjp_5493_;
}
v_resetjp_5493_:
{
lean_object* v___x_5496_; lean_object* v_traceState_5497_; lean_object* v_env_5498_; lean_object* v_nextMacroScope_5499_; lean_object* v_ngen_5500_; lean_object* v_auxDeclNGen_5501_; lean_object* v_cache_5502_; lean_object* v_recordedDeps_5503_; lean_object* v_messages_5504_; lean_object* v_infoState_5505_; lean_object* v_snapshotTasks_5506_; lean_object* v___x_5508_; uint8_t v_isShared_5509_; uint8_t v_isSharedCheck_5536_; 
v___x_5496_ = lean_st_ref_take(v___y_5488_);
v_traceState_5497_ = lean_ctor_get(v___x_5496_, 4);
v_env_5498_ = lean_ctor_get(v___x_5496_, 0);
v_nextMacroScope_5499_ = lean_ctor_get(v___x_5496_, 1);
v_ngen_5500_ = lean_ctor_get(v___x_5496_, 2);
v_auxDeclNGen_5501_ = lean_ctor_get(v___x_5496_, 3);
v_cache_5502_ = lean_ctor_get(v___x_5496_, 5);
v_recordedDeps_5503_ = lean_ctor_get(v___x_5496_, 6);
v_messages_5504_ = lean_ctor_get(v___x_5496_, 7);
v_infoState_5505_ = lean_ctor_get(v___x_5496_, 8);
v_snapshotTasks_5506_ = lean_ctor_get(v___x_5496_, 9);
v_isSharedCheck_5536_ = !lean_is_exclusive(v___x_5496_);
if (v_isSharedCheck_5536_ == 0)
{
v___x_5508_ = v___x_5496_;
v_isShared_5509_ = v_isSharedCheck_5536_;
goto v_resetjp_5507_;
}
else
{
lean_inc(v_snapshotTasks_5506_);
lean_inc(v_infoState_5505_);
lean_inc(v_messages_5504_);
lean_inc(v_recordedDeps_5503_);
lean_inc(v_cache_5502_);
lean_inc(v_traceState_5497_);
lean_inc(v_auxDeclNGen_5501_);
lean_inc(v_ngen_5500_);
lean_inc(v_nextMacroScope_5499_);
lean_inc(v_env_5498_);
lean_dec(v___x_5496_);
v___x_5508_ = lean_box(0);
v_isShared_5509_ = v_isSharedCheck_5536_;
goto v_resetjp_5507_;
}
v_resetjp_5507_:
{
uint64_t v_tid_5510_; lean_object* v_traces_5511_; lean_object* v___x_5513_; uint8_t v_isShared_5514_; uint8_t v_isSharedCheck_5535_; 
v_tid_5510_ = lean_ctor_get_uint64(v_traceState_5497_, sizeof(void*)*1);
v_traces_5511_ = lean_ctor_get(v_traceState_5497_, 0);
v_isSharedCheck_5535_ = !lean_is_exclusive(v_traceState_5497_);
if (v_isSharedCheck_5535_ == 0)
{
v___x_5513_ = v_traceState_5497_;
v_isShared_5514_ = v_isSharedCheck_5535_;
goto v_resetjp_5512_;
}
else
{
lean_inc(v_traces_5511_);
lean_dec(v_traceState_5497_);
v___x_5513_ = lean_box(0);
v_isShared_5514_ = v_isSharedCheck_5535_;
goto v_resetjp_5512_;
}
v_resetjp_5512_:
{
lean_object* v___x_5515_; lean_object* v___x_5516_; double v___x_5517_; uint8_t v___x_5518_; lean_object* v___x_5519_; lean_object* v___x_5520_; lean_object* v___x_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5526_; 
v___x_5515_ = lean_box(0);
v___x_5516_ = lean_box(0);
v___x_5517_ = lean_float_of_bits(0ULL);
v___x_5518_ = 0;
v___x_5519_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_5520_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5520_, 0, v_cls_5483_);
lean_ctor_set(v___x_5520_, 1, v___x_5516_);
lean_ctor_set(v___x_5520_, 2, v___x_5519_);
lean_ctor_set_float(v___x_5520_, sizeof(void*)*3, v___x_5517_);
lean_ctor_set_float(v___x_5520_, sizeof(void*)*3 + 8, v___x_5517_);
lean_ctor_set_uint8(v___x_5520_, sizeof(void*)*3 + 16, v___x_5518_);
v___x_5521_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_5522_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5522_, 0, v___x_5520_);
lean_ctor_set(v___x_5522_, 1, v_a_5492_);
lean_ctor_set(v___x_5522_, 2, v___x_5521_);
lean_inc(v_ref_5490_);
v___x_5523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5523_, 0, v_ref_5490_);
lean_ctor_set(v___x_5523_, 1, v___x_5522_);
v___x_5524_ = l_Lean_PersistentArray_push___redArg(v_traces_5511_, v___x_5523_);
if (v_isShared_5514_ == 0)
{
lean_ctor_set(v___x_5513_, 0, v___x_5524_);
v___x_5526_ = v___x_5513_;
goto v_reusejp_5525_;
}
else
{
lean_object* v_reuseFailAlloc_5534_; 
v_reuseFailAlloc_5534_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5534_, 0, v___x_5524_);
lean_ctor_set_uint64(v_reuseFailAlloc_5534_, sizeof(void*)*1, v_tid_5510_);
v___x_5526_ = v_reuseFailAlloc_5534_;
goto v_reusejp_5525_;
}
v_reusejp_5525_:
{
lean_object* v___x_5528_; 
if (v_isShared_5509_ == 0)
{
lean_ctor_set(v___x_5508_, 4, v___x_5526_);
v___x_5528_ = v___x_5508_;
goto v_reusejp_5527_;
}
else
{
lean_object* v_reuseFailAlloc_5533_; 
v_reuseFailAlloc_5533_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5533_, 0, v_env_5498_);
lean_ctor_set(v_reuseFailAlloc_5533_, 1, v_nextMacroScope_5499_);
lean_ctor_set(v_reuseFailAlloc_5533_, 2, v_ngen_5500_);
lean_ctor_set(v_reuseFailAlloc_5533_, 3, v_auxDeclNGen_5501_);
lean_ctor_set(v_reuseFailAlloc_5533_, 4, v___x_5526_);
lean_ctor_set(v_reuseFailAlloc_5533_, 5, v_cache_5502_);
lean_ctor_set(v_reuseFailAlloc_5533_, 6, v_recordedDeps_5503_);
lean_ctor_set(v_reuseFailAlloc_5533_, 7, v_messages_5504_);
lean_ctor_set(v_reuseFailAlloc_5533_, 8, v_infoState_5505_);
lean_ctor_set(v_reuseFailAlloc_5533_, 9, v_snapshotTasks_5506_);
v___x_5528_ = v_reuseFailAlloc_5533_;
goto v_reusejp_5527_;
}
v_reusejp_5527_:
{
lean_object* v___x_5529_; lean_object* v___x_5531_; 
v___x_5529_ = lean_st_ref_put(v___y_5488_, v___x_5528_);
if (v_isShared_5495_ == 0)
{
lean_ctor_set(v___x_5494_, 0, v___x_5515_);
v___x_5531_ = v___x_5494_;
goto v_reusejp_5530_;
}
else
{
lean_object* v_reuseFailAlloc_5532_; 
v_reuseFailAlloc_5532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5532_, 0, v___x_5515_);
v___x_5531_ = v_reuseFailAlloc_5532_;
goto v_reusejp_5530_;
}
v_reusejp_5530_:
{
return v___x_5531_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg___boxed(lean_object* v_cls_5538_, lean_object* v_msg_5539_, lean_object* v___y_5540_, lean_object* v___y_5541_, lean_object* v___y_5542_, lean_object* v___y_5543_, lean_object* v___y_5544_){
_start:
{
lean_object* v_res_5545_; 
v_res_5545_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v_cls_5538_, v_msg_5539_, v___y_5540_, v___y_5541_, v___y_5542_, v___y_5543_);
lean_dec(v___y_5543_);
lean_dec_ref(v___y_5542_);
lean_dec(v___y_5541_);
lean_dec_ref(v___y_5540_);
return v_res_5545_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(lean_object* v_cls_5546_, lean_object* v_msg_5547_, lean_object* v___y_5548_, lean_object* v___y_5549_, lean_object* v___y_5550_, lean_object* v___y_5551_){
_start:
{
lean_object* v_ref_5553_; lean_object* v___x_5554_; lean_object* v_a_5555_; lean_object* v___x_5557_; uint8_t v_isShared_5558_; uint8_t v_isSharedCheck_5600_; 
v_ref_5553_ = lean_ctor_get(v___y_5550_, 2);
v___x_5554_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5547_, v___y_5548_, v___y_5549_, v___y_5550_, v___y_5551_);
v_a_5555_ = lean_ctor_get(v___x_5554_, 0);
v_isSharedCheck_5600_ = !lean_is_exclusive(v___x_5554_);
if (v_isSharedCheck_5600_ == 0)
{
v___x_5557_ = v___x_5554_;
v_isShared_5558_ = v_isSharedCheck_5600_;
goto v_resetjp_5556_;
}
else
{
lean_inc(v_a_5555_);
lean_dec(v___x_5554_);
v___x_5557_ = lean_box(0);
v_isShared_5558_ = v_isSharedCheck_5600_;
goto v_resetjp_5556_;
}
v_resetjp_5556_:
{
lean_object* v___x_5559_; lean_object* v_traceState_5560_; lean_object* v_env_5561_; lean_object* v_nextMacroScope_5562_; lean_object* v_ngen_5563_; lean_object* v_auxDeclNGen_5564_; lean_object* v_cache_5565_; lean_object* v_recordedDeps_5566_; lean_object* v_messages_5567_; lean_object* v_infoState_5568_; lean_object* v_snapshotTasks_5569_; lean_object* v___x_5571_; uint8_t v_isShared_5572_; uint8_t v_isSharedCheck_5599_; 
v___x_5559_ = lean_st_ref_take(v___y_5551_);
v_traceState_5560_ = lean_ctor_get(v___x_5559_, 4);
v_env_5561_ = lean_ctor_get(v___x_5559_, 0);
v_nextMacroScope_5562_ = lean_ctor_get(v___x_5559_, 1);
v_ngen_5563_ = lean_ctor_get(v___x_5559_, 2);
v_auxDeclNGen_5564_ = lean_ctor_get(v___x_5559_, 3);
v_cache_5565_ = lean_ctor_get(v___x_5559_, 5);
v_recordedDeps_5566_ = lean_ctor_get(v___x_5559_, 6);
v_messages_5567_ = lean_ctor_get(v___x_5559_, 7);
v_infoState_5568_ = lean_ctor_get(v___x_5559_, 8);
v_snapshotTasks_5569_ = lean_ctor_get(v___x_5559_, 9);
v_isSharedCheck_5599_ = !lean_is_exclusive(v___x_5559_);
if (v_isSharedCheck_5599_ == 0)
{
v___x_5571_ = v___x_5559_;
v_isShared_5572_ = v_isSharedCheck_5599_;
goto v_resetjp_5570_;
}
else
{
lean_inc(v_snapshotTasks_5569_);
lean_inc(v_infoState_5568_);
lean_inc(v_messages_5567_);
lean_inc(v_recordedDeps_5566_);
lean_inc(v_cache_5565_);
lean_inc(v_traceState_5560_);
lean_inc(v_auxDeclNGen_5564_);
lean_inc(v_ngen_5563_);
lean_inc(v_nextMacroScope_5562_);
lean_inc(v_env_5561_);
lean_dec(v___x_5559_);
v___x_5571_ = lean_box(0);
v_isShared_5572_ = v_isSharedCheck_5599_;
goto v_resetjp_5570_;
}
v_resetjp_5570_:
{
uint64_t v_tid_5573_; lean_object* v_traces_5574_; lean_object* v___x_5576_; uint8_t v_isShared_5577_; uint8_t v_isSharedCheck_5598_; 
v_tid_5573_ = lean_ctor_get_uint64(v_traceState_5560_, sizeof(void*)*1);
v_traces_5574_ = lean_ctor_get(v_traceState_5560_, 0);
v_isSharedCheck_5598_ = !lean_is_exclusive(v_traceState_5560_);
if (v_isSharedCheck_5598_ == 0)
{
v___x_5576_ = v_traceState_5560_;
v_isShared_5577_ = v_isSharedCheck_5598_;
goto v_resetjp_5575_;
}
else
{
lean_inc(v_traces_5574_);
lean_dec(v_traceState_5560_);
v___x_5576_ = lean_box(0);
v_isShared_5577_ = v_isSharedCheck_5598_;
goto v_resetjp_5575_;
}
v_resetjp_5575_:
{
lean_object* v___x_5578_; lean_object* v___x_5579_; double v___x_5580_; uint8_t v___x_5581_; lean_object* v___x_5582_; lean_object* v___x_5583_; lean_object* v___x_5584_; lean_object* v___x_5585_; lean_object* v___x_5586_; lean_object* v___x_5587_; lean_object* v___x_5589_; 
v___x_5578_ = lean_box(0);
v___x_5579_ = lean_box(0);
v___x_5580_ = lean_float_of_bits(0ULL);
v___x_5581_ = 0;
v___x_5582_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0));
v___x_5583_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5583_, 0, v_cls_5546_);
lean_ctor_set(v___x_5583_, 1, v___x_5579_);
lean_ctor_set(v___x_5583_, 2, v___x_5582_);
lean_ctor_set_float(v___x_5583_, sizeof(void*)*3, v___x_5580_);
lean_ctor_set_float(v___x_5583_, sizeof(void*)*3 + 8, v___x_5580_);
lean_ctor_set_uint8(v___x_5583_, sizeof(void*)*3 + 16, v___x_5581_);
v___x_5584_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_5585_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5585_, 0, v___x_5583_);
lean_ctor_set(v___x_5585_, 1, v_a_5555_);
lean_ctor_set(v___x_5585_, 2, v___x_5584_);
lean_inc(v_ref_5553_);
v___x_5586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5586_, 0, v_ref_5553_);
lean_ctor_set(v___x_5586_, 1, v___x_5585_);
v___x_5587_ = l_Lean_PersistentArray_push___redArg(v_traces_5574_, v___x_5586_);
if (v_isShared_5577_ == 0)
{
lean_ctor_set(v___x_5576_, 0, v___x_5587_);
v___x_5589_ = v___x_5576_;
goto v_reusejp_5588_;
}
else
{
lean_object* v_reuseFailAlloc_5597_; 
v_reuseFailAlloc_5597_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5597_, 0, v___x_5587_);
lean_ctor_set_uint64(v_reuseFailAlloc_5597_, sizeof(void*)*1, v_tid_5573_);
v___x_5589_ = v_reuseFailAlloc_5597_;
goto v_reusejp_5588_;
}
v_reusejp_5588_:
{
lean_object* v___x_5591_; 
if (v_isShared_5572_ == 0)
{
lean_ctor_set(v___x_5571_, 4, v___x_5589_);
v___x_5591_ = v___x_5571_;
goto v_reusejp_5590_;
}
else
{
lean_object* v_reuseFailAlloc_5596_; 
v_reuseFailAlloc_5596_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5596_, 0, v_env_5561_);
lean_ctor_set(v_reuseFailAlloc_5596_, 1, v_nextMacroScope_5562_);
lean_ctor_set(v_reuseFailAlloc_5596_, 2, v_ngen_5563_);
lean_ctor_set(v_reuseFailAlloc_5596_, 3, v_auxDeclNGen_5564_);
lean_ctor_set(v_reuseFailAlloc_5596_, 4, v___x_5589_);
lean_ctor_set(v_reuseFailAlloc_5596_, 5, v_cache_5565_);
lean_ctor_set(v_reuseFailAlloc_5596_, 6, v_recordedDeps_5566_);
lean_ctor_set(v_reuseFailAlloc_5596_, 7, v_messages_5567_);
lean_ctor_set(v_reuseFailAlloc_5596_, 8, v_infoState_5568_);
lean_ctor_set(v_reuseFailAlloc_5596_, 9, v_snapshotTasks_5569_);
v___x_5591_ = v_reuseFailAlloc_5596_;
goto v_reusejp_5590_;
}
v_reusejp_5590_:
{
lean_object* v___x_5592_; lean_object* v___x_5594_; 
v___x_5592_ = lean_st_ref_put(v___y_5551_, v___x_5591_);
if (v_isShared_5558_ == 0)
{
lean_ctor_set(v___x_5557_, 0, v___x_5578_);
v___x_5594_ = v___x_5557_;
goto v_reusejp_5593_;
}
else
{
lean_object* v_reuseFailAlloc_5595_; 
v_reuseFailAlloc_5595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5595_, 0, v___x_5578_);
v___x_5594_ = v_reuseFailAlloc_5595_;
goto v_reusejp_5593_;
}
v_reusejp_5593_:
{
return v___x_5594_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg___boxed(lean_object* v_cls_5601_, lean_object* v_msg_5602_, lean_object* v___y_5603_, lean_object* v___y_5604_, lean_object* v___y_5605_, lean_object* v___y_5606_, lean_object* v___y_5607_){
_start:
{
lean_object* v_res_5608_; 
v_res_5608_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v_cls_5601_, v_msg_5602_, v___y_5603_, v___y_5604_, v___y_5605_, v___y_5606_);
lean_dec(v___y_5606_);
lean_dec_ref(v___y_5605_);
lean_dec(v___y_5604_);
lean_dec_ref(v___y_5603_);
return v_res_5608_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2(void){
_start:
{
lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; 
v___x_5614_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5615_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7));
v___x_5616_ = l_Lean_Name_append(v___x_5615_, v___x_5614_);
return v___x_5616_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4(void){
_start:
{
lean_object* v___x_5618_; lean_object* v___x_5619_; 
v___x_5618_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__3));
v___x_5619_ = l_Lean_stringToMessageData(v___x_5618_);
return v___x_5619_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6(void){
_start:
{
lean_object* v___x_5621_; lean_object* v___x_5622_; 
v___x_5621_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__5));
v___x_5622_ = l_Lean_stringToMessageData(v___x_5621_);
return v___x_5622_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8(void){
_start:
{
lean_object* v___x_5624_; lean_object* v___x_5625_; 
v___x_5624_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__7));
v___x_5625_ = l_Lean_stringToMessageData(v___x_5624_);
return v___x_5625_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10(void){
_start:
{
lean_object* v___x_5627_; lean_object* v___x_5628_; 
v___x_5627_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__9));
v___x_5628_ = l_Lean_stringToMessageData(v___x_5627_);
return v___x_5628_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12(void){
_start:
{
lean_object* v___x_5630_; lean_object* v___x_5631_; 
v___x_5630_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__11));
v___x_5631_ = l_Lean_stringToMessageData(v___x_5630_);
return v___x_5631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize(lean_object* v_e_5632_, lean_object* v_parent_x3f_5633_, lean_object* v_a_5634_, lean_object* v_a_5635_, lean_object* v_a_5636_, lean_object* v_a_5637_, lean_object* v_a_5638_, lean_object* v_a_5639_, lean_object* v_a_5640_, lean_object* v_a_5641_, lean_object* v_a_5642_, lean_object* v_a_5643_){
_start:
{
lean_object* v___y_5646_; lean_object* v___y_5647_; lean_object* v___y_5648_; lean_object* v___y_5649_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v___y_5652_; lean_object* v___y_5653_; lean_object* v___y_5654_; lean_object* v___y_5655_; lean_object* v___y_5656_; lean_object* v___y_5657_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5674_; lean_object* v___y_5680_; lean_object* v___y_5681_; lean_object* v___y_5682_; lean_object* v___y_5683_; lean_object* v___y_5684_; lean_object* v___y_5685_; lean_object* v___y_5686_; lean_object* v___y_5687_; lean_object* v___y_5688_; lean_object* v___y_5689_; lean_object* v___y_5690_; lean_object* v___y_5691_; lean_object* v___y_5698_; lean_object* v___y_5699_; lean_object* v___y_5700_; lean_object* v___y_5701_; lean_object* v___y_5702_; lean_object* v___y_5703_; lean_object* v___y_5704_; lean_object* v___y_5705_; lean_object* v___y_5706_; lean_object* v___y_5707_; lean_object* v___y_5708_; lean_object* v___y_5709_; lean_object* v___x_5714_; 
v___x_5714_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_5636_);
if (lean_ptr_tag(v___x_5714_) == 0)
{
lean_object* v_a_5715_; lean_object* v___x_5717_; uint8_t v_isShared_5718_; uint8_t v_isSharedCheck_6045_; 
v_a_5715_ = lean_ctor_get(v___x_5714_, 0);
v_isSharedCheck_6045_ = !lean_is_exclusive(v___x_5714_);
if (v_isSharedCheck_6045_ == 0)
{
v___x_5717_ = v___x_5714_;
v_isShared_5718_ = v_isSharedCheck_6045_;
goto v_resetjp_5716_;
}
else
{
lean_inc(v_a_5715_);
lean_dec(v___x_5714_);
v___x_5717_ = lean_box(0);
v_isShared_5718_ = v_isSharedCheck_6045_;
goto v_resetjp_5716_;
}
v_resetjp_5716_:
{
uint8_t v_ring_5719_; 
v_ring_5719_ = lean_ctor_get_uint8(v_a_5715_, sizeof(void*)*19 + 23);
lean_dec(v_a_5715_);
if (v_ring_5719_ == 0)
{
lean_object* v___x_5720_; lean_object* v___x_5722_; 
lean_dec_ref(v_e_5632_);
v___x_5720_ = lean_box(0);
if (v_isShared_5718_ == 0)
{
lean_ctor_set(v___x_5717_, 0, v___x_5720_);
v___x_5722_ = v___x_5717_;
goto v_reusejp_5721_;
}
else
{
lean_object* v_reuseFailAlloc_5723_; 
v_reuseFailAlloc_5723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5723_, 0, v___x_5720_);
v___x_5722_ = v_reuseFailAlloc_5723_;
goto v_reusejp_5721_;
}
v_reusejp_5721_:
{
return v___x_5722_;
}
}
else
{
uint8_t v___x_5724_; 
v___x_5724_ = l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent(v_parent_x3f_5633_);
if (v___x_5724_ == 0)
{
lean_object* v___x_5725_; 
lean_del_object(v___x_5717_);
lean_inc_ref(v_e_5632_);
v___x_5725_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(v_e_5632_, v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5725_) == 0)
{
lean_object* v_a_5726_; lean_object* v___x_5728_; uint8_t v_isShared_5729_; uint8_t v_isSharedCheck_6032_; 
v_a_5726_ = lean_ctor_get(v___x_5725_, 0);
v_isSharedCheck_6032_ = !lean_is_exclusive(v___x_5725_);
if (v_isSharedCheck_6032_ == 0)
{
v___x_5728_ = v___x_5725_;
v_isShared_5729_ = v_isSharedCheck_6032_;
goto v_resetjp_5727_;
}
else
{
lean_inc(v_a_5726_);
lean_dec(v___x_5725_);
v___x_5728_ = lean_box(0);
v_isShared_5729_ = v_isSharedCheck_6032_;
goto v_resetjp_5727_;
}
v_resetjp_5727_:
{
uint8_t v___x_5730_; 
v___x_5730_ = lean_unbox(v_a_5726_);
lean_dec(v_a_5726_);
if (v___x_5730_ == 0)
{
lean_object* v___x_5731_; 
lean_del_object(v___x_5728_);
lean_inc_ref(v_e_5632_);
v___x_5731_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(v_e_5632_, v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5731_) == 0)
{
lean_object* v___x_5733_; uint8_t v_isShared_5734_; uint8_t v_isSharedCheck_6026_; 
v_isSharedCheck_6026_ = !lean_is_exclusive(v___x_5731_);
if (v_isSharedCheck_6026_ == 0)
{
lean_object* v_unused_6027_; 
v_unused_6027_ = lean_ctor_get(v___x_5731_, 0);
lean_dec(v_unused_6027_);
v___x_5733_ = v___x_5731_;
v_isShared_5734_ = v_isSharedCheck_6026_;
goto v_resetjp_5732_;
}
else
{
lean_dec(v___x_5731_);
v___x_5733_ = lean_box(0);
v_isShared_5734_ = v_isSharedCheck_6026_;
goto v_resetjp_5732_;
}
v_resetjp_5732_:
{
lean_object* v___x_5735_; 
v___x_5735_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(v_e_5632_);
if (lean_obj_tag(v___x_5735_) == 1)
{
lean_object* v_val_5736_; uint8_t v_a_5738_; uint8_t v___x_5996_; 
v_val_5736_ = lean_ctor_get(v___x_5735_, 0);
lean_inc(v_val_5736_);
lean_dec_ref_known(v___x_5735_, 1);
v___x_5996_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent(v_parent_x3f_5633_);
if (v___x_5996_ == 0)
{
uint8_t v___x_5997_; 
lean_del_object(v___x_5733_);
v___x_5997_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(v_parent_x3f_5633_);
if (v___x_5997_ == 0)
{
v_a_5738_ = v___x_5997_;
goto v___jp_5737_;
}
else
{
lean_object* v___x_5998_; 
lean_inc(v_val_5736_);
v___x_5998_ = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_val_5736_, v_a_5636_, v_a_5641_);
if (lean_ptr_tag(v___x_5998_) == 0)
{
lean_object* v_a_5999_; lean_object* v___x_6001_; uint8_t v_isShared_6002_; uint8_t v_isSharedCheck_6009_; 
v_a_5999_ = lean_ctor_get(v___x_5998_, 0);
v_isSharedCheck_6009_ = !lean_is_exclusive(v___x_5998_);
if (v_isSharedCheck_6009_ == 0)
{
v___x_6001_ = v___x_5998_;
v_isShared_6002_ = v_isSharedCheck_6009_;
goto v_resetjp_6000_;
}
else
{
lean_inc(v_a_5999_);
lean_dec(v___x_5998_);
v___x_6001_ = lean_box(0);
v_isShared_6002_ = v_isSharedCheck_6009_;
goto v_resetjp_6000_;
}
v_resetjp_6000_:
{
uint8_t v___x_6003_; 
v___x_6003_ = lean_unbox(v_a_5999_);
if (v___x_6003_ == 0)
{
uint8_t v___x_6004_; 
lean_del_object(v___x_6001_);
v___x_6004_ = lean_unbox(v_a_5999_);
lean_dec(v_a_5999_);
v_a_5738_ = v___x_6004_;
goto v___jp_5737_;
}
else
{
lean_object* v___x_6005_; lean_object* v___x_6007_; 
lean_dec(v_a_5999_);
lean_dec(v_val_5736_);
lean_dec_ref(v_e_5632_);
v___x_6005_ = lean_box(0);
if (v_isShared_6002_ == 0)
{
lean_ctor_set(v___x_6001_, 0, v___x_6005_);
v___x_6007_ = v___x_6001_;
goto v_reusejp_6006_;
}
else
{
lean_object* v_reuseFailAlloc_6008_; 
v_reuseFailAlloc_6008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6008_, 0, v___x_6005_);
v___x_6007_ = v_reuseFailAlloc_6008_;
goto v_reusejp_6006_;
}
v_reusejp_6006_:
{
return v___x_6007_;
}
}
}
}
else
{
lean_object* v_a_6010_; lean_object* v___x_6012_; uint8_t v_isShared_6013_; uint8_t v_isSharedCheck_6017_; 
lean_dec(v_val_5736_);
lean_dec_ref(v_e_5632_);
v_a_6010_ = lean_ctor_get(v___x_5998_, 0);
v_isSharedCheck_6017_ = !lean_is_exclusive(v___x_5998_);
if (v_isSharedCheck_6017_ == 0)
{
v___x_6012_ = v___x_5998_;
v_isShared_6013_ = v_isSharedCheck_6017_;
goto v_resetjp_6011_;
}
else
{
lean_inc(v_a_6010_);
lean_dec(v___x_5998_);
v___x_6012_ = lean_box(0);
v_isShared_6013_ = v_isSharedCheck_6017_;
goto v_resetjp_6011_;
}
v_resetjp_6011_:
{
lean_object* v___x_6015_; 
if (v_isShared_6013_ == 0)
{
v___x_6015_ = v___x_6012_;
goto v_reusejp_6014_;
}
else
{
lean_object* v_reuseFailAlloc_6016_; 
v_reuseFailAlloc_6016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6016_, 0, v_a_6010_);
v___x_6015_ = v_reuseFailAlloc_6016_;
goto v_reusejp_6014_;
}
v_reusejp_6014_:
{
return v___x_6015_;
}
}
}
}
}
else
{
lean_object* v___x_6018_; lean_object* v___x_6020_; 
lean_dec(v_val_5736_);
lean_dec_ref(v_e_5632_);
v___x_6018_ = lean_box(0);
if (v_isShared_5734_ == 0)
{
lean_ctor_set(v___x_5733_, 0, v___x_6018_);
v___x_6020_ = v___x_5733_;
goto v_reusejp_6019_;
}
else
{
lean_object* v_reuseFailAlloc_6021_; 
v_reuseFailAlloc_6021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6021_, 0, v___x_6018_);
v___x_6020_ = v_reuseFailAlloc_6021_;
goto v_reusejp_6019_;
}
v_reusejp_6019_:
{
return v___x_6020_;
}
}
v___jp_5737_:
{
lean_object* v___x_5739_; 
lean_inc(v_val_5736_);
v___x_5739_ = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_val_5736_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5739_) == 0)
{
lean_object* v_a_5740_; 
v_a_5740_ = lean_ctor_get(v___x_5739_, 0);
lean_inc(v_a_5740_);
lean_dec_ref_known(v___x_5739_, 1);
if (lean_obj_tag(v_a_5740_) == 1)
{
lean_object* v_val_5741_; lean_object* v___x_5742_; lean_object* v___x_5743_; 
lean_dec(v_val_5736_);
v_val_5741_ = lean_ctor_get(v_a_5740_, 0);
lean_inc_n(v_val_5741_, 2);
lean_dec_ref_known(v_a_5740_, 1);
v___x_5742_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5742_, 0, v_val_5741_);
lean_ctor_set_uint8(v___x_5742_, sizeof(void*)*1, v_a_5738_);
lean_inc_ref(v_e_5632_);
v___x_5743_ = l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(v_e_5632_, v_ring_5719_, v___x_5742_, v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5743_) == 0)
{
lean_object* v_a_5744_; lean_object* v___x_5746_; uint8_t v_isShared_5747_; uint8_t v_isSharedCheck_5785_; 
v_a_5744_ = lean_ctor_get(v___x_5743_, 0);
v_isSharedCheck_5785_ = !lean_is_exclusive(v___x_5743_);
if (v_isSharedCheck_5785_ == 0)
{
v___x_5746_ = v___x_5743_;
v_isShared_5747_ = v_isSharedCheck_5785_;
goto v_resetjp_5745_;
}
else
{
lean_inc(v_a_5744_);
lean_dec(v___x_5743_);
v___x_5746_ = lean_box(0);
v_isShared_5747_ = v_isSharedCheck_5785_;
goto v_resetjp_5745_;
}
v_resetjp_5745_:
{
if (lean_obj_tag(v_a_5744_) == 1)
{
lean_object* v_toCold_5748_; lean_object* v_options_5749_; lean_object* v_val_5750_; lean_object* v___x_5752_; uint8_t v_isShared_5753_; uint8_t v_isSharedCheck_5780_; 
lean_del_object(v___x_5746_);
v_toCold_5748_ = lean_ctor_get(v_a_5642_, 0);
v_options_5749_ = lean_ctor_get(v_toCold_5748_, 2);
v_val_5750_ = lean_ctor_get(v_a_5744_, 0);
v_isSharedCheck_5780_ = !lean_is_exclusive(v_a_5744_);
if (v_isSharedCheck_5780_ == 0)
{
v___x_5752_ = v_a_5744_;
v_isShared_5753_ = v_isSharedCheck_5780_;
goto v_resetjp_5751_;
}
else
{
lean_inc(v_val_5750_);
lean_dec(v_a_5744_);
v___x_5752_ = lean_box(0);
v_isShared_5753_ = v_isSharedCheck_5780_;
goto v_resetjp_5751_;
}
v_resetjp_5751_:
{
lean_object* v_inheritedTraceOptions_5754_; uint8_t v_hasTrace_5755_; lean_object* v___f_5756_; 
v_inheritedTraceOptions_5754_ = lean_ctor_get(v_toCold_5748_, 11);
v_hasTrace_5755_ = lean_ctor_get_uint8(v_options_5749_, sizeof(void*)*1);
lean_inc_ref(v_e_5632_);
v___f_5756_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0), 3, 2);
lean_closure_set(v___f_5756_, 0, v_e_5632_);
lean_closure_set(v___f_5756_, 1, v_val_5750_);
if (v_hasTrace_5755_ == 0)
{
lean_del_object(v___x_5752_);
lean_dec(v_val_5741_);
v___y_5680_ = v___f_5756_;
v___y_5681_ = v___x_5742_;
v___y_5682_ = v_a_5634_;
v___y_5683_ = v_a_5635_;
v___y_5684_ = v_a_5636_;
v___y_5685_ = v_a_5637_;
v___y_5686_ = v_a_5638_;
v___y_5687_ = v_a_5639_;
v___y_5688_ = v_a_5640_;
v___y_5689_ = v_a_5641_;
v___y_5690_ = v_a_5642_;
v___y_5691_ = v_a_5643_;
goto v___jp_5679_;
}
else
{
lean_object* v___x_5757_; lean_object* v___x_5758_; uint8_t v___x_5759_; 
v___x_5757_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5758_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5759_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5754_, v_options_5749_, v___x_5758_);
if (v___x_5759_ == 0)
{
lean_del_object(v___x_5752_);
lean_dec(v_val_5741_);
v___y_5680_ = v___f_5756_;
v___y_5681_ = v___x_5742_;
v___y_5682_ = v_a_5634_;
v___y_5683_ = v_a_5635_;
v___y_5684_ = v_a_5636_;
v___y_5685_ = v_a_5637_;
v___y_5686_ = v_a_5638_;
v___y_5687_ = v_a_5639_;
v___y_5688_ = v_a_5640_;
v___y_5689_ = v_a_5641_;
v___y_5690_ = v_a_5642_;
v___y_5691_ = v_a_5643_;
goto v___jp_5679_;
}
else
{
lean_object* v___x_5760_; 
v___x_5760_ = l_Lean_Meta_Grind_updateLastTag(v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5760_) == 0)
{
lean_object* v___x_5762_; uint8_t v_isShared_5763_; uint8_t v_isSharedCheck_5778_; 
v_isSharedCheck_5778_ = !lean_is_exclusive(v___x_5760_);
if (v_isSharedCheck_5778_ == 0)
{
lean_object* v_unused_5779_; 
v_unused_5779_ = lean_ctor_get(v___x_5760_, 0);
lean_dec(v_unused_5779_);
v___x_5762_ = v___x_5760_;
v_isShared_5763_ = v_isSharedCheck_5778_;
goto v_resetjp_5761_;
}
else
{
lean_dec(v___x_5760_);
v___x_5762_ = lean_box(0);
v_isShared_5763_ = v_isSharedCheck_5778_;
goto v_resetjp_5761_;
}
v_resetjp_5761_:
{
lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5767_; 
v___x_5764_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4);
v___x_5765_ = l_Nat_reprFast(v_val_5741_);
lean_dec(v_val_5741_);
if (v_isShared_5763_ == 0)
{
lean_ctor_set_tag(v___x_5762_, 3);
lean_ctor_set(v___x_5762_, 0, v___x_5765_);
v___x_5767_ = v___x_5762_;
goto v_reusejp_5766_;
}
else
{
lean_object* v_reuseFailAlloc_5777_; 
v_reuseFailAlloc_5777_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5777_, 0, v___x_5765_);
v___x_5767_ = v_reuseFailAlloc_5777_;
goto v_reusejp_5766_;
}
v_reusejp_5766_:
{
lean_object* v___x_5769_; 
if (v_isShared_5753_ == 0)
{
lean_ctor_set_tag(v___x_5752_, 0);
lean_ctor_set(v___x_5752_, 0, v___x_5767_);
v___x_5769_ = v___x_5752_;
goto v_reusejp_5768_;
}
else
{
lean_object* v_reuseFailAlloc_5776_; 
v_reuseFailAlloc_5776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5776_, 0, v___x_5767_);
v___x_5769_ = v_reuseFailAlloc_5776_;
goto v_reusejp_5768_;
}
v_reusejp_5768_:
{
lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; 
v___x_5770_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5770_, 0, v___x_5764_);
lean_ctor_set(v___x_5770_, 1, v___x_5769_);
v___x_5771_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5772_, 0, v___x_5770_);
lean_ctor_set(v___x_5772_, 1, v___x_5771_);
lean_inc_ref(v_e_5632_);
v___x_5773_ = l_Lean_MessageData_ofExpr(v_e_5632_);
v___x_5774_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5772_);
lean_ctor_set(v___x_5774_, 1, v___x_5773_);
v___x_5775_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v___x_5757_, v___x_5774_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5775_) == 0)
{
lean_dec_ref_known(v___x_5775_, 1);
v___y_5680_ = v___f_5756_;
v___y_5681_ = v___x_5742_;
v___y_5682_ = v_a_5634_;
v___y_5683_ = v_a_5635_;
v___y_5684_ = v_a_5636_;
v___y_5685_ = v_a_5637_;
v___y_5686_ = v_a_5638_;
v___y_5687_ = v_a_5639_;
v___y_5688_ = v_a_5640_;
v___y_5689_ = v_a_5641_;
v___y_5690_ = v_a_5642_;
v___y_5691_ = v_a_5643_;
goto v___jp_5679_;
}
else
{
lean_dec_ref(v___f_5756_);
lean_dec_ref_known(v___x_5742_, 1);
lean_dec_ref(v_e_5632_);
return v___x_5775_;
}
}
}
}
}
else
{
lean_dec_ref(v___f_5756_);
lean_del_object(v___x_5752_);
lean_dec_ref_known(v___x_5742_, 1);
lean_dec(v_val_5741_);
lean_dec_ref(v_e_5632_);
return v___x_5760_;
}
}
}
}
}
else
{
lean_object* v___x_5781_; lean_object* v___x_5783_; 
lean_dec(v_a_5744_);
lean_dec_ref_known(v___x_5742_, 1);
lean_dec(v_val_5741_);
lean_dec_ref(v_e_5632_);
v___x_5781_ = lean_box(0);
if (v_isShared_5747_ == 0)
{
lean_ctor_set(v___x_5746_, 0, v___x_5781_);
v___x_5783_ = v___x_5746_;
goto v_reusejp_5782_;
}
else
{
lean_object* v_reuseFailAlloc_5784_; 
v_reuseFailAlloc_5784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5784_, 0, v___x_5781_);
v___x_5783_ = v_reuseFailAlloc_5784_;
goto v_reusejp_5782_;
}
v_reusejp_5782_:
{
return v___x_5783_;
}
}
}
}
else
{
lean_object* v_a_5786_; lean_object* v___x_5788_; uint8_t v_isShared_5789_; uint8_t v_isSharedCheck_5793_; 
lean_dec_ref_known(v___x_5742_, 1);
lean_dec(v_val_5741_);
lean_dec_ref(v_e_5632_);
v_a_5786_ = lean_ctor_get(v___x_5743_, 0);
v_isSharedCheck_5793_ = !lean_is_exclusive(v___x_5743_);
if (v_isSharedCheck_5793_ == 0)
{
v___x_5788_ = v___x_5743_;
v_isShared_5789_ = v_isSharedCheck_5793_;
goto v_resetjp_5787_;
}
else
{
lean_inc(v_a_5786_);
lean_dec(v___x_5743_);
v___x_5788_ = lean_box(0);
v_isShared_5789_ = v_isSharedCheck_5793_;
goto v_resetjp_5787_;
}
v_resetjp_5787_:
{
lean_object* v___x_5791_; 
if (v_isShared_5789_ == 0)
{
v___x_5791_ = v___x_5788_;
goto v_reusejp_5790_;
}
else
{
lean_object* v_reuseFailAlloc_5792_; 
v_reuseFailAlloc_5792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5792_, 0, v_a_5786_);
v___x_5791_ = v_reuseFailAlloc_5792_;
goto v_reusejp_5790_;
}
v_reusejp_5790_:
{
return v___x_5791_;
}
}
}
}
else
{
lean_object* v___x_5794_; 
lean_dec(v_a_5740_);
lean_inc(v_val_5736_);
v___x_5794_ = l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(v_val_5736_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5794_) == 0)
{
lean_object* v_a_5795_; 
v_a_5795_ = lean_ctor_get(v___x_5794_, 0);
lean_inc(v_a_5795_);
lean_dec_ref_known(v___x_5794_, 1);
if (lean_obj_tag(v_a_5795_) == 1)
{
lean_object* v_val_5796_; lean_object* v___x_5797_; 
lean_dec(v_val_5736_);
v_val_5796_ = lean_ctor_get(v_a_5795_, 0);
lean_inc(v_val_5796_);
lean_dec_ref_known(v_a_5795_, 1);
lean_inc_ref(v_e_5632_);
v___x_5797_ = l_Lean_Meta_Grind_Arith_CommRing_sreify_x3f(v_e_5632_, v_val_5796_, v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5797_) == 0)
{
lean_object* v_a_5798_; lean_object* v___x_5800_; uint8_t v_isShared_5801_; uint8_t v_isSharedCheck_5839_; 
v_a_5798_ = lean_ctor_get(v___x_5797_, 0);
v_isSharedCheck_5839_ = !lean_is_exclusive(v___x_5797_);
if (v_isSharedCheck_5839_ == 0)
{
v___x_5800_ = v___x_5797_;
v_isShared_5801_ = v_isSharedCheck_5839_;
goto v_resetjp_5799_;
}
else
{
lean_inc(v_a_5798_);
lean_dec(v___x_5797_);
v___x_5800_ = lean_box(0);
v_isShared_5801_ = v_isSharedCheck_5839_;
goto v_resetjp_5799_;
}
v_resetjp_5799_:
{
if (lean_obj_tag(v_a_5798_) == 1)
{
lean_object* v_toCold_5802_; lean_object* v_options_5803_; lean_object* v_val_5804_; lean_object* v___x_5806_; uint8_t v_isShared_5807_; uint8_t v_isSharedCheck_5834_; 
lean_del_object(v___x_5800_);
v_toCold_5802_ = lean_ctor_get(v_a_5642_, 0);
v_options_5803_ = lean_ctor_get(v_toCold_5802_, 2);
v_val_5804_ = lean_ctor_get(v_a_5798_, 0);
v_isSharedCheck_5834_ = !lean_is_exclusive(v_a_5798_);
if (v_isSharedCheck_5834_ == 0)
{
v___x_5806_ = v_a_5798_;
v_isShared_5807_ = v_isSharedCheck_5834_;
goto v_resetjp_5805_;
}
else
{
lean_inc(v_val_5804_);
lean_dec(v_a_5798_);
v___x_5806_ = lean_box(0);
v_isShared_5807_ = v_isSharedCheck_5834_;
goto v_resetjp_5805_;
}
v_resetjp_5805_:
{
lean_object* v_inheritedTraceOptions_5808_; uint8_t v_hasTrace_5809_; lean_object* v___f_5810_; 
v_inheritedTraceOptions_5808_ = lean_ctor_get(v_toCold_5802_, 11);
v_hasTrace_5809_ = lean_ctor_get_uint8(v_options_5803_, sizeof(void*)*1);
lean_inc_ref(v_e_5632_);
v___f_5810_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1), 3, 2);
lean_closure_set(v___f_5810_, 0, v_e_5632_);
lean_closure_set(v___f_5810_, 1, v_val_5804_);
if (v_hasTrace_5809_ == 0)
{
lean_del_object(v___x_5806_);
v___y_5663_ = v___f_5810_;
v___y_5664_ = v_val_5796_;
v___y_5665_ = v_a_5634_;
v___y_5666_ = v_a_5635_;
v___y_5667_ = v_a_5636_;
v___y_5668_ = v_a_5637_;
v___y_5669_ = v_a_5638_;
v___y_5670_ = v_a_5639_;
v___y_5671_ = v_a_5640_;
v___y_5672_ = v_a_5641_;
v___y_5673_ = v_a_5642_;
v___y_5674_ = v_a_5643_;
goto v___jp_5662_;
}
else
{
lean_object* v___x_5811_; lean_object* v___x_5812_; uint8_t v___x_5813_; 
v___x_5811_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5812_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5813_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5808_, v_options_5803_, v___x_5812_);
if (v___x_5813_ == 0)
{
lean_del_object(v___x_5806_);
v___y_5663_ = v___f_5810_;
v___y_5664_ = v_val_5796_;
v___y_5665_ = v_a_5634_;
v___y_5666_ = v_a_5635_;
v___y_5667_ = v_a_5636_;
v___y_5668_ = v_a_5637_;
v___y_5669_ = v_a_5638_;
v___y_5670_ = v_a_5639_;
v___y_5671_ = v_a_5640_;
v___y_5672_ = v_a_5641_;
v___y_5673_ = v_a_5642_;
v___y_5674_ = v_a_5643_;
goto v___jp_5662_;
}
else
{
lean_object* v___x_5814_; 
v___x_5814_ = l_Lean_Meta_Grind_updateLastTag(v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5814_) == 0)
{
lean_object* v___x_5816_; uint8_t v_isShared_5817_; uint8_t v_isSharedCheck_5832_; 
v_isSharedCheck_5832_ = !lean_is_exclusive(v___x_5814_);
if (v_isSharedCheck_5832_ == 0)
{
lean_object* v_unused_5833_; 
v_unused_5833_ = lean_ctor_get(v___x_5814_, 0);
lean_dec(v_unused_5833_);
v___x_5816_ = v___x_5814_;
v_isShared_5817_ = v_isSharedCheck_5832_;
goto v_resetjp_5815_;
}
else
{
lean_dec(v___x_5814_);
v___x_5816_ = lean_box(0);
v_isShared_5817_ = v_isSharedCheck_5832_;
goto v_resetjp_5815_;
}
v_resetjp_5815_:
{
lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5821_; 
v___x_5818_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8);
v___x_5819_ = l_Nat_reprFast(v_val_5796_);
if (v_isShared_5817_ == 0)
{
lean_ctor_set_tag(v___x_5816_, 3);
lean_ctor_set(v___x_5816_, 0, v___x_5819_);
v___x_5821_ = v___x_5816_;
goto v_reusejp_5820_;
}
else
{
lean_object* v_reuseFailAlloc_5831_; 
v_reuseFailAlloc_5831_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5831_, 0, v___x_5819_);
v___x_5821_ = v_reuseFailAlloc_5831_;
goto v_reusejp_5820_;
}
v_reusejp_5820_:
{
lean_object* v___x_5823_; 
if (v_isShared_5807_ == 0)
{
lean_ctor_set_tag(v___x_5806_, 0);
lean_ctor_set(v___x_5806_, 0, v___x_5821_);
v___x_5823_ = v___x_5806_;
goto v_reusejp_5822_;
}
else
{
lean_object* v_reuseFailAlloc_5830_; 
v_reuseFailAlloc_5830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5830_, 0, v___x_5821_);
v___x_5823_ = v_reuseFailAlloc_5830_;
goto v_reusejp_5822_;
}
v_reusejp_5822_:
{
lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; 
v___x_5824_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5824_, 0, v___x_5818_);
lean_ctor_set(v___x_5824_, 1, v___x_5823_);
v___x_5825_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5826_, 0, v___x_5824_);
lean_ctor_set(v___x_5826_, 1, v___x_5825_);
lean_inc_ref(v_e_5632_);
v___x_5827_ = l_Lean_MessageData_ofExpr(v_e_5632_);
v___x_5828_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5828_, 0, v___x_5826_);
lean_ctor_set(v___x_5828_, 1, v___x_5827_);
v___x_5829_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v___x_5811_, v___x_5828_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5829_) == 0)
{
lean_dec_ref_known(v___x_5829_, 1);
v___y_5663_ = v___f_5810_;
v___y_5664_ = v_val_5796_;
v___y_5665_ = v_a_5634_;
v___y_5666_ = v_a_5635_;
v___y_5667_ = v_a_5636_;
v___y_5668_ = v_a_5637_;
v___y_5669_ = v_a_5638_;
v___y_5670_ = v_a_5639_;
v___y_5671_ = v_a_5640_;
v___y_5672_ = v_a_5641_;
v___y_5673_ = v_a_5642_;
v___y_5674_ = v_a_5643_;
goto v___jp_5662_;
}
else
{
lean_dec_ref(v___f_5810_);
lean_dec(v_val_5796_);
lean_dec_ref(v_e_5632_);
return v___x_5829_;
}
}
}
}
}
else
{
lean_dec_ref(v___f_5810_);
lean_del_object(v___x_5806_);
lean_dec(v_val_5796_);
lean_dec_ref(v_e_5632_);
return v___x_5814_;
}
}
}
}
}
else
{
lean_object* v___x_5835_; lean_object* v___x_5837_; 
lean_dec(v_a_5798_);
lean_dec(v_val_5796_);
lean_dec_ref(v_e_5632_);
v___x_5835_ = lean_box(0);
if (v_isShared_5801_ == 0)
{
lean_ctor_set(v___x_5800_, 0, v___x_5835_);
v___x_5837_ = v___x_5800_;
goto v_reusejp_5836_;
}
else
{
lean_object* v_reuseFailAlloc_5838_; 
v_reuseFailAlloc_5838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5838_, 0, v___x_5835_);
v___x_5837_ = v_reuseFailAlloc_5838_;
goto v_reusejp_5836_;
}
v_reusejp_5836_:
{
return v___x_5837_;
}
}
}
}
else
{
lean_object* v_a_5840_; lean_object* v___x_5842_; uint8_t v_isShared_5843_; uint8_t v_isSharedCheck_5847_; 
lean_dec(v_val_5796_);
lean_dec_ref(v_e_5632_);
v_a_5840_ = lean_ctor_get(v___x_5797_, 0);
v_isSharedCheck_5847_ = !lean_is_exclusive(v___x_5797_);
if (v_isSharedCheck_5847_ == 0)
{
v___x_5842_ = v___x_5797_;
v_isShared_5843_ = v_isSharedCheck_5847_;
goto v_resetjp_5841_;
}
else
{
lean_inc(v_a_5840_);
lean_dec(v___x_5797_);
v___x_5842_ = lean_box(0);
v_isShared_5843_ = v_isSharedCheck_5847_;
goto v_resetjp_5841_;
}
v_resetjp_5841_:
{
lean_object* v___x_5845_; 
if (v_isShared_5843_ == 0)
{
v___x_5845_ = v___x_5842_;
goto v_reusejp_5844_;
}
else
{
lean_object* v_reuseFailAlloc_5846_; 
v_reuseFailAlloc_5846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5846_, 0, v_a_5840_);
v___x_5845_ = v_reuseFailAlloc_5846_;
goto v_reusejp_5844_;
}
v_reusejp_5844_:
{
return v___x_5845_;
}
}
}
}
else
{
lean_object* v___x_5848_; 
lean_dec(v_a_5795_);
lean_inc(v_val_5736_);
v___x_5848_ = l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(v_val_5736_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5848_) == 0)
{
lean_object* v_a_5849_; 
v_a_5849_ = lean_ctor_get(v___x_5848_, 0);
lean_inc(v_a_5849_);
lean_dec_ref_known(v___x_5848_, 1);
if (lean_obj_tag(v_a_5849_) == 1)
{
lean_object* v_val_5850_; lean_object* v___x_5851_; 
lean_dec(v_val_5736_);
v_val_5850_ = lean_ctor_get(v_a_5849_, 0);
lean_inc(v_val_5850_);
lean_dec_ref_known(v_a_5849_, 1);
lean_inc_ref(v_e_5632_);
v___x_5851_ = l_Lean_Meta_Grind_Arith_CommRing_ncreify_x3f(v_e_5632_, v_ring_5719_, v_val_5850_, v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5851_) == 0)
{
lean_object* v_a_5852_; lean_object* v___x_5854_; uint8_t v_isShared_5855_; uint8_t v_isSharedCheck_5893_; 
v_a_5852_ = lean_ctor_get(v___x_5851_, 0);
v_isSharedCheck_5893_ = !lean_is_exclusive(v___x_5851_);
if (v_isSharedCheck_5893_ == 0)
{
v___x_5854_ = v___x_5851_;
v_isShared_5855_ = v_isSharedCheck_5893_;
goto v_resetjp_5853_;
}
else
{
lean_inc(v_a_5852_);
lean_dec(v___x_5851_);
v___x_5854_ = lean_box(0);
v_isShared_5855_ = v_isSharedCheck_5893_;
goto v_resetjp_5853_;
}
v_resetjp_5853_:
{
if (lean_obj_tag(v_a_5852_) == 1)
{
lean_object* v_toCold_5856_; lean_object* v_options_5857_; lean_object* v_val_5858_; lean_object* v___x_5860_; uint8_t v_isShared_5861_; uint8_t v_isSharedCheck_5888_; 
lean_del_object(v___x_5854_);
v_toCold_5856_ = lean_ctor_get(v_a_5642_, 0);
v_options_5857_ = lean_ctor_get(v_toCold_5856_, 2);
v_val_5858_ = lean_ctor_get(v_a_5852_, 0);
v_isSharedCheck_5888_ = !lean_is_exclusive(v_a_5852_);
if (v_isSharedCheck_5888_ == 0)
{
v___x_5860_ = v_a_5852_;
v_isShared_5861_ = v_isSharedCheck_5888_;
goto v_resetjp_5859_;
}
else
{
lean_inc(v_val_5858_);
lean_dec(v_a_5852_);
v___x_5860_ = lean_box(0);
v_isShared_5861_ = v_isSharedCheck_5888_;
goto v_resetjp_5859_;
}
v_resetjp_5859_:
{
lean_object* v_inheritedTraceOptions_5862_; uint8_t v_hasTrace_5863_; lean_object* v___f_5864_; 
v_inheritedTraceOptions_5862_ = lean_ctor_get(v_toCold_5856_, 11);
v_hasTrace_5863_ = lean_ctor_get_uint8(v_options_5857_, sizeof(void*)*1);
lean_inc_ref(v_e_5632_);
v___f_5864_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2), 3, 2);
lean_closure_set(v___f_5864_, 0, v_e_5632_);
lean_closure_set(v___f_5864_, 1, v_val_5858_);
if (v_hasTrace_5863_ == 0)
{
lean_del_object(v___x_5860_);
v___y_5698_ = v___f_5864_;
v___y_5699_ = v_val_5850_;
v___y_5700_ = v_a_5634_;
v___y_5701_ = v_a_5635_;
v___y_5702_ = v_a_5636_;
v___y_5703_ = v_a_5637_;
v___y_5704_ = v_a_5638_;
v___y_5705_ = v_a_5639_;
v___y_5706_ = v_a_5640_;
v___y_5707_ = v_a_5641_;
v___y_5708_ = v_a_5642_;
v___y_5709_ = v_a_5643_;
goto v___jp_5697_;
}
else
{
lean_object* v___x_5865_; lean_object* v___x_5866_; uint8_t v___x_5867_; 
v___x_5865_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5866_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5867_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5862_, v_options_5857_, v___x_5866_);
if (v___x_5867_ == 0)
{
lean_del_object(v___x_5860_);
v___y_5698_ = v___f_5864_;
v___y_5699_ = v_val_5850_;
v___y_5700_ = v_a_5634_;
v___y_5701_ = v_a_5635_;
v___y_5702_ = v_a_5636_;
v___y_5703_ = v_a_5637_;
v___y_5704_ = v_a_5638_;
v___y_5705_ = v_a_5639_;
v___y_5706_ = v_a_5640_;
v___y_5707_ = v_a_5641_;
v___y_5708_ = v_a_5642_;
v___y_5709_ = v_a_5643_;
goto v___jp_5697_;
}
else
{
lean_object* v___x_5868_; 
v___x_5868_ = l_Lean_Meta_Grind_updateLastTag(v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5868_) == 0)
{
lean_object* v___x_5870_; uint8_t v_isShared_5871_; uint8_t v_isSharedCheck_5886_; 
v_isSharedCheck_5886_ = !lean_is_exclusive(v___x_5868_);
if (v_isSharedCheck_5886_ == 0)
{
lean_object* v_unused_5887_; 
v_unused_5887_ = lean_ctor_get(v___x_5868_, 0);
lean_dec(v_unused_5887_);
v___x_5870_ = v___x_5868_;
v_isShared_5871_ = v_isSharedCheck_5886_;
goto v_resetjp_5869_;
}
else
{
lean_dec(v___x_5868_);
v___x_5870_ = lean_box(0);
v_isShared_5871_ = v_isSharedCheck_5886_;
goto v_resetjp_5869_;
}
v_resetjp_5869_:
{
lean_object* v___x_5872_; lean_object* v___x_5873_; lean_object* v___x_5875_; 
v___x_5872_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10);
v___x_5873_ = l_Nat_reprFast(v_val_5850_);
if (v_isShared_5871_ == 0)
{
lean_ctor_set_tag(v___x_5870_, 3);
lean_ctor_set(v___x_5870_, 0, v___x_5873_);
v___x_5875_ = v___x_5870_;
goto v_reusejp_5874_;
}
else
{
lean_object* v_reuseFailAlloc_5885_; 
v_reuseFailAlloc_5885_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5885_, 0, v___x_5873_);
v___x_5875_ = v_reuseFailAlloc_5885_;
goto v_reusejp_5874_;
}
v_reusejp_5874_:
{
lean_object* v___x_5877_; 
if (v_isShared_5861_ == 0)
{
lean_ctor_set_tag(v___x_5860_, 0);
lean_ctor_set(v___x_5860_, 0, v___x_5875_);
v___x_5877_ = v___x_5860_;
goto v_reusejp_5876_;
}
else
{
lean_object* v_reuseFailAlloc_5884_; 
v_reuseFailAlloc_5884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5884_, 0, v___x_5875_);
v___x_5877_ = v_reuseFailAlloc_5884_;
goto v_reusejp_5876_;
}
v_reusejp_5876_:
{
lean_object* v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; lean_object* v___x_5882_; lean_object* v___x_5883_; 
v___x_5878_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5878_, 0, v___x_5872_);
lean_ctor_set(v___x_5878_, 1, v___x_5877_);
v___x_5879_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5880_, 0, v___x_5878_);
lean_ctor_set(v___x_5880_, 1, v___x_5879_);
lean_inc_ref(v_e_5632_);
v___x_5881_ = l_Lean_MessageData_ofExpr(v_e_5632_);
v___x_5882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5882_, 0, v___x_5880_);
lean_ctor_set(v___x_5882_, 1, v___x_5881_);
v___x_5883_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v___x_5865_, v___x_5882_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5883_) == 0)
{
lean_dec_ref_known(v___x_5883_, 1);
v___y_5698_ = v___f_5864_;
v___y_5699_ = v_val_5850_;
v___y_5700_ = v_a_5634_;
v___y_5701_ = v_a_5635_;
v___y_5702_ = v_a_5636_;
v___y_5703_ = v_a_5637_;
v___y_5704_ = v_a_5638_;
v___y_5705_ = v_a_5639_;
v___y_5706_ = v_a_5640_;
v___y_5707_ = v_a_5641_;
v___y_5708_ = v_a_5642_;
v___y_5709_ = v_a_5643_;
goto v___jp_5697_;
}
else
{
lean_dec_ref(v___f_5864_);
lean_dec(v_val_5850_);
lean_dec_ref(v_e_5632_);
return v___x_5883_;
}
}
}
}
}
else
{
lean_dec_ref(v___f_5864_);
lean_del_object(v___x_5860_);
lean_dec(v_val_5850_);
lean_dec_ref(v_e_5632_);
return v___x_5868_;
}
}
}
}
}
else
{
lean_object* v___x_5889_; lean_object* v___x_5891_; 
lean_dec(v_a_5852_);
lean_dec(v_val_5850_);
lean_dec_ref(v_e_5632_);
v___x_5889_ = lean_box(0);
if (v_isShared_5855_ == 0)
{
lean_ctor_set(v___x_5854_, 0, v___x_5889_);
v___x_5891_ = v___x_5854_;
goto v_reusejp_5890_;
}
else
{
lean_object* v_reuseFailAlloc_5892_; 
v_reuseFailAlloc_5892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5892_, 0, v___x_5889_);
v___x_5891_ = v_reuseFailAlloc_5892_;
goto v_reusejp_5890_;
}
v_reusejp_5890_:
{
return v___x_5891_;
}
}
}
}
else
{
lean_object* v_a_5894_; lean_object* v___x_5896_; uint8_t v_isShared_5897_; uint8_t v_isSharedCheck_5901_; 
lean_dec(v_val_5850_);
lean_dec_ref(v_e_5632_);
v_a_5894_ = lean_ctor_get(v___x_5851_, 0);
v_isSharedCheck_5901_ = !lean_is_exclusive(v___x_5851_);
if (v_isSharedCheck_5901_ == 0)
{
v___x_5896_ = v___x_5851_;
v_isShared_5897_ = v_isSharedCheck_5901_;
goto v_resetjp_5895_;
}
else
{
lean_inc(v_a_5894_);
lean_dec(v___x_5851_);
v___x_5896_ = lean_box(0);
v_isShared_5897_ = v_isSharedCheck_5901_;
goto v_resetjp_5895_;
}
v_resetjp_5895_:
{
lean_object* v___x_5899_; 
if (v_isShared_5897_ == 0)
{
v___x_5899_ = v___x_5896_;
goto v_reusejp_5898_;
}
else
{
lean_object* v_reuseFailAlloc_5900_; 
v_reuseFailAlloc_5900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5900_, 0, v_a_5894_);
v___x_5899_ = v_reuseFailAlloc_5900_;
goto v_reusejp_5898_;
}
v_reusejp_5898_:
{
return v___x_5899_;
}
}
}
}
else
{
lean_object* v___x_5902_; 
lean_dec(v_a_5849_);
v___x_5902_ = l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg(v_val_5736_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5902_) == 0)
{
lean_object* v_a_5903_; lean_object* v___x_5905_; uint8_t v_isShared_5906_; uint8_t v_isSharedCheck_5963_; 
v_a_5903_ = lean_ctor_get(v___x_5902_, 0);
v_isSharedCheck_5963_ = !lean_is_exclusive(v___x_5902_);
if (v_isSharedCheck_5963_ == 0)
{
v___x_5905_ = v___x_5902_;
v_isShared_5906_ = v_isSharedCheck_5963_;
goto v_resetjp_5904_;
}
else
{
lean_inc(v_a_5903_);
lean_dec(v___x_5902_);
v___x_5905_ = lean_box(0);
v_isShared_5906_ = v_isSharedCheck_5963_;
goto v_resetjp_5904_;
}
v_resetjp_5904_:
{
if (lean_obj_tag(v_a_5903_) == 1)
{
lean_object* v_val_5907_; lean_object* v___x_5908_; 
lean_del_object(v___x_5905_);
v_val_5907_ = lean_ctor_get(v_a_5903_, 0);
lean_inc(v_val_5907_);
lean_dec_ref_known(v_a_5903_, 1);
lean_inc_ref(v_e_5632_);
v___x_5908_ = l_Lean_Meta_Grind_Arith_CommRing_ncsreify_x3f(v_e_5632_, v_val_5907_, v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5908_) == 0)
{
lean_object* v_a_5909_; lean_object* v___x_5911_; uint8_t v_isShared_5912_; uint8_t v_isSharedCheck_5950_; 
v_a_5909_ = lean_ctor_get(v___x_5908_, 0);
v_isSharedCheck_5950_ = !lean_is_exclusive(v___x_5908_);
if (v_isSharedCheck_5950_ == 0)
{
v___x_5911_ = v___x_5908_;
v_isShared_5912_ = v_isSharedCheck_5950_;
goto v_resetjp_5910_;
}
else
{
lean_inc(v_a_5909_);
lean_dec(v___x_5908_);
v___x_5911_ = lean_box(0);
v_isShared_5912_ = v_isSharedCheck_5950_;
goto v_resetjp_5910_;
}
v_resetjp_5910_:
{
if (lean_obj_tag(v_a_5909_) == 1)
{
lean_object* v_toCold_5913_; lean_object* v_options_5914_; lean_object* v_val_5915_; lean_object* v___x_5917_; uint8_t v_isShared_5918_; uint8_t v_isSharedCheck_5945_; 
lean_del_object(v___x_5911_);
v_toCold_5913_ = lean_ctor_get(v_a_5642_, 0);
v_options_5914_ = lean_ctor_get(v_toCold_5913_, 2);
v_val_5915_ = lean_ctor_get(v_a_5909_, 0);
v_isSharedCheck_5945_ = !lean_is_exclusive(v_a_5909_);
if (v_isSharedCheck_5945_ == 0)
{
v___x_5917_ = v_a_5909_;
v_isShared_5918_ = v_isSharedCheck_5945_;
goto v_resetjp_5916_;
}
else
{
lean_inc(v_val_5915_);
lean_dec(v_a_5909_);
v___x_5917_ = lean_box(0);
v_isShared_5918_ = v_isSharedCheck_5945_;
goto v_resetjp_5916_;
}
v_resetjp_5916_:
{
lean_object* v_inheritedTraceOptions_5919_; uint8_t v_hasTrace_5920_; lean_object* v___f_5921_; 
v_inheritedTraceOptions_5919_ = lean_ctor_get(v_toCold_5913_, 11);
v_hasTrace_5920_ = lean_ctor_get_uint8(v_options_5914_, sizeof(void*)*1);
lean_inc_ref(v_e_5632_);
v___f_5921_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1), 3, 2);
lean_closure_set(v___f_5921_, 0, v_e_5632_);
lean_closure_set(v___f_5921_, 1, v_val_5915_);
if (v_hasTrace_5920_ == 0)
{
lean_del_object(v___x_5917_);
v___y_5646_ = v___f_5921_;
v___y_5647_ = v_val_5907_;
v___y_5648_ = v_a_5634_;
v___y_5649_ = v_a_5635_;
v___y_5650_ = v_a_5636_;
v___y_5651_ = v_a_5637_;
v___y_5652_ = v_a_5638_;
v___y_5653_ = v_a_5639_;
v___y_5654_ = v_a_5640_;
v___y_5655_ = v_a_5641_;
v___y_5656_ = v_a_5642_;
v___y_5657_ = v_a_5643_;
goto v___jp_5645_;
}
else
{
lean_object* v___x_5922_; lean_object* v___x_5923_; uint8_t v___x_5924_; 
v___x_5922_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5923_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5924_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5919_, v_options_5914_, v___x_5923_);
if (v___x_5924_ == 0)
{
lean_del_object(v___x_5917_);
v___y_5646_ = v___f_5921_;
v___y_5647_ = v_val_5907_;
v___y_5648_ = v_a_5634_;
v___y_5649_ = v_a_5635_;
v___y_5650_ = v_a_5636_;
v___y_5651_ = v_a_5637_;
v___y_5652_ = v_a_5638_;
v___y_5653_ = v_a_5639_;
v___y_5654_ = v_a_5640_;
v___y_5655_ = v_a_5641_;
v___y_5656_ = v_a_5642_;
v___y_5657_ = v_a_5643_;
goto v___jp_5645_;
}
else
{
lean_object* v___x_5925_; 
v___x_5925_ = l_Lean_Meta_Grind_updateLastTag(v_a_5634_, v_a_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5925_) == 0)
{
lean_object* v___x_5927_; uint8_t v_isShared_5928_; uint8_t v_isSharedCheck_5943_; 
v_isSharedCheck_5943_ = !lean_is_exclusive(v___x_5925_);
if (v_isSharedCheck_5943_ == 0)
{
lean_object* v_unused_5944_; 
v_unused_5944_ = lean_ctor_get(v___x_5925_, 0);
lean_dec(v_unused_5944_);
v___x_5927_ = v___x_5925_;
v_isShared_5928_ = v_isSharedCheck_5943_;
goto v_resetjp_5926_;
}
else
{
lean_dec(v___x_5925_);
v___x_5927_ = lean_box(0);
v_isShared_5928_ = v_isSharedCheck_5943_;
goto v_resetjp_5926_;
}
v_resetjp_5926_:
{
lean_object* v___x_5929_; lean_object* v___x_5930_; lean_object* v___x_5932_; 
v___x_5929_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12);
v___x_5930_ = l_Nat_reprFast(v_val_5907_);
if (v_isShared_5928_ == 0)
{
lean_ctor_set_tag(v___x_5927_, 3);
lean_ctor_set(v___x_5927_, 0, v___x_5930_);
v___x_5932_ = v___x_5927_;
goto v_reusejp_5931_;
}
else
{
lean_object* v_reuseFailAlloc_5942_; 
v_reuseFailAlloc_5942_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5942_, 0, v___x_5930_);
v___x_5932_ = v_reuseFailAlloc_5942_;
goto v_reusejp_5931_;
}
v_reusejp_5931_:
{
lean_object* v___x_5934_; 
if (v_isShared_5918_ == 0)
{
lean_ctor_set_tag(v___x_5917_, 0);
lean_ctor_set(v___x_5917_, 0, v___x_5932_);
v___x_5934_ = v___x_5917_;
goto v_reusejp_5933_;
}
else
{
lean_object* v_reuseFailAlloc_5941_; 
v_reuseFailAlloc_5941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5941_, 0, v___x_5932_);
v___x_5934_ = v_reuseFailAlloc_5941_;
goto v_reusejp_5933_;
}
v_reusejp_5933_:
{
lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; 
v___x_5935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5935_, 0, v___x_5929_);
lean_ctor_set(v___x_5935_, 1, v___x_5934_);
v___x_5936_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5937_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5937_, 0, v___x_5935_);
lean_ctor_set(v___x_5937_, 1, v___x_5936_);
lean_inc_ref(v_e_5632_);
v___x_5938_ = l_Lean_MessageData_ofExpr(v_e_5632_);
v___x_5939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5939_, 0, v___x_5937_);
lean_ctor_set(v___x_5939_, 1, v___x_5938_);
v___x_5940_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v___x_5922_, v___x_5939_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
if (lean_ptr_tag(v___x_5940_) == 0)
{
lean_dec_ref_known(v___x_5940_, 1);
v___y_5646_ = v___f_5921_;
v___y_5647_ = v_val_5907_;
v___y_5648_ = v_a_5634_;
v___y_5649_ = v_a_5635_;
v___y_5650_ = v_a_5636_;
v___y_5651_ = v_a_5637_;
v___y_5652_ = v_a_5638_;
v___y_5653_ = v_a_5639_;
v___y_5654_ = v_a_5640_;
v___y_5655_ = v_a_5641_;
v___y_5656_ = v_a_5642_;
v___y_5657_ = v_a_5643_;
goto v___jp_5645_;
}
else
{
lean_dec_ref(v___f_5921_);
lean_dec(v_val_5907_);
lean_dec_ref(v_e_5632_);
return v___x_5940_;
}
}
}
}
}
else
{
lean_dec_ref(v___f_5921_);
lean_del_object(v___x_5917_);
lean_dec(v_val_5907_);
lean_dec_ref(v_e_5632_);
return v___x_5925_;
}
}
}
}
}
else
{
lean_object* v___x_5946_; lean_object* v___x_5948_; 
lean_dec(v_a_5909_);
lean_dec(v_val_5907_);
lean_dec_ref(v_e_5632_);
v___x_5946_ = lean_box(0);
if (v_isShared_5912_ == 0)
{
lean_ctor_set(v___x_5911_, 0, v___x_5946_);
v___x_5948_ = v___x_5911_;
goto v_reusejp_5947_;
}
else
{
lean_object* v_reuseFailAlloc_5949_; 
v_reuseFailAlloc_5949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5949_, 0, v___x_5946_);
v___x_5948_ = v_reuseFailAlloc_5949_;
goto v_reusejp_5947_;
}
v_reusejp_5947_:
{
return v___x_5948_;
}
}
}
}
else
{
lean_object* v_a_5951_; lean_object* v___x_5953_; uint8_t v_isShared_5954_; uint8_t v_isSharedCheck_5958_; 
lean_dec(v_val_5907_);
lean_dec_ref(v_e_5632_);
v_a_5951_ = lean_ctor_get(v___x_5908_, 0);
v_isSharedCheck_5958_ = !lean_is_exclusive(v___x_5908_);
if (v_isSharedCheck_5958_ == 0)
{
v___x_5953_ = v___x_5908_;
v_isShared_5954_ = v_isSharedCheck_5958_;
goto v_resetjp_5952_;
}
else
{
lean_inc(v_a_5951_);
lean_dec(v___x_5908_);
v___x_5953_ = lean_box(0);
v_isShared_5954_ = v_isSharedCheck_5958_;
goto v_resetjp_5952_;
}
v_resetjp_5952_:
{
lean_object* v___x_5956_; 
if (v_isShared_5954_ == 0)
{
v___x_5956_ = v___x_5953_;
goto v_reusejp_5955_;
}
else
{
lean_object* v_reuseFailAlloc_5957_; 
v_reuseFailAlloc_5957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5957_, 0, v_a_5951_);
v___x_5956_ = v_reuseFailAlloc_5957_;
goto v_reusejp_5955_;
}
v_reusejp_5955_:
{
return v___x_5956_;
}
}
}
}
else
{
lean_object* v___x_5959_; lean_object* v___x_5961_; 
lean_dec(v_a_5903_);
lean_dec_ref(v_e_5632_);
v___x_5959_ = lean_box(0);
if (v_isShared_5906_ == 0)
{
lean_ctor_set(v___x_5905_, 0, v___x_5959_);
v___x_5961_ = v___x_5905_;
goto v_reusejp_5960_;
}
else
{
lean_object* v_reuseFailAlloc_5962_; 
v_reuseFailAlloc_5962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5962_, 0, v___x_5959_);
v___x_5961_ = v_reuseFailAlloc_5962_;
goto v_reusejp_5960_;
}
v_reusejp_5960_:
{
return v___x_5961_;
}
}
}
}
else
{
lean_object* v_a_5964_; lean_object* v___x_5966_; uint8_t v_isShared_5967_; uint8_t v_isSharedCheck_5971_; 
lean_dec_ref(v_e_5632_);
v_a_5964_ = lean_ctor_get(v___x_5902_, 0);
v_isSharedCheck_5971_ = !lean_is_exclusive(v___x_5902_);
if (v_isSharedCheck_5971_ == 0)
{
v___x_5966_ = v___x_5902_;
v_isShared_5967_ = v_isSharedCheck_5971_;
goto v_resetjp_5965_;
}
else
{
lean_inc(v_a_5964_);
lean_dec(v___x_5902_);
v___x_5966_ = lean_box(0);
v_isShared_5967_ = v_isSharedCheck_5971_;
goto v_resetjp_5965_;
}
v_resetjp_5965_:
{
lean_object* v___x_5969_; 
if (v_isShared_5967_ == 0)
{
v___x_5969_ = v___x_5966_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v_a_5964_);
v___x_5969_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
return v___x_5969_;
}
}
}
}
}
else
{
lean_object* v_a_5972_; lean_object* v___x_5974_; uint8_t v_isShared_5975_; uint8_t v_isSharedCheck_5979_; 
lean_dec(v_val_5736_);
lean_dec_ref(v_e_5632_);
v_a_5972_ = lean_ctor_get(v___x_5848_, 0);
v_isSharedCheck_5979_ = !lean_is_exclusive(v___x_5848_);
if (v_isSharedCheck_5979_ == 0)
{
v___x_5974_ = v___x_5848_;
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
else
{
lean_inc(v_a_5972_);
lean_dec(v___x_5848_);
v___x_5974_ = lean_box(0);
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
v_resetjp_5973_:
{
lean_object* v___x_5977_; 
if (v_isShared_5975_ == 0)
{
v___x_5977_ = v___x_5974_;
goto v_reusejp_5976_;
}
else
{
lean_object* v_reuseFailAlloc_5978_; 
v_reuseFailAlloc_5978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5978_, 0, v_a_5972_);
v___x_5977_ = v_reuseFailAlloc_5978_;
goto v_reusejp_5976_;
}
v_reusejp_5976_:
{
return v___x_5977_;
}
}
}
}
}
else
{
lean_object* v_a_5980_; lean_object* v___x_5982_; uint8_t v_isShared_5983_; uint8_t v_isSharedCheck_5987_; 
lean_dec(v_val_5736_);
lean_dec_ref(v_e_5632_);
v_a_5980_ = lean_ctor_get(v___x_5794_, 0);
v_isSharedCheck_5987_ = !lean_is_exclusive(v___x_5794_);
if (v_isSharedCheck_5987_ == 0)
{
v___x_5982_ = v___x_5794_;
v_isShared_5983_ = v_isSharedCheck_5987_;
goto v_resetjp_5981_;
}
else
{
lean_inc(v_a_5980_);
lean_dec(v___x_5794_);
v___x_5982_ = lean_box(0);
v_isShared_5983_ = v_isSharedCheck_5987_;
goto v_resetjp_5981_;
}
v_resetjp_5981_:
{
lean_object* v___x_5985_; 
if (v_isShared_5983_ == 0)
{
v___x_5985_ = v___x_5982_;
goto v_reusejp_5984_;
}
else
{
lean_object* v_reuseFailAlloc_5986_; 
v_reuseFailAlloc_5986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5986_, 0, v_a_5980_);
v___x_5985_ = v_reuseFailAlloc_5986_;
goto v_reusejp_5984_;
}
v_reusejp_5984_:
{
return v___x_5985_;
}
}
}
}
}
else
{
lean_object* v_a_5988_; lean_object* v___x_5990_; uint8_t v_isShared_5991_; uint8_t v_isSharedCheck_5995_; 
lean_dec(v_val_5736_);
lean_dec_ref(v_e_5632_);
v_a_5988_ = lean_ctor_get(v___x_5739_, 0);
v_isSharedCheck_5995_ = !lean_is_exclusive(v___x_5739_);
if (v_isSharedCheck_5995_ == 0)
{
v___x_5990_ = v___x_5739_;
v_isShared_5991_ = v_isSharedCheck_5995_;
goto v_resetjp_5989_;
}
else
{
lean_inc(v_a_5988_);
lean_dec(v___x_5739_);
v___x_5990_ = lean_box(0);
v_isShared_5991_ = v_isSharedCheck_5995_;
goto v_resetjp_5989_;
}
v_resetjp_5989_:
{
lean_object* v___x_5993_; 
if (v_isShared_5991_ == 0)
{
v___x_5993_ = v___x_5990_;
goto v_reusejp_5992_;
}
else
{
lean_object* v_reuseFailAlloc_5994_; 
v_reuseFailAlloc_5994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5994_, 0, v_a_5988_);
v___x_5993_ = v_reuseFailAlloc_5994_;
goto v_reusejp_5992_;
}
v_reusejp_5992_:
{
return v___x_5993_;
}
}
}
}
}
else
{
lean_object* v___x_6022_; lean_object* v___x_6024_; 
lean_dec(v___x_5735_);
lean_dec_ref(v_e_5632_);
v___x_6022_ = lean_box(0);
if (v_isShared_5734_ == 0)
{
lean_ctor_set(v___x_5733_, 0, v___x_6022_);
v___x_6024_ = v___x_5733_;
goto v_reusejp_6023_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v___x_6022_);
v___x_6024_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6023_;
}
v_reusejp_6023_:
{
return v___x_6024_;
}
}
}
}
else
{
lean_dec_ref(v_e_5632_);
return v___x_5731_;
}
}
else
{
lean_object* v___x_6028_; lean_object* v___x_6030_; 
lean_dec_ref(v_e_5632_);
v___x_6028_ = lean_box(0);
if (v_isShared_5729_ == 0)
{
lean_ctor_set(v___x_5728_, 0, v___x_6028_);
v___x_6030_ = v___x_5728_;
goto v_reusejp_6029_;
}
else
{
lean_object* v_reuseFailAlloc_6031_; 
v_reuseFailAlloc_6031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6031_, 0, v___x_6028_);
v___x_6030_ = v_reuseFailAlloc_6031_;
goto v_reusejp_6029_;
}
v_reusejp_6029_:
{
return v___x_6030_;
}
}
}
}
else
{
lean_object* v_a_6033_; lean_object* v___x_6035_; uint8_t v_isShared_6036_; uint8_t v_isSharedCheck_6040_; 
lean_dec_ref(v_e_5632_);
v_a_6033_ = lean_ctor_get(v___x_5725_, 0);
v_isSharedCheck_6040_ = !lean_is_exclusive(v___x_5725_);
if (v_isSharedCheck_6040_ == 0)
{
v___x_6035_ = v___x_5725_;
v_isShared_6036_ = v_isSharedCheck_6040_;
goto v_resetjp_6034_;
}
else
{
lean_inc(v_a_6033_);
lean_dec(v___x_5725_);
v___x_6035_ = lean_box(0);
v_isShared_6036_ = v_isSharedCheck_6040_;
goto v_resetjp_6034_;
}
v_resetjp_6034_:
{
lean_object* v___x_6038_; 
if (v_isShared_6036_ == 0)
{
v___x_6038_ = v___x_6035_;
goto v_reusejp_6037_;
}
else
{
lean_object* v_reuseFailAlloc_6039_; 
v_reuseFailAlloc_6039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6039_, 0, v_a_6033_);
v___x_6038_ = v_reuseFailAlloc_6039_;
goto v_reusejp_6037_;
}
v_reusejp_6037_:
{
return v___x_6038_;
}
}
}
}
else
{
lean_object* v___x_6041_; lean_object* v___x_6043_; 
lean_dec_ref(v_e_5632_);
v___x_6041_ = lean_box(0);
if (v_isShared_5718_ == 0)
{
lean_ctor_set(v___x_5717_, 0, v___x_6041_);
v___x_6043_ = v___x_5717_;
goto v_reusejp_6042_;
}
else
{
lean_object* v_reuseFailAlloc_6044_; 
v_reuseFailAlloc_6044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6044_, 0, v___x_6041_);
v___x_6043_ = v_reuseFailAlloc_6044_;
goto v_reusejp_6042_;
}
v_reusejp_6042_:
{
return v___x_6043_;
}
}
}
}
}
else
{
lean_object* v_a_6046_; lean_object* v___x_6048_; uint8_t v_isShared_6049_; uint8_t v_isSharedCheck_6053_; 
lean_dec_ref(v_e_5632_);
v_a_6046_ = lean_ctor_get(v___x_5714_, 0);
v_isSharedCheck_6053_ = !lean_is_exclusive(v___x_5714_);
if (v_isSharedCheck_6053_ == 0)
{
v___x_6048_ = v___x_5714_;
v_isShared_6049_ = v_isSharedCheck_6053_;
goto v_resetjp_6047_;
}
else
{
lean_inc(v_a_6046_);
lean_dec(v___x_5714_);
v___x_6048_ = lean_box(0);
v_isShared_6049_ = v_isSharedCheck_6053_;
goto v_resetjp_6047_;
}
v_resetjp_6047_:
{
lean_object* v___x_6051_; 
if (v_isShared_6049_ == 0)
{
v___x_6051_ = v___x_6048_;
goto v_reusejp_6050_;
}
else
{
lean_object* v_reuseFailAlloc_6052_; 
v_reuseFailAlloc_6052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6052_, 0, v_a_6046_);
v___x_6051_ = v_reuseFailAlloc_6052_;
goto v_reusejp_6050_;
}
v_reusejp_6050_:
{
return v___x_6051_;
}
}
}
v___jp_5645_:
{
lean_object* v___x_5658_; 
lean_inc_ref(v_e_5632_);
v___x_5658_ = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(v_e_5632_, v___y_5647_, v___y_5648_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_, v___y_5656_, v___y_5657_);
if (lean_ptr_tag(v___x_5658_) == 0)
{
lean_object* v___x_5659_; lean_object* v___x_5660_; 
lean_dec_ref_known(v___x_5658_, 1);
v___x_5659_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5660_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5659_, v_e_5632_, v___y_5648_, v___y_5649_, v___y_5650_, v___y_5651_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_, v___y_5656_, v___y_5657_);
if (lean_ptr_tag(v___x_5660_) == 0)
{
lean_object* v___x_5661_; 
lean_dec_ref_known(v___x_5660_, 1);
v___x_5661_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(v___y_5646_, v___y_5647_, v___y_5648_);
lean_dec(v___y_5647_);
return v___x_5661_;
}
else
{
lean_dec(v___y_5647_);
lean_dec_ref(v___y_5646_);
return v___x_5660_;
}
}
else
{
lean_dec(v___y_5647_);
lean_dec_ref(v___y_5646_);
lean_dec_ref(v_e_5632_);
return v___x_5658_;
}
}
v___jp_5662_:
{
lean_object* v___x_5675_; 
lean_inc_ref(v_e_5632_);
v___x_5675_ = l_Lean_Meta_Grind_Arith_CommRing_setTermSemiringId___redArg(v_e_5632_, v___y_5664_, v___y_5665_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_);
if (lean_ptr_tag(v___x_5675_) == 0)
{
lean_object* v___x_5676_; lean_object* v___x_5677_; 
lean_dec_ref_known(v___x_5675_, 1);
v___x_5676_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5677_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5676_, v_e_5632_, v___y_5665_, v___y_5666_, v___y_5667_, v___y_5668_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_);
if (lean_ptr_tag(v___x_5677_) == 0)
{
lean_object* v___x_5678_; 
lean_dec_ref_known(v___x_5677_, 1);
v___x_5678_ = l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___redArg(v___y_5663_, v___y_5664_, v___y_5665_);
lean_dec(v___y_5664_);
return v___x_5678_;
}
else
{
lean_dec(v___y_5664_);
lean_dec_ref(v___y_5663_);
return v___x_5677_;
}
}
else
{
lean_dec(v___y_5664_);
lean_dec_ref(v___y_5663_);
lean_dec_ref(v_e_5632_);
return v___x_5675_;
}
}
v___jp_5679_:
{
lean_object* v___x_5692_; 
lean_inc_ref(v_e_5632_);
v___x_5692_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_5632_, v___y_5681_, v___y_5682_, v___y_5686_, v___y_5687_, v___y_5688_, v___y_5689_, v___y_5690_, v___y_5691_);
if (lean_ptr_tag(v___x_5692_) == 0)
{
lean_object* v___x_5693_; lean_object* v___x_5694_; 
lean_dec_ref_known(v___x_5692_, 1);
v___x_5693_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5694_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5693_, v_e_5632_, v___y_5682_, v___y_5683_, v___y_5684_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_, v___y_5689_, v___y_5690_, v___y_5691_);
if (lean_ptr_tag(v___x_5694_) == 0)
{
lean_object* v___x_5695_; 
lean_dec_ref_known(v___x_5694_, 1);
v___x_5695_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___y_5680_, v___y_5681_, v___y_5682_);
if (lean_ptr_tag(v___x_5695_) == 0)
{
lean_object* v___x_5696_; 
lean_dec_ref_known(v___x_5695_, 1);
v___x_5696_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(v___y_5681_, v___y_5682_, v___y_5683_, v___y_5684_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_, v___y_5689_, v___y_5690_, v___y_5691_);
lean_dec_ref(v___y_5681_);
return v___x_5696_;
}
else
{
lean_dec_ref(v___y_5681_);
return v___x_5695_;
}
}
else
{
lean_dec_ref(v___y_5681_);
lean_dec_ref(v___y_5680_);
return v___x_5694_;
}
}
else
{
lean_dec_ref(v___y_5681_);
lean_dec_ref(v___y_5680_);
lean_dec_ref(v_e_5632_);
return v___x_5692_;
}
}
v___jp_5697_:
{
lean_object* v___x_5710_; 
lean_inc_ref(v_e_5632_);
v___x_5710_ = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommRingId___redArg(v_e_5632_, v___y_5699_, v___y_5700_, v___y_5704_, v___y_5705_, v___y_5706_, v___y_5707_, v___y_5708_, v___y_5709_);
if (lean_ptr_tag(v___x_5710_) == 0)
{
lean_object* v___x_5711_; lean_object* v___x_5712_; 
lean_dec_ref_known(v___x_5710_, 1);
v___x_5711_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5712_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5711_, v_e_5632_, v___y_5700_, v___y_5701_, v___y_5702_, v___y_5703_, v___y_5704_, v___y_5705_, v___y_5706_, v___y_5707_, v___y_5708_, v___y_5709_);
if (lean_ptr_tag(v___x_5712_) == 0)
{
lean_object* v___x_5713_; 
lean_dec_ref_known(v___x_5712_, 1);
v___x_5713_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___y_5698_, v___y_5699_, v___y_5700_);
lean_dec(v___y_5699_);
return v___x_5713_;
}
else
{
lean_dec(v___y_5699_);
lean_dec_ref(v___y_5698_);
return v___x_5712_;
}
}
else
{
lean_dec(v___y_5699_);
lean_dec_ref(v___y_5698_);
lean_dec_ref(v_e_5632_);
return v___x_5710_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed(lean_object* v_e_6054_, lean_object* v_parent_x3f_6055_, lean_object* v_a_6056_, lean_object* v_a_6057_, lean_object* v_a_6058_, lean_object* v_a_6059_, lean_object* v_a_6060_, lean_object* v_a_6061_, lean_object* v_a_6062_, lean_object* v_a_6063_, lean_object* v_a_6064_, lean_object* v_a_6065_, lean_object* v_a_6066_){
_start:
{
lean_object* v_res_6067_; 
v_res_6067_ = l_Lean_Meta_Grind_Arith_CommRing_internalize(v_e_6054_, v_parent_x3f_6055_, v_a_6056_, v_a_6057_, v_a_6058_, v_a_6059_, v_a_6060_, v_a_6061_, v_a_6062_, v_a_6063_, v_a_6064_, v_a_6065_);
lean_dec(v_a_6065_);
lean_dec_ref(v_a_6064_);
lean_dec(v_a_6063_);
lean_dec_ref(v_a_6062_);
lean_dec(v_a_6061_);
lean_dec_ref(v_a_6060_);
lean_dec(v_a_6059_);
lean_dec_ref(v_a_6058_);
lean_dec(v_a_6057_);
lean_dec(v_a_6056_);
lean_dec(v_parent_x3f_6055_);
return v_res_6067_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(lean_object* v_cls_6068_, lean_object* v_msg_6069_, lean_object* v___y_6070_, lean_object* v___y_6071_, lean_object* v___y_6072_, lean_object* v___y_6073_, lean_object* v___y_6074_, lean_object* v___y_6075_, lean_object* v___y_6076_, lean_object* v___y_6077_, lean_object* v___y_6078_, lean_object* v___y_6079_, lean_object* v___y_6080_){
_start:
{
lean_object* v___x_6082_; 
v___x_6082_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v_cls_6068_, v_msg_6069_, v___y_6077_, v___y_6078_, v___y_6079_, v___y_6080_);
return v___x_6082_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___boxed(lean_object* v_cls_6083_, lean_object* v_msg_6084_, lean_object* v___y_6085_, lean_object* v___y_6086_, lean_object* v___y_6087_, lean_object* v___y_6088_, lean_object* v___y_6089_, lean_object* v___y_6090_, lean_object* v___y_6091_, lean_object* v___y_6092_, lean_object* v___y_6093_, lean_object* v___y_6094_, lean_object* v___y_6095_, lean_object* v___y_6096_){
_start:
{
lean_object* v_res_6097_; 
v_res_6097_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(v_cls_6083_, v_msg_6084_, v___y_6085_, v___y_6086_, v___y_6087_, v___y_6088_, v___y_6089_, v___y_6090_, v___y_6091_, v___y_6092_, v___y_6093_, v___y_6094_, v___y_6095_);
lean_dec(v___y_6095_);
lean_dec_ref(v___y_6094_);
lean_dec(v___y_6093_);
lean_dec_ref(v___y_6092_);
lean_dec(v___y_6091_);
lean_dec_ref(v___y_6090_);
lean_dec(v___y_6089_);
lean_dec_ref(v___y_6088_);
lean_dec(v___y_6087_);
lean_dec(v___y_6086_);
lean_dec(v___y_6085_);
return v_res_6097_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(lean_object* v_cls_6098_, lean_object* v_msg_6099_, lean_object* v___y_6100_, lean_object* v___y_6101_, lean_object* v___y_6102_, lean_object* v___y_6103_, lean_object* v___y_6104_, lean_object* v___y_6105_, lean_object* v___y_6106_, lean_object* v___y_6107_, lean_object* v___y_6108_, lean_object* v___y_6109_, lean_object* v___y_6110_){
_start:
{
lean_object* v___x_6112_; 
v___x_6112_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v_cls_6098_, v_msg_6099_, v___y_6107_, v___y_6108_, v___y_6109_, v___y_6110_);
return v___x_6112_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___boxed(lean_object* v_cls_6113_, lean_object* v_msg_6114_, lean_object* v___y_6115_, lean_object* v___y_6116_, lean_object* v___y_6117_, lean_object* v___y_6118_, lean_object* v___y_6119_, lean_object* v___y_6120_, lean_object* v___y_6121_, lean_object* v___y_6122_, lean_object* v___y_6123_, lean_object* v___y_6124_, lean_object* v___y_6125_, lean_object* v___y_6126_){
_start:
{
lean_object* v_res_6127_; 
v_res_6127_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(v_cls_6113_, v_msg_6114_, v___y_6115_, v___y_6116_, v___y_6117_, v___y_6118_, v___y_6119_, v___y_6120_, v___y_6121_, v___y_6122_, v___y_6123_, v___y_6124_, v___y_6125_);
lean_dec(v___y_6125_);
lean_dec_ref(v___y_6124_);
lean_dec(v___y_6123_);
lean_dec_ref(v___y_6122_);
lean_dec(v___y_6121_);
lean_dec_ref(v___y_6120_);
lean_dec(v___y_6119_);
lean_dec_ref(v___y_6118_);
lean_dec(v___y_6117_);
lean_dec(v___y_6116_);
lean_dec(v___y_6115_);
return v_res_6127_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(lean_object* v_cls_6128_, lean_object* v_msg_6129_, lean_object* v___y_6130_, lean_object* v___y_6131_, lean_object* v___y_6132_, lean_object* v___y_6133_, lean_object* v___y_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_, lean_object* v___y_6137_, lean_object* v___y_6138_, lean_object* v___y_6139_, lean_object* v___y_6140_){
_start:
{
lean_object* v___x_6142_; 
v___x_6142_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v_cls_6128_, v_msg_6129_, v___y_6137_, v___y_6138_, v___y_6139_, v___y_6140_);
return v___x_6142_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___boxed(lean_object* v_cls_6143_, lean_object* v_msg_6144_, lean_object* v___y_6145_, lean_object* v___y_6146_, lean_object* v___y_6147_, lean_object* v___y_6148_, lean_object* v___y_6149_, lean_object* v___y_6150_, lean_object* v___y_6151_, lean_object* v___y_6152_, lean_object* v___y_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_){
_start:
{
lean_object* v_res_6157_; 
v_res_6157_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(v_cls_6143_, v_msg_6144_, v___y_6145_, v___y_6146_, v___y_6147_, v___y_6148_, v___y_6149_, v___y_6150_, v___y_6151_, v___y_6152_, v___y_6153_, v___y_6154_, v___y_6155_);
lean_dec(v___y_6155_);
lean_dec_ref(v___y_6154_);
lean_dec(v___y_6153_);
lean_dec_ref(v___y_6152_);
lean_dec(v___y_6151_);
lean_dec_ref(v___y_6150_);
lean_dec(v___y_6149_);
lean_dec_ref(v___y_6148_);
lean_dec(v___y_6147_);
lean_dec(v___y_6146_);
lean_dec(v___y_6145_);
return v_res_6157_;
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
