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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_bootstrapRelationExpr(lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2_value;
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_129_) == 0)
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
else
{
uint8_t v___x_148_; 
lean_dec_ref_known(v___x_129_, 1);
v___x_148_ = 1;
return v___x_148_;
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
lean_object* v_val_164_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; 
v_val_164_ = lean_ctor_get(v_parent_x3f_163_, 0);
lean_inc(v_val_164_);
lean_dec_ref_known(v_parent_x3f_163_, 1);
v___x_165_ = l_Lean_bootstrapRelationExpr(v_val_164_);
v___x_166_ = l_Lean_Expr_cleanupAnnotations(v___x_165_);
lean_dec_ref(v___x_165_);
v___x_167_ = l_Lean_Expr_isApp(v___x_166_);
if (v___x_167_ == 0)
{
lean_dec_ref(v___x_166_);
return v___x_167_;
}
else
{
lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_166_);
lean_dec_ref(v___x_166_);
v___x_169_ = l_Lean_Expr_isApp(v___x_168_);
if (v___x_169_ == 0)
{
lean_dec_ref(v___x_168_);
return v___x_169_;
}
else
{
lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_168_);
lean_dec_ref(v___x_168_);
v___x_171_ = l_Lean_Expr_isApp(v___x_170_);
if (v___x_171_ == 0)
{
lean_dec_ref(v___x_170_);
return v___x_171_;
}
else
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = l_Lean_Expr_appFnCleanup___redArg(v___x_170_);
lean_dec_ref(v___x_170_);
v___x_173_ = l_Lean_Expr_isApp(v___x_172_);
if (v___x_173_ == 0)
{
lean_dec_ref(v___x_172_);
return v___x_173_;
}
else
{
lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_174_ = l_Lean_Expr_appFnCleanup___redArg(v___x_172_);
lean_dec_ref(v___x_172_);
v___x_175_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__2));
v___x_176_ = l_Lean_Expr_isConstOf(v___x_174_, v___x_175_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___closed__5));
v___x_178_ = l_Lean_Expr_isConstOf(v___x_174_, v___x_177_);
lean_dec_ref(v___x_174_);
return v___x_178_;
}
else
{
lean_dec_ref(v___x_174_);
return v___x_176_;
}
}
}
}
}
}
else
{
uint8_t v___x_179_; 
lean_dec(v_parent_x3f_163_);
v___x_179_ = 0;
return v___x_179_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent___boxed(lean_object* v_parent_x3f_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(v_parent_x3f_180_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__1(lean_object* v_a_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = lean_nat_to_int(v_a_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msgData_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v___x_191_; lean_object* v_env_192_; uint8_t v___x_193_; lean_object* v_env_194_; lean_object* v___x_195_; lean_object* v_toCold_196_; lean_object* v_mctx_197_; lean_object* v_lctx_198_; lean_object* v_options_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_191_ = lean_st_ref_get(v___y_189_);
v_env_192_ = lean_ctor_get(v___x_191_, 0);
lean_inc_ref(v_env_192_);
lean_dec(v___x_191_);
v___x_193_ = 0;
v_env_194_ = l_Lean_Environment_setRecordingDeps(v_env_192_, v___x_193_);
v___x_195_ = lean_st_ref_get(v___y_187_);
v_toCold_196_ = lean_ctor_get(v___y_188_, 0);
v_mctx_197_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_mctx_197_);
lean_dec(v___x_195_);
v_lctx_198_ = lean_ctor_get(v___y_186_, 2);
v_options_199_ = lean_ctor_get(v_toCold_196_, 2);
lean_inc_ref(v_options_199_);
lean_inc_ref(v_lctx_198_);
v___x_200_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_200_, 0, v_env_194_);
lean_ctor_set(v___x_200_, 1, v_mctx_197_);
lean_ctor_set(v___x_200_, 2, v_lctx_198_);
lean_ctor_set(v___x_200_, 3, v_options_199_);
v___x_201_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v_msgData_185_);
v___x_202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msgData_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msgData_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_msg_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_ref_216_; lean_object* v___x_217_; lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_226_; 
v_ref_216_ = lean_ctor_get(v___y_213_, 2);
v___x_217_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v_a_218_ = lean_ctor_get(v___x_217_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_226_ == 0)
{
v___x_220_ = v___x_217_;
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_dec(v___x_217_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; lean_object* v___x_224_; 
lean_inc(v_ref_216_);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v_ref_216_);
lean_ctor_set(v___x_222_, 1, v_a_218_);
if (v_isShared_221_ == 0)
{
lean_ctor_set_tag(v___x_220_, 1);
lean_ctor_set(v___x_220_, 0, v___x_222_);
v___x_224_ = v___x_220_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v___x_222_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msg_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_msg_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
return v_res_233_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__0));
v___x_236_ = l_Lean_stringToMessageData(v___x_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_type_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_){
_start:
{
lean_object* v___x_250_; 
lean_inc_ref(v_type_237_);
v___x_250_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_237_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
if (lean_obj_tag(v___x_250_) == 0)
{
lean_object* v_a_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_263_; 
v_a_251_ = lean_ctor_get(v___x_250_, 0);
v_isSharedCheck_263_ = !lean_is_exclusive(v___x_250_);
if (v_isSharedCheck_263_ == 0)
{
v___x_253_ = v___x_250_;
v_isShared_254_ = v_isSharedCheck_263_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_a_251_);
lean_dec(v___x_250_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_263_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
if (lean_obj_tag(v_a_251_) == 1)
{
lean_object* v_val_255_; lean_object* v___x_257_; 
lean_dec_ref(v_type_237_);
v_val_255_ = lean_ctor_get(v_a_251_, 0);
lean_inc(v_val_255_);
lean_dec_ref_known(v_a_251_, 1);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 0, v_val_255_);
v___x_257_ = v___x_253_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_val_255_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
else
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
lean_del_object(v___x_253_);
lean_dec(v_a_251_);
v___x_259_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___closed__1);
v___x_260_ = l_Lean_indentExpr(v_type_237_);
v___x_261_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_259_);
lean_ctor_set(v___x_261_, 1, v___x_260_);
v___x_262_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v___x_261_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
return v___x_262_;
}
}
}
else
{
lean_object* v_a_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_271_; 
lean_dec_ref(v_type_237_);
v_a_264_ = lean_ctor_get(v___x_250_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_250_);
if (v_isSharedCheck_271_ == 0)
{
v___x_266_ = v___x_250_;
v_isShared_267_ = v_isSharedCheck_271_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_a_264_);
lean_dec(v___x_250_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_271_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v___x_269_; 
if (v_isShared_267_ == 0)
{
v___x_269_ = v___x_266_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_a_264_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_type_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v_type_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec(v___y_277_);
lean_dec_ref(v___y_276_);
lean_dec(v___y_275_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(lean_object* v_type_286_, lean_object* v_u_287_, lean_object* v_instDeclName_288_, lean_object* v_declName_289_, lean_object* v_expectedInst_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_303_ = lean_box(0);
v___x_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_304_, 0, v_u_287_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
lean_inc_ref(v___x_304_);
v___x_305_ = l_Lean_mkConst(v_instDeclName_288_, v___x_304_);
lean_inc_ref(v_type_286_);
v___x_306_ = l_Lean_Expr_app___override(v___x_305_, v_type_286_);
v___x_307_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v___x_306_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; lean_object* v___x_309_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc_n(v_a_308_, 2);
lean_dec_ref_known(v___x_307_, 1);
lean_inc(v_declName_289_);
v___x_309_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_289_, v_a_308_, v_expectedInst_290_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_309_) == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
lean_dec_ref_known(v___x_309_, 1);
v___x_310_ = l_Lean_mkConst(v_declName_289_, v___x_304_);
v___x_311_ = l_Lean_mkAppB(v___x_310_, v_type_286_, v_a_308_);
v___x_312_ = l_Lean_Meta_Sym_canon(v___x_311_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_312_) == 0)
{
lean_object* v_a_313_; lean_object* v___x_314_; 
v_a_313_ = lean_ctor_get(v___x_312_, 0);
lean_inc(v_a_313_);
lean_dec_ref_known(v___x_312_, 1);
v___x_314_ = l_Lean_Meta_Sym_shareCommon(v_a_313_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
return v___x_314_;
}
else
{
return v___x_312_;
}
}
else
{
lean_object* v_a_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_322_; 
lean_dec(v_a_308_);
lean_dec_ref_known(v___x_304_, 2);
lean_dec(v_declName_289_);
lean_dec_ref(v_type_286_);
v_a_315_ = lean_ctor_get(v___x_309_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v___x_309_);
if (v_isSharedCheck_322_ == 0)
{
v___x_317_ = v___x_309_;
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_a_315_);
lean_dec(v___x_309_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_318_ == 0)
{
v___x_320_ = v___x_317_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_a_315_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_304_, 2);
lean_dec_ref(v_expectedInst_290_);
lean_dec(v_declName_289_);
lean_dec_ref(v_type_286_);
return v___x_307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_type_323_ = _args[0];
lean_object* v_u_324_ = _args[1];
lean_object* v_instDeclName_325_ = _args[2];
lean_object* v_declName_326_ = _args[3];
lean_object* v_expectedInst_327_ = _args[4];
lean_object* v___y_328_ = _args[5];
lean_object* v___y_329_ = _args[6];
lean_object* v___y_330_ = _args[7];
lean_object* v___y_331_ = _args[8];
lean_object* v___y_332_ = _args[9];
lean_object* v___y_333_ = _args[10];
lean_object* v___y_334_ = _args[11];
lean_object* v___y_335_ = _args[12];
lean_object* v___y_336_ = _args[13];
lean_object* v___y_337_ = _args[14];
lean_object* v___y_338_ = _args[15];
lean_object* v___y_339_ = _args[16];
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_323_, v_u_324_, v_instDeclName_325_, v_declName_326_, v_expectedInst_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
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
lean_dec_ref(v___y_328_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0(lean_object* v_a_341_, lean_object* v_s_342_){
_start:
{
lean_object* v_toRing_343_; lean_object* v_invFn_x3f_344_; lean_object* v_divFn_x3f_345_; lean_object* v_zpowFn_x3f_346_; lean_object* v_semiringId_x3f_347_; lean_object* v_commSemiringInst_348_; lean_object* v_commRingInst_349_; lean_object* v_noZeroDivInst_x3f_350_; lean_object* v_fieldInst_x3f_351_; lean_object* v_powIdentityInst_x3f_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_384_; 
v_toRing_343_ = lean_ctor_get(v_s_342_, 0);
v_invFn_x3f_344_ = lean_ctor_get(v_s_342_, 1);
v_divFn_x3f_345_ = lean_ctor_get(v_s_342_, 2);
v_zpowFn_x3f_346_ = lean_ctor_get(v_s_342_, 3);
v_semiringId_x3f_347_ = lean_ctor_get(v_s_342_, 4);
v_commSemiringInst_348_ = lean_ctor_get(v_s_342_, 5);
v_commRingInst_349_ = lean_ctor_get(v_s_342_, 6);
v_noZeroDivInst_x3f_350_ = lean_ctor_get(v_s_342_, 7);
v_fieldInst_x3f_351_ = lean_ctor_get(v_s_342_, 8);
v_powIdentityInst_x3f_352_ = lean_ctor_get(v_s_342_, 9);
v_isSharedCheck_384_ = !lean_is_exclusive(v_s_342_);
if (v_isSharedCheck_384_ == 0)
{
v___x_354_ = v_s_342_;
v_isShared_355_ = v_isSharedCheck_384_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_powIdentityInst_x3f_352_);
lean_inc(v_fieldInst_x3f_351_);
lean_inc(v_noZeroDivInst_x3f_350_);
lean_inc(v_commRingInst_349_);
lean_inc(v_commSemiringInst_348_);
lean_inc(v_semiringId_x3f_347_);
lean_inc(v_zpowFn_x3f_346_);
lean_inc(v_divFn_x3f_345_);
lean_inc(v_invFn_x3f_344_);
lean_inc(v_toRing_343_);
lean_dec(v_s_342_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_384_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v_id_356_; lean_object* v_type_357_; lean_object* v_u_358_; lean_object* v_ringInst_359_; lean_object* v_semiringInst_360_; lean_object* v_charInst_x3f_361_; uint8_t v_symbolicChar_362_; lean_object* v_addFn_x3f_363_; lean_object* v_mulFn_x3f_364_; lean_object* v_subFn_x3f_365_; lean_object* v_powFn_x3f_366_; lean_object* v_intCastFn_x3f_367_; lean_object* v_natCastFn_x3f_368_; lean_object* v_natSMulFn_x3f_369_; lean_object* v_intSMulFn_x3f_370_; lean_object* v_one_x3f_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_382_; 
v_id_356_ = lean_ctor_get(v_toRing_343_, 0);
v_type_357_ = lean_ctor_get(v_toRing_343_, 1);
v_u_358_ = lean_ctor_get(v_toRing_343_, 2);
v_ringInst_359_ = lean_ctor_get(v_toRing_343_, 3);
v_semiringInst_360_ = lean_ctor_get(v_toRing_343_, 4);
v_charInst_x3f_361_ = lean_ctor_get(v_toRing_343_, 5);
v_symbolicChar_362_ = lean_ctor_get_uint8(v_toRing_343_, sizeof(void*)*16);
v_addFn_x3f_363_ = lean_ctor_get(v_toRing_343_, 6);
v_mulFn_x3f_364_ = lean_ctor_get(v_toRing_343_, 7);
v_subFn_x3f_365_ = lean_ctor_get(v_toRing_343_, 8);
v_powFn_x3f_366_ = lean_ctor_get(v_toRing_343_, 10);
v_intCastFn_x3f_367_ = lean_ctor_get(v_toRing_343_, 11);
v_natCastFn_x3f_368_ = lean_ctor_get(v_toRing_343_, 12);
v_natSMulFn_x3f_369_ = lean_ctor_get(v_toRing_343_, 13);
v_intSMulFn_x3f_370_ = lean_ctor_get(v_toRing_343_, 14);
v_one_x3f_371_ = lean_ctor_get(v_toRing_343_, 15);
v_isSharedCheck_382_ = !lean_is_exclusive(v_toRing_343_);
if (v_isSharedCheck_382_ == 0)
{
lean_object* v_unused_383_; 
v_unused_383_ = lean_ctor_get(v_toRing_343_, 9);
lean_dec(v_unused_383_);
v___x_373_ = v_toRing_343_;
v_isShared_374_ = v_isSharedCheck_382_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_one_x3f_371_);
lean_inc(v_intSMulFn_x3f_370_);
lean_inc(v_natSMulFn_x3f_369_);
lean_inc(v_natCastFn_x3f_368_);
lean_inc(v_intCastFn_x3f_367_);
lean_inc(v_powFn_x3f_366_);
lean_inc(v_subFn_x3f_365_);
lean_inc(v_mulFn_x3f_364_);
lean_inc(v_addFn_x3f_363_);
lean_inc(v_charInst_x3f_361_);
lean_inc(v_semiringInst_360_);
lean_inc(v_ringInst_359_);
lean_inc(v_u_358_);
lean_inc(v_type_357_);
lean_inc(v_id_356_);
lean_dec(v_toRing_343_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_382_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; lean_object* v___x_377_; 
v___x_375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_375_, 0, v_a_341_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 9, v___x_375_);
v___x_377_ = v___x_373_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_id_356_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_type_357_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_u_358_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v_ringInst_359_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v_semiringInst_360_);
lean_ctor_set(v_reuseFailAlloc_381_, 5, v_charInst_x3f_361_);
lean_ctor_set(v_reuseFailAlloc_381_, 6, v_addFn_x3f_363_);
lean_ctor_set(v_reuseFailAlloc_381_, 7, v_mulFn_x3f_364_);
lean_ctor_set(v_reuseFailAlloc_381_, 8, v_subFn_x3f_365_);
lean_ctor_set(v_reuseFailAlloc_381_, 9, v___x_375_);
lean_ctor_set(v_reuseFailAlloc_381_, 10, v_powFn_x3f_366_);
lean_ctor_set(v_reuseFailAlloc_381_, 11, v_intCastFn_x3f_367_);
lean_ctor_set(v_reuseFailAlloc_381_, 12, v_natCastFn_x3f_368_);
lean_ctor_set(v_reuseFailAlloc_381_, 13, v_natSMulFn_x3f_369_);
lean_ctor_set(v_reuseFailAlloc_381_, 14, v_intSMulFn_x3f_370_);
lean_ctor_set(v_reuseFailAlloc_381_, 15, v_one_x3f_371_);
lean_ctor_set_uint8(v_reuseFailAlloc_381_, sizeof(void*)*16, v_symbolicChar_362_);
v___x_377_ = v_reuseFailAlloc_381_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
lean_object* v___x_379_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 0, v___x_377_);
v___x_379_ = v___x_354_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v___x_377_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_invFn_x3f_344_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_divFn_x3f_345_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v_zpowFn_x3f_346_);
lean_ctor_set(v_reuseFailAlloc_380_, 4, v_semiringId_x3f_347_);
lean_ctor_set(v_reuseFailAlloc_380_, 5, v_commSemiringInst_348_);
lean_ctor_set(v_reuseFailAlloc_380_, 6, v_commRingInst_349_);
lean_ctor_set(v_reuseFailAlloc_380_, 7, v_noZeroDivInst_x3f_350_);
lean_ctor_set(v_reuseFailAlloc_380_, 8, v_fieldInst_x3f_351_);
lean_ctor_set(v_reuseFailAlloc_380_, 9, v_powIdentityInst_x3f_352_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
if (lean_obj_tag(v___x_408_) == 0)
{
lean_object* v_a_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_449_; 
v_a_409_ = lean_ctor_get(v___x_408_, 0);
v_isSharedCheck_449_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_449_ == 0)
{
v___x_411_ = v___x_408_;
v_isShared_412_ = v_isSharedCheck_449_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_a_409_);
lean_dec(v___x_408_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_449_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v_toRing_413_; lean_object* v_negFn_x3f_414_; 
v_toRing_413_ = lean_ctor_get(v_a_409_, 0);
lean_inc_ref(v_toRing_413_);
lean_dec(v_a_409_);
v_negFn_x3f_414_ = lean_ctor_get(v_toRing_413_, 9);
if (lean_obj_tag(v_negFn_x3f_414_) == 1)
{
lean_object* v_val_415_; lean_object* v___x_417_; 
lean_inc_ref(v_negFn_x3f_414_);
lean_dec_ref(v_toRing_413_);
v_val_415_ = lean_ctor_get(v_negFn_x3f_414_, 0);
lean_inc(v_val_415_);
lean_dec_ref_known(v_negFn_x3f_414_, 1);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 0, v_val_415_);
v___x_417_ = v___x_411_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_val_415_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
else
{
lean_object* v_type_419_; lean_object* v_u_420_; lean_object* v_ringInst_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v_expectedInst_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
lean_del_object(v___x_411_);
v_type_419_ = lean_ctor_get(v_toRing_413_, 1);
lean_inc_ref_n(v_type_419_, 2);
v_u_420_ = lean_ctor_get(v_toRing_413_, 2);
lean_inc_n(v_u_420_, 2);
v_ringInst_421_ = lean_ctor_get(v_toRing_413_, 3);
lean_inc_ref(v_ringInst_421_);
lean_dec_ref(v_toRing_413_);
v___x_422_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__4));
v___x_423_ = lean_box(0);
v___x_424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_424_, 0, v_u_420_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v___x_425_ = l_Lean_mkConst(v___x_422_, v___x_424_);
v_expectedInst_426_ = l_Lean_mkAppB(v___x_425_, v_type_419_, v_ringInst_421_);
v___x_427_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___closed__5));
v___x_428_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
v___x_429_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_419_, v_u_420_, v___x_427_, v___x_428_, v_expectedInst_426_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
if (lean_obj_tag(v___x_429_) == 0)
{
lean_object* v_a_430_; lean_object* v___f_431_; lean_object* v___x_432_; 
v_a_430_ = lean_ctor_get(v___x_429_, 0);
lean_inc_n(v_a_430_, 2);
lean_dec_ref_known(v___x_429_, 1);
v___f_431_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___lam__0), 2, 1);
lean_closure_set(v___f_431_, 0, v_a_430_);
v___x_432_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_431_, v___y_396_, v___y_402_);
if (lean_obj_tag(v___x_432_) == 0)
{
lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_439_; 
v_isSharedCheck_439_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_439_ == 0)
{
lean_object* v_unused_440_; 
v_unused_440_ = lean_ctor_get(v___x_432_, 0);
lean_dec(v_unused_440_);
v___x_434_ = v___x_432_;
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
else
{
lean_dec(v___x_432_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 0, v_a_430_);
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v_a_430_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
else
{
lean_object* v_a_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_448_; 
lean_dec(v_a_430_);
v_a_441_ = lean_ctor_get(v___x_432_, 0);
v_isSharedCheck_448_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_448_ == 0)
{
v___x_443_ = v___x_432_;
v_isShared_444_ = v_isSharedCheck_448_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_a_441_);
lean_dec(v___x_432_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_448_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___x_446_; 
if (v_isShared_444_ == 0)
{
v___x_446_ = v___x_443_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_a_441_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
}
else
{
return v___x_429_;
}
}
}
}
else
{
lean_object* v_a_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
v_a_450_ = lean_ctor_get(v___x_408_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_408_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_a_450_);
lean_dec(v___x_408_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0___boxed(lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(lean_object* v_inst_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
if (lean_obj_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_497_; 
v_a_485_ = lean_ctor_get(v___x_484_, 0);
v_isSharedCheck_497_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_497_ == 0)
{
v___x_487_ = v___x_484_;
v_isShared_488_ = v_isSharedCheck_497_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_dec(v___x_484_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_497_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; size_t v___x_490_; size_t v___x_491_; uint8_t v___x_492_; lean_object* v___x_493_; lean_object* v___x_495_; 
v___x_489_ = l_Lean_Expr_appArg_x21(v_a_485_);
lean_dec(v_a_485_);
v___x_490_ = lean_ptr_addr(v___x_489_);
lean_dec_ref(v___x_489_);
v___x_491_ = lean_ptr_addr(v_inst_471_);
v___x_492_ = lean_usize_dec_eq(v___x_490_, v___x_491_);
v___x_493_ = lean_box(v___x_492_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_493_);
v___x_495_ = v___x_487_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v___x_493_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
}
else
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
v_a_498_ = lean_ctor_get(v___x_484_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_484_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_484_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0___boxed(lean_object* v_inst_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(v_inst_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v___y_507_);
lean_dec_ref(v_inst_506_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(lean_object* v_e_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_520_, v_a_529_);
if (lean_obj_tag(v___x_539_) == 0)
{
lean_object* v_a_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v_a_540_ = lean_ctor_get(v___x_539_, 0);
lean_inc(v_a_540_);
lean_dec_ref_known(v___x_539_, 1);
v___x_541_ = l_Lean_Expr_cleanupAnnotations(v_a_540_);
lean_dec(v_a_540_);
v___x_542_ = l_Lean_Expr_isApp(v___x_541_);
if (v___x_542_ == 0)
{
lean_dec_ref(v___x_541_);
goto v___jp_533_;
}
else
{
lean_object* v___x_543_; uint8_t v___x_544_; 
v___x_543_ = l_Lean_Expr_appFnCleanup___redArg(v___x_541_);
v___x_544_ = l_Lean_Expr_isApp(v___x_543_);
if (v___x_544_ == 0)
{
lean_dec_ref(v___x_543_);
lean_dec_ref(v___x_541_);
goto v___jp_533_;
}
else
{
lean_object* v___x_545_; uint8_t v___x_546_; 
v___x_545_ = l_Lean_Expr_appFnCleanup___redArg(v___x_543_);
v___x_546_ = l_Lean_Expr_isApp(v___x_545_);
if (v___x_546_ == 0)
{
lean_dec_ref(v___x_545_);
lean_dec_ref(v___x_543_);
lean_dec_ref(v___x_541_);
goto v___jp_533_;
}
else
{
lean_object* v_arg_547_; lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v___x_550_; 
v_arg_547_ = lean_ctor_get(v___x_543_, 1);
lean_inc_ref(v_arg_547_);
lean_dec_ref(v___x_543_);
v___x_548_ = l_Lean_Expr_appFnCleanup___redArg(v___x_545_);
lean_dec_ref(v___x_545_);
v___x_549_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_550_ = l_Lean_Expr_isConstOf(v___x_548_, v___x_549_);
if (v___x_550_ == 0)
{
lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_551_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__11));
v___x_552_ = l_Lean_Expr_isConstOf(v___x_548_, v___x_551_);
lean_dec_ref(v___x_548_);
if (v___x_552_ == 0)
{
lean_dec_ref(v_arg_547_);
lean_dec_ref(v___x_541_);
goto v___jp_533_;
}
else
{
lean_object* v_arg_553_; lean_object* v___x_554_; 
v_arg_553_ = lean_ctor_get(v___x_541_, 1);
lean_inc_ref(v_arg_553_);
lean_dec_ref(v___x_541_);
v___x_554_ = l_Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0(v_arg_547_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
lean_dec_ref(v_arg_547_);
if (lean_obj_tag(v___x_554_) == 0)
{
lean_object* v_a_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_610_; 
v_a_555_ = lean_ctor_get(v___x_554_, 0);
v_isSharedCheck_610_ = !lean_is_exclusive(v___x_554_);
if (v_isSharedCheck_610_ == 0)
{
v___x_557_ = v___x_554_;
v_isShared_558_ = v_isSharedCheck_610_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_a_555_);
lean_dec(v___x_554_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_610_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
uint8_t v___x_559_; 
v___x_559_ = lean_unbox(v_a_555_);
lean_dec(v_a_555_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; lean_object* v___x_562_; 
lean_dec_ref(v_arg_553_);
v___x_560_ = lean_box(0);
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 0, v___x_560_);
v___x_562_ = v___x_557_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_560_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
else
{
lean_object* v___x_564_; uint8_t v___x_565_; 
lean_del_object(v___x_557_);
v___x_564_ = l_Lean_Expr_cleanupAnnotations(v_arg_553_);
lean_dec_ref(v_arg_553_);
v___x_565_ = l_Lean_Expr_isApp(v___x_564_);
if (v___x_565_ == 0)
{
lean_dec_ref(v___x_564_);
goto v___jp_536_;
}
else
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = l_Lean_Expr_appFnCleanup___redArg(v___x_564_);
lean_dec_ref(v___x_564_);
v___x_567_ = l_Lean_Expr_isApp(v___x_566_);
if (v___x_567_ == 0)
{
lean_dec_ref(v___x_566_);
goto v___jp_536_;
}
else
{
lean_object* v___x_568_; uint8_t v___x_569_; 
v___x_568_ = l_Lean_Expr_appFnCleanup___redArg(v___x_566_);
v___x_569_ = l_Lean_Expr_isApp(v___x_568_);
if (v___x_569_ == 0)
{
lean_dec_ref(v___x_568_);
lean_dec_ref(v___x_566_);
goto v___jp_536_;
}
else
{
lean_object* v___x_570_; uint8_t v___x_571_; 
v___x_570_ = l_Lean_Expr_appFnCleanup___redArg(v___x_568_);
lean_dec_ref(v___x_568_);
v___x_571_ = l_Lean_Expr_isConstOf(v___x_570_, v___x_549_);
lean_dec_ref(v___x_570_);
if (v___x_571_ == 0)
{
lean_dec_ref(v___x_566_);
goto v___jp_536_;
}
else
{
lean_object* v_arg_572_; lean_object* v___x_573_; 
v_arg_572_ = lean_ctor_get(v___x_566_, 1);
lean_inc_ref(v_arg_572_);
lean_dec_ref(v___x_566_);
v___x_573_ = l_Lean_Meta_getNatValue_x3f(v_arg_572_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
lean_dec_ref(v_arg_572_);
if (lean_obj_tag(v___x_573_) == 0)
{
lean_object* v_a_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_601_; 
v_a_574_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_601_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_601_ == 0)
{
v___x_576_ = v___x_573_;
v_isShared_577_ = v_isSharedCheck_601_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_a_574_);
lean_dec(v___x_573_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_601_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
if (lean_obj_tag(v_a_574_) == 1)
{
lean_object* v_val_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_596_; 
v_val_578_ = lean_ctor_get(v_a_574_, 0);
v_isSharedCheck_596_ = !lean_is_exclusive(v_a_574_);
if (v_isSharedCheck_596_ == 0)
{
v___x_580_ = v_a_574_;
v_isShared_581_ = v_isSharedCheck_596_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_val_578_);
lean_dec(v_a_574_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_596_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_nat_dec_eq(v_val_578_, v___x_582_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_587_; 
v___x_584_ = lean_nat_to_int(v_val_578_);
v___x_585_ = lean_int_neg(v___x_584_);
lean_dec(v___x_584_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v___x_585_);
v___x_587_ = v___x_580_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_585_);
v___x_587_ = v_reuseFailAlloc_591_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
lean_object* v___x_589_; 
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_587_);
v___x_589_ = v___x_576_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
else
{
lean_object* v___x_592_; lean_object* v___x_594_; 
lean_del_object(v___x_580_);
lean_dec(v_val_578_);
v___x_592_ = lean_box(0);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_592_);
v___x_594_ = v___x_576_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_592_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
}
}
else
{
lean_object* v___x_597_; lean_object* v___x_599_; 
lean_dec(v_a_574_);
v___x_597_ = lean_box(0);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_597_);
v___x_599_ = v___x_576_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v___x_597_);
v___x_599_ = v_reuseFailAlloc_600_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
return v___x_599_;
}
}
}
}
else
{
lean_object* v_a_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_609_; 
v_a_602_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_609_ == 0)
{
v___x_604_ = v___x_573_;
v_isShared_605_ = v_isSharedCheck_609_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_a_602_);
lean_dec(v___x_573_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_609_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v___x_607_; 
if (v_isShared_605_ == 0)
{
v___x_607_ = v___x_604_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v_a_602_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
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
lean_object* v_a_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_618_; 
lean_dec_ref(v_arg_553_);
v_a_611_ = lean_ctor_get(v___x_554_, 0);
v_isSharedCheck_618_ = !lean_is_exclusive(v___x_554_);
if (v_isSharedCheck_618_ == 0)
{
v___x_613_ = v___x_554_;
v_isShared_614_ = v_isSharedCheck_618_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_a_611_);
lean_dec(v___x_554_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_618_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v___x_616_; 
if (v_isShared_614_ == 0)
{
v___x_616_ = v___x_613_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_a_611_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
return v___x_616_;
}
}
}
}
}
else
{
lean_object* v___x_619_; 
lean_dec_ref(v___x_548_);
lean_dec_ref(v___x_541_);
v___x_619_ = l_Lean_Meta_getNatValue_x3f(v_arg_547_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
lean_dec_ref(v_arg_547_);
if (lean_obj_tag(v___x_619_) == 0)
{
lean_object* v_a_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_640_; 
v_a_620_ = lean_ctor_get(v___x_619_, 0);
v_isSharedCheck_640_ = !lean_is_exclusive(v___x_619_);
if (v_isSharedCheck_640_ == 0)
{
v___x_622_ = v___x_619_;
v_isShared_623_ = v_isSharedCheck_640_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_a_620_);
lean_dec(v___x_619_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_640_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
if (lean_obj_tag(v_a_620_) == 1)
{
lean_object* v_val_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_635_; 
v_val_624_ = lean_ctor_get(v_a_620_, 0);
v_isSharedCheck_635_ = !lean_is_exclusive(v_a_620_);
if (v_isSharedCheck_635_ == 0)
{
v___x_626_ = v_a_620_;
v_isShared_627_ = v_isSharedCheck_635_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_val_624_);
lean_dec(v_a_620_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_635_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_628_ = lean_nat_to_int(v_val_624_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 0, v___x_628_);
v___x_630_ = v___x_626_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_628_);
v___x_630_ = v_reuseFailAlloc_634_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_632_; 
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 0, v___x_630_);
v___x_632_ = v___x_622_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_630_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
}
else
{
lean_object* v___x_636_; lean_object* v___x_638_; 
lean_dec(v_a_620_);
v___x_636_ = lean_box(0);
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 0, v___x_636_);
v___x_638_ = v___x_622_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_636_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
}
}
else
{
lean_object* v_a_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_648_; 
v_a_641_ = lean_ctor_get(v___x_619_, 0);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_619_);
if (v_isSharedCheck_648_ == 0)
{
v___x_643_ = v___x_619_;
v_isShared_644_ = v_isSharedCheck_648_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_a_641_);
lean_dec(v___x_619_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_648_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_646_; 
if (v_isShared_644_ == 0)
{
v___x_646_ = v___x_643_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_a_641_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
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
lean_object* v_a_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_656_; 
v_a_649_ = lean_ctor_get(v___x_539_, 0);
v_isSharedCheck_656_ = !lean_is_exclusive(v___x_539_);
if (v_isSharedCheck_656_ == 0)
{
v___x_651_ = v___x_539_;
v_isShared_652_ = v_isSharedCheck_656_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_a_649_);
lean_dec(v___x_539_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_656_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v___x_654_; 
if (v_isShared_652_ == 0)
{
v___x_654_ = v___x_651_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_a_649_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
v___jp_533_:
{
lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_534_ = lean_box(0);
v___x_535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_535_, 0, v___x_534_);
return v___x_535_;
}
v___jp_536_:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = lean_box(0);
v___x_538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_538_, 0, v___x_537_);
return v___x_538_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f___boxed(lean_object* v_e_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(v_e_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
lean_dec(v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
lean_dec_ref(v_a_665_);
lean_dec(v_a_664_);
lean_dec_ref(v_a_663_);
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
lean_dec(v_a_660_);
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_671_, lean_object* v_msg_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_msg_672_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_686_, lean_object* v_msg_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4(v_00_u03b1_686_, v_msg_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0(lean_object* v_a_701_, lean_object* v_s_702_){
_start:
{
lean_object* v_toRing_703_; lean_object* v_divFn_x3f_704_; lean_object* v_zpowFn_x3f_705_; lean_object* v_semiringId_x3f_706_; lean_object* v_commSemiringInst_707_; lean_object* v_commRingInst_708_; lean_object* v_noZeroDivInst_x3f_709_; lean_object* v_fieldInst_x3f_710_; lean_object* v_powIdentityInst_x3f_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_719_; 
v_toRing_703_ = lean_ctor_get(v_s_702_, 0);
v_divFn_x3f_704_ = lean_ctor_get(v_s_702_, 2);
v_zpowFn_x3f_705_ = lean_ctor_get(v_s_702_, 3);
v_semiringId_x3f_706_ = lean_ctor_get(v_s_702_, 4);
v_commSemiringInst_707_ = lean_ctor_get(v_s_702_, 5);
v_commRingInst_708_ = lean_ctor_get(v_s_702_, 6);
v_noZeroDivInst_x3f_709_ = lean_ctor_get(v_s_702_, 7);
v_fieldInst_x3f_710_ = lean_ctor_get(v_s_702_, 8);
v_powIdentityInst_x3f_711_ = lean_ctor_get(v_s_702_, 9);
v_isSharedCheck_719_ = !lean_is_exclusive(v_s_702_);
if (v_isSharedCheck_719_ == 0)
{
lean_object* v_unused_720_; 
v_unused_720_ = lean_ctor_get(v_s_702_, 1);
lean_dec(v_unused_720_);
v___x_713_ = v_s_702_;
v_isShared_714_ = v_isSharedCheck_719_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_powIdentityInst_x3f_711_);
lean_inc(v_fieldInst_x3f_710_);
lean_inc(v_noZeroDivInst_x3f_709_);
lean_inc(v_commRingInst_708_);
lean_inc(v_commSemiringInst_707_);
lean_inc(v_semiringId_x3f_706_);
lean_inc(v_zpowFn_x3f_705_);
lean_inc(v_divFn_x3f_704_);
lean_inc(v_toRing_703_);
lean_dec(v_s_702_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_719_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_715_, 0, v_a_701_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v___x_715_);
v___x_717_ = v___x_713_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_toRing_703_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v___x_715_);
lean_ctor_set(v_reuseFailAlloc_718_, 2, v_divFn_x3f_704_);
lean_ctor_set(v_reuseFailAlloc_718_, 3, v_zpowFn_x3f_705_);
lean_ctor_set(v_reuseFailAlloc_718_, 4, v_semiringId_x3f_706_);
lean_ctor_set(v_reuseFailAlloc_718_, 5, v_commSemiringInst_707_);
lean_ctor_set(v_reuseFailAlloc_718_, 6, v_commRingInst_708_);
lean_ctor_set(v_reuseFailAlloc_718_, 7, v_noZeroDivInst_x3f_709_);
lean_ctor_set(v_reuseFailAlloc_718_, 8, v_fieldInst_x3f_710_);
lean_ctor_set(v_reuseFailAlloc_718_, 9, v_powIdentityInst_x3f_711_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
return v___x_717_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__7));
v___x_737_ = l_Lean_stringToMessageData(v___x_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
if (lean_obj_tag(v___x_750_) == 0)
{
lean_object* v_a_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_798_; 
v_a_751_ = lean_ctor_get(v___x_750_, 0);
v_isSharedCheck_798_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_798_ == 0)
{
v___x_753_ = v___x_750_;
v_isShared_754_ = v_isSharedCheck_798_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_a_751_);
lean_dec(v___x_750_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_798_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v_fieldInst_x3f_755_; 
v_fieldInst_x3f_755_ = lean_ctor_get(v_a_751_, 8);
if (lean_obj_tag(v_fieldInst_x3f_755_) == 1)
{
lean_object* v_invFn_x3f_756_; 
lean_inc_ref(v_fieldInst_x3f_755_);
v_invFn_x3f_756_ = lean_ctor_get(v_a_751_, 1);
if (lean_obj_tag(v_invFn_x3f_756_) == 1)
{
lean_object* v_val_757_; lean_object* v___x_759_; 
lean_inc_ref(v_invFn_x3f_756_);
lean_dec_ref_known(v_fieldInst_x3f_755_, 1);
lean_dec(v_a_751_);
v_val_757_ = lean_ctor_get(v_invFn_x3f_756_, 0);
lean_inc(v_val_757_);
lean_dec_ref_known(v_invFn_x3f_756_, 1);
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 0, v_val_757_);
v___x_759_ = v___x_753_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_val_757_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
else
{
lean_object* v_toRing_761_; lean_object* v_val_762_; lean_object* v_type_763_; lean_object* v_u_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v_expectedInst_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
lean_del_object(v___x_753_);
v_toRing_761_ = lean_ctor_get(v_a_751_, 0);
lean_inc_ref(v_toRing_761_);
lean_dec(v_a_751_);
v_val_762_ = lean_ctor_get(v_fieldInst_x3f_755_, 0);
lean_inc(v_val_762_);
lean_dec_ref_known(v_fieldInst_x3f_755_, 1);
v_type_763_ = lean_ctor_get(v_toRing_761_, 1);
lean_inc_ref_n(v_type_763_, 2);
v_u_764_ = lean_ctor_get(v_toRing_761_, 2);
lean_inc_n(v_u_764_, 2);
lean_dec_ref(v_toRing_761_);
v___x_765_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__2));
v___x_766_ = lean_box(0);
v___x_767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_767_, 0, v_u_764_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
v___x_768_ = l_Lean_mkConst(v___x_765_, v___x_767_);
v_expectedInst_769_ = l_Lean_mkAppB(v___x_768_, v_type_763_, v_val_762_);
v___x_770_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__4));
v___x_771_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6));
v___x_772_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2(v_type_763_, v_u_764_, v___x_770_, v___x_771_, v_expectedInst_769_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
if (lean_obj_tag(v___x_772_) == 0)
{
lean_object* v_a_773_; lean_object* v___f_774_; lean_object* v___x_775_; 
v_a_773_ = lean_ctor_get(v___x_772_, 0);
lean_inc_n(v_a_773_, 2);
lean_dec_ref_known(v___x_772_, 1);
v___f_774_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___lam__0), 2, 1);
lean_closure_set(v___f_774_, 0, v_a_773_);
v___x_775_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_774_, v___y_738_, v___y_744_);
if (lean_obj_tag(v___x_775_) == 0)
{
lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_782_ == 0)
{
lean_object* v_unused_783_; 
v_unused_783_ = lean_ctor_get(v___x_775_, 0);
lean_dec(v_unused_783_);
v___x_777_ = v___x_775_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_dec(v___x_775_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v_a_773_);
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_a_773_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
else
{
lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_791_; 
lean_dec(v_a_773_);
v_a_784_ = lean_ctor_get(v___x_775_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_791_ == 0)
{
v___x_786_ = v___x_775_;
v_isShared_787_ = v_isSharedCheck_791_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_dec(v___x_775_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_791_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_789_; 
if (v_isShared_787_ == 0)
{
v___x_789_ = v___x_786_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_a_784_);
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
else
{
return v___x_772_;
}
}
}
else
{
lean_object* v_toRing_792_; lean_object* v_type_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
lean_del_object(v___x_753_);
v_toRing_792_ = lean_ctor_get(v_a_751_, 0);
lean_inc_ref(v_toRing_792_);
lean_dec(v_a_751_);
v_type_793_ = lean_ctor_get(v_toRing_792_, 1);
lean_inc_ref(v_type_793_);
lean_dec_ref(v_toRing_792_);
v___x_794_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__8);
v___x_795_ = l_Lean_indentExpr(v_type_793_);
v___x_796_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_794_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v___x_797_ = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v___x_796_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
return v___x_797_;
}
}
}
else
{
lean_object* v_a_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_806_; 
v_a_799_ = lean_ctor_get(v___x_750_, 0);
v_isSharedCheck_806_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_806_ == 0)
{
v___x_801_ = v___x_750_;
v_isShared_802_ = v_isSharedCheck_806_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_a_799_);
lean_dec(v___x_750_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_806_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_804_; 
if (v_isShared_802_ == 0)
{
v___x_804_ = v___x_801_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_a_799_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___boxed(lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(lean_object* v_inst_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_866_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_866_ == 0)
{
v___x_836_ = v___x_833_;
v_isShared_837_ = v_isSharedCheck_866_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_a_834_);
lean_dec(v___x_833_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_866_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_fieldInst_x3f_838_; 
v_fieldInst_x3f_838_ = lean_ctor_get(v_a_834_, 8);
lean_inc(v_fieldInst_x3f_838_);
lean_dec(v_a_834_);
if (lean_obj_tag(v_fieldInst_x3f_838_) == 0)
{
uint8_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_842_; 
v___x_839_ = 0;
v___x_840_ = lean_box(v___x_839_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_840_);
v___x_842_ = v___x_836_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_840_);
v___x_842_ = v_reuseFailAlloc_843_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
return v___x_842_;
}
}
else
{
lean_object* v___x_844_; 
lean_dec_ref_known(v_fieldInst_x3f_838_, 1);
lean_del_object(v___x_836_);
v___x_844_ = l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0(v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
if (lean_obj_tag(v___x_844_) == 0)
{
lean_object* v_a_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_857_; 
v_a_845_ = lean_ctor_get(v___x_844_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_844_);
if (v_isSharedCheck_857_ == 0)
{
v___x_847_ = v___x_844_;
v_isShared_848_ = v_isSharedCheck_857_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_a_845_);
lean_dec(v___x_844_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_857_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_849_; size_t v___x_850_; size_t v___x_851_; uint8_t v___x_852_; lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_849_ = l_Lean_Expr_appArg_x21(v_a_845_);
lean_dec(v_a_845_);
v___x_850_ = lean_ptr_addr(v___x_849_);
lean_dec_ref(v___x_849_);
v___x_851_ = lean_ptr_addr(v_inst_820_);
v___x_852_ = lean_usize_dec_eq(v___x_850_, v___x_851_);
v___x_853_ = lean_box(v___x_852_);
if (v_isShared_848_ == 0)
{
lean_ctor_set(v___x_847_, 0, v___x_853_);
v___x_855_ = v___x_847_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_853_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
v_a_858_ = lean_ctor_get(v___x_844_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_844_);
if (v_isSharedCheck_865_ == 0)
{
v___x_860_ = v___x_844_;
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_844_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
}
}
else
{
lean_object* v_a_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_874_; 
v_a_867_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_874_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_874_ == 0)
{
v___x_869_ = v___x_833_;
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_a_867_);
lean_dec(v___x_833_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_872_; 
if (v_isShared_870_ == 0)
{
v___x_872_ = v___x_869_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v_a_867_);
v___x_872_ = v_reuseFailAlloc_873_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
return v___x_872_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst___boxed(lean_object* v_inst_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(v_inst_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
lean_dec(v_a_886_);
lean_dec_ref(v_a_885_);
lean_dec(v_a_884_);
lean_dec_ref(v_a_883_);
lean_dec(v_a_882_);
lean_dec_ref(v_a_881_);
lean_dec(v_a_880_);
lean_dec_ref(v_a_879_);
lean_dec(v_a_878_);
lean_dec(v_a_877_);
lean_dec_ref(v_a_876_);
lean_dec_ref(v_inst_875_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(lean_object* v_expected_889_, lean_object* v_proof_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_){
_start:
{
lean_object* v___x_899_; 
v___x_899_ = l_Lean_Meta_Sym_canon(v_expected_889_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_);
if (lean_obj_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v___x_901_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = l_Lean_Meta_Sym_shareCommon(v_a_900_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_);
if (lean_obj_tag(v___x_901_) == 0)
{
lean_object* v_a_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v_a_902_ = lean_ctor_get(v___x_901_, 0);
lean_inc_n(v_a_902_, 2);
lean_dec_ref_known(v___x_901_, 1);
v___x_903_ = l_Lean_Meta_mkExpectedPropHint(v_proof_890_, v_a_902_);
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = l_Lean_Meta_Grind_pushNewFactCore___redArg(v_a_902_, v___x_903_, v___x_904_, v_a_891_);
return v___x_905_;
}
else
{
lean_object* v_a_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_913_; 
lean_dec_ref(v_proof_890_);
v_a_906_ = lean_ctor_get(v___x_901_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_901_);
if (v_isSharedCheck_913_ == 0)
{
v___x_908_ = v___x_901_;
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_a_906_);
lean_dec(v___x_901_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_911_; 
if (v_isShared_909_ == 0)
{
v___x_911_ = v___x_908_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_a_906_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
}
else
{
lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_921_; 
lean_dec_ref(v_proof_890_);
v_a_914_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_921_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_921_ == 0)
{
v___x_916_ = v___x_899_;
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_dec(v___x_899_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_919_; 
if (v_isShared_917_ == 0)
{
v___x_919_ = v___x_916_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_914_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg___boxed(lean_object* v_expected_922_, lean_object* v_proof_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_expected_922_, v_proof_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec(v_a_928_);
lean_dec_ref(v_a_927_);
lean_dec(v_a_926_);
lean_dec_ref(v_a_925_);
lean_dec(v_a_924_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(lean_object* v_expected_933_, lean_object* v_proof_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_expected_933_, v_proof_934_, v_a_936_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___boxed(lean_object* v_expected_948_, lean_object* v_proof_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact(v_expected_948_, v_proof_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_);
lean_dec(v_a_960_);
lean_dec_ref(v_a_959_);
lean_dec(v_a_958_);
lean_dec_ref(v_a_957_);
lean_dec(v_a_956_);
lean_dec_ref(v_a_955_);
lean_dec(v_a_954_);
lean_dec_ref(v_a_953_);
lean_dec(v_a_952_);
lean_dec(v_a_951_);
lean_dec_ref(v_a_950_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_963_, lean_object* v_x_964_, lean_object* v_x_965_, lean_object* v_x_966_){
_start:
{
lean_object* v_ks_967_; lean_object* v_vs_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_992_; 
v_ks_967_ = lean_ctor_get(v_x_963_, 0);
v_vs_968_ = lean_ctor_get(v_x_963_, 1);
v_isSharedCheck_992_ = !lean_is_exclusive(v_x_963_);
if (v_isSharedCheck_992_ == 0)
{
v___x_970_ = v_x_963_;
v_isShared_971_ = v_isSharedCheck_992_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_vs_968_);
lean_inc(v_ks_967_);
lean_dec(v_x_963_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_992_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_972_; uint8_t v___x_973_; 
v___x_972_ = lean_array_get_size(v_ks_967_);
v___x_973_ = lean_nat_dec_lt(v_x_964_, v___x_972_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_977_; 
lean_dec(v_x_964_);
v___x_974_ = lean_array_push(v_ks_967_, v_x_965_);
v___x_975_ = lean_array_push(v_vs_968_, v_x_966_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 1, v___x_975_);
lean_ctor_set(v___x_970_, 0, v___x_974_);
v___x_977_ = v___x_970_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v___x_975_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
else
{
lean_object* v_k_x27_979_; uint8_t v___x_980_; 
v_k_x27_979_ = lean_array_fget_borrowed(v_ks_967_, v_x_964_);
v___x_980_ = lean_expr_eqv(v_x_965_, v_k_x27_979_);
if (v___x_980_ == 0)
{
lean_object* v___x_982_; 
if (v_isShared_971_ == 0)
{
v___x_982_ = v___x_970_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_ks_967_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v_vs_968_);
v___x_982_ = v_reuseFailAlloc_986_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = lean_unsigned_to_nat(1u);
v___x_984_ = lean_nat_add(v_x_964_, v___x_983_);
lean_dec(v_x_964_);
v_x_963_ = v___x_982_;
v_x_964_ = v___x_984_;
goto _start;
}
}
else
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_990_; 
v___x_987_ = lean_array_fset(v_ks_967_, v_x_964_, v_x_965_);
v___x_988_ = lean_array_fset(v_vs_968_, v_x_964_, v_x_966_);
lean_dec(v_x_964_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 1, v___x_988_);
lean_ctor_set(v___x_970_, 0, v___x_987_);
v___x_990_ = v___x_970_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v___x_988_);
v___x_990_ = v_reuseFailAlloc_991_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
return v___x_990_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(lean_object* v_n_993_, lean_object* v_k_994_, lean_object* v_v_995_){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = lean_unsigned_to_nat(0u);
v___x_997_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(v_n_993_, v___x_996_, v_k_994_, v_v_995_);
return v___x_997_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(lean_object* v_x_999_, size_t v_x_1000_, size_t v_x_1001_, lean_object* v_x_1002_, lean_object* v_x_1003_){
_start:
{
if (lean_obj_tag(v_x_999_) == 0)
{
lean_object* v_es_1004_; size_t v___x_1005_; size_t v___x_1006_; lean_object* v_j_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; 
v_es_1004_ = lean_ctor_get(v_x_999_, 0);
v___x_1005_ = ((size_t)31ULL);
v___x_1006_ = lean_usize_land(v_x_1000_, v___x_1005_);
v_j_1007_ = lean_usize_to_nat(v___x_1006_);
v___x_1008_ = lean_array_get_size(v_es_1004_);
v___x_1009_ = lean_nat_dec_lt(v_j_1007_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_dec(v_j_1007_);
lean_dec(v_x_1003_);
lean_dec_ref(v_x_1002_);
return v_x_999_;
}
else
{
lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1048_; 
lean_inc_ref(v_es_1004_);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_x_999_);
if (v_isSharedCheck_1048_ == 0)
{
lean_object* v_unused_1049_; 
v_unused_1049_ = lean_ctor_get(v_x_999_, 0);
lean_dec(v_unused_1049_);
v___x_1011_ = v_x_999_;
v_isShared_1012_ = v_isSharedCheck_1048_;
goto v_resetjp_1010_;
}
else
{
lean_dec(v_x_999_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1048_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v_v_1013_; lean_object* v___x_1014_; lean_object* v_xs_x27_1015_; lean_object* v___y_1017_; 
v_v_1013_ = lean_array_fget(v_es_1004_, v_j_1007_);
v___x_1014_ = lean_box(0);
v_xs_x27_1015_ = lean_array_fset(v_es_1004_, v_j_1007_, v___x_1014_);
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
v___x_1027_ = lean_expr_eqv(v_x_1002_, v_key_1022_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
lean_del_object(v___x_1025_);
v___x_1028_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1022_, v_val_1023_, v_x_1002_, v_x_1003_);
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
lean_ctor_set(v___x_1025_, 1, v_x_1003_);
lean_ctor_set(v___x_1025_, 0, v_x_1002_);
v___x_1031_ = v___x_1025_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_x_1002_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v_x_1003_);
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
v___x_1039_ = lean_usize_shift_right(v_x_1000_, v___x_1038_);
v___x_1040_ = ((size_t)1ULL);
v___x_1041_ = lean_usize_add(v_x_1001_, v___x_1040_);
v___x_1042_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_node_1034_, v___x_1039_, v___x_1041_, v_x_1002_, v_x_1003_);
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
default: 
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1047_, 0, v_x_1002_);
lean_ctor_set(v___x_1047_, 1, v_x_1003_);
v___y_1017_ = v___x_1047_;
goto v___jp_1016_;
}
}
v___jp_1016_:
{
lean_object* v___x_1018_; lean_object* v___x_1020_; 
v___x_1018_ = lean_array_fset(v_xs_x27_1015_, v_j_1007_, v___y_1017_);
lean_dec(v_j_1007_);
if (v_isShared_1012_ == 0)
{
lean_ctor_set(v___x_1011_, 0, v___x_1018_);
v___x_1020_ = v___x_1011_;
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
v_ks_1050_ = lean_ctor_get(v_x_999_, 0);
v_vs_1051_ = lean_ctor_get(v_x_999_, 1);
v_isSharedCheck_1069_ = !lean_is_exclusive(v_x_999_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1053_ = v_x_999_;
v_isShared_1054_ = v_isSharedCheck_1069_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_vs_1051_);
lean_inc(v_ks_1050_);
lean_dec(v_x_999_);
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
v_newNode_1057_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(v___x_1056_, v_x_1002_, v_x_1003_);
v___x_1058_ = ((size_t)7ULL);
v___x_1059_ = lean_usize_dec_le(v___x_1058_, v_x_1001_);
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
v___x_1067_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_x_1001_, v_ks_1063_, v_vs_1064_, v___x_1065_, v___x_1066_);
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
size_t v_x_78376__boxed_1102_; size_t v_x_78377__boxed_1103_; lean_object* v_res_1104_; 
v_x_78376__boxed_1102_ = lean_unbox_usize(v_x_1098_);
lean_dec(v_x_1098_);
v_x_78377__boxed_1103_ = lean_unbox_usize(v_x_1099_);
lean_dec(v_x_1099_);
v_res_1104_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_1097_, v_x_78376__boxed_1102_, v_x_78377__boxed_1103_, v_x_1100_, v_x_1101_);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(lean_object* v_keys_1135_, lean_object* v_i_1136_, lean_object* v_k_1137_){
_start:
{
lean_object* v___x_1138_; uint8_t v___x_1139_; 
v___x_1138_ = lean_array_get_size(v_keys_1135_);
v___x_1139_ = lean_nat_dec_lt(v_i_1136_, v___x_1138_);
if (v___x_1139_ == 0)
{
lean_dec(v_i_1136_);
return v___x_1139_;
}
else
{
lean_object* v_k_x27_1140_; uint8_t v___x_1141_; 
v_k_x27_1140_ = lean_array_fget_borrowed(v_keys_1135_, v_i_1136_);
v___x_1141_ = lean_expr_eqv(v_k_1137_, v_k_x27_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = lean_unsigned_to_nat(1u);
v___x_1143_ = lean_nat_add(v_i_1136_, v___x_1142_);
lean_dec(v_i_1136_);
v_i_1136_ = v___x_1143_;
goto _start;
}
else
{
lean_dec(v_i_1136_);
return v___x_1139_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_keys_1145_, lean_object* v_i_1146_, lean_object* v_k_1147_){
_start:
{
uint8_t v_res_1148_; lean_object* v_r_1149_; 
v_res_1148_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_keys_1145_, v_i_1146_, v_k_1147_);
lean_dec_ref(v_k_1147_);
lean_dec_ref(v_keys_1145_);
v_r_1149_ = lean_box(v_res_1148_);
return v_r_1149_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(lean_object* v_x_1150_, size_t v_x_1151_, lean_object* v_x_1152_){
_start:
{
if (lean_obj_tag(v_x_1150_) == 0)
{
lean_object* v_es_1153_; lean_object* v___x_1154_; size_t v___x_1155_; size_t v___x_1156_; lean_object* v_j_1157_; lean_object* v___x_1158_; 
v_es_1153_ = lean_ctor_get(v_x_1150_, 0);
v___x_1154_ = lean_box(2);
v___x_1155_ = ((size_t)31ULL);
v___x_1156_ = lean_usize_land(v_x_1151_, v___x_1155_);
v_j_1157_ = lean_usize_to_nat(v___x_1156_);
v___x_1158_ = lean_array_get_borrowed(v___x_1154_, v_es_1153_, v_j_1157_);
lean_dec(v_j_1157_);
switch(lean_obj_tag(v___x_1158_))
{
case 0:
{
lean_object* v_key_1159_; uint8_t v___x_1160_; 
v_key_1159_ = lean_ctor_get(v___x_1158_, 0);
v___x_1160_ = lean_expr_eqv(v_x_1152_, v_key_1159_);
return v___x_1160_;
}
case 1:
{
lean_object* v_node_1161_; size_t v___x_1162_; size_t v___x_1163_; 
v_node_1161_ = lean_ctor_get(v___x_1158_, 0);
v___x_1162_ = ((size_t)5ULL);
v___x_1163_ = lean_usize_shift_right(v_x_1151_, v___x_1162_);
v_x_1150_ = v_node_1161_;
v_x_1151_ = v___x_1163_;
goto _start;
}
default: 
{
uint8_t v___x_1165_; 
v___x_1165_ = 0;
return v___x_1165_;
}
}
}
else
{
lean_object* v_ks_1166_; lean_object* v___x_1167_; uint8_t v___x_1168_; 
v_ks_1166_ = lean_ctor_get(v_x_1150_, 0);
v___x_1167_ = lean_unsigned_to_nat(0u);
v___x_1168_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_ks_1166_, v___x_1167_, v_x_1152_);
return v___x_1168_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg___boxed(lean_object* v_x_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_){
_start:
{
size_t v_x_78572__boxed_1172_; uint8_t v_res_1173_; lean_object* v_r_1174_; 
v_x_78572__boxed_1172_ = lean_unbox_usize(v_x_1170_);
lean_dec(v_x_1170_);
v_res_1173_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1169_, v_x_78572__boxed_1172_, v_x_1171_);
lean_dec_ref(v_x_1171_);
lean_dec_ref(v_x_1169_);
v_r_1174_ = lean_box(v_res_1173_);
return v_r_1174_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(lean_object* v_x_1175_, lean_object* v_x_1176_){
_start:
{
uint64_t v___x_1177_; size_t v___x_1178_; uint8_t v___x_1179_; 
v___x_1177_ = l_Lean_Expr_hash(v_x_1176_);
v___x_1178_ = lean_uint64_to_usize(v___x_1177_);
v___x_1179_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1175_, v___x_1178_, v_x_1176_);
return v___x_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg___boxed(lean_object* v_x_1180_, lean_object* v_x_1181_){
_start:
{
uint8_t v_res_1182_; lean_object* v_r_1183_; 
v_res_1182_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_x_1180_, v_x_1181_);
lean_dec_ref(v_x_1181_);
lean_dec_ref(v_x_1180_);
v_r_1183_ = lean_box(v_res_1182_);
return v_r_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(lean_object* v_type_1184_, lean_object* v_u_1185_, lean_object* v_instDeclName_1186_, lean_object* v_declName_1187_, lean_object* v_expectedInst_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1201_ = lean_box(0);
lean_inc_n(v_u_1185_, 2);
v___x_1202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1202_, 0, v_u_1185_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
v___x_1203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1203_, 0, v_u_1185_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
v___x_1204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1204_, 0, v_u_1185_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
lean_inc_ref(v___x_1204_);
v___x_1205_ = l_Lean_mkConst(v_instDeclName_1186_, v___x_1204_);
lean_inc_ref_n(v_type_1184_, 3);
v___x_1206_ = l_Lean_mkApp3(v___x_1205_, v_type_1184_, v_type_1184_, v_type_1184_);
v___x_1207_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3(v___x_1206_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
if (lean_obj_tag(v___x_1207_) == 0)
{
lean_object* v_a_1208_; lean_object* v___x_1209_; 
v_a_1208_ = lean_ctor_get(v___x_1207_, 0);
lean_inc_n(v_a_1208_, 2);
lean_dec_ref_known(v___x_1207_, 1);
lean_inc(v_declName_1187_);
v___x_1209_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_1187_, v_a_1208_, v_expectedInst_1188_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
if (lean_obj_tag(v___x_1209_) == 0)
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
lean_dec_ref_known(v___x_1209_, 1);
v___x_1210_ = l_Lean_mkConst(v_declName_1187_, v___x_1204_);
lean_inc_ref_n(v_type_1184_, 2);
v___x_1211_ = l_Lean_mkApp4(v___x_1210_, v_type_1184_, v_type_1184_, v_type_1184_, v_a_1208_);
v___x_1212_ = l_Lean_Meta_Sym_canon(v___x_1211_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
if (lean_obj_tag(v___x_1212_) == 0)
{
lean_object* v_a_1213_; lean_object* v___x_1214_; 
v_a_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_a_1213_);
lean_dec_ref_known(v___x_1212_, 1);
v___x_1214_ = l_Lean_Meta_Sym_shareCommon(v_a_1213_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
return v___x_1214_;
}
else
{
return v___x_1212_;
}
}
else
{
lean_object* v_a_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1222_; 
lean_dec(v_a_1208_);
lean_dec_ref_known(v___x_1204_, 2);
lean_dec(v_declName_1187_);
lean_dec_ref(v_type_1184_);
v_a_1215_ = lean_ctor_get(v___x_1209_, 0);
v_isSharedCheck_1222_ = !lean_is_exclusive(v___x_1209_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1217_ = v___x_1209_;
v_isShared_1218_ = v_isSharedCheck_1222_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_a_1215_);
lean_dec(v___x_1209_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1222_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1220_; 
if (v_isShared_1218_ == 0)
{
v___x_1220_ = v___x_1217_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v_a_1215_);
v___x_1220_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
return v___x_1220_;
}
}
}
}
else
{
lean_dec_ref_known(v___x_1204_, 2);
lean_dec_ref(v_expectedInst_1188_);
lean_dec(v_declName_1187_);
lean_dec_ref(v_type_1184_);
return v___x_1207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4___boxed(lean_object** _args){
lean_object* v_type_1223_ = _args[0];
lean_object* v_u_1224_ = _args[1];
lean_object* v_instDeclName_1225_ = _args[2];
lean_object* v_declName_1226_ = _args[3];
lean_object* v_expectedInst_1227_ = _args[4];
lean_object* v___y_1228_ = _args[5];
lean_object* v___y_1229_ = _args[6];
lean_object* v___y_1230_ = _args[7];
lean_object* v___y_1231_ = _args[8];
lean_object* v___y_1232_ = _args[9];
lean_object* v___y_1233_ = _args[10];
lean_object* v___y_1234_ = _args[11];
lean_object* v___y_1235_ = _args[12];
lean_object* v___y_1236_ = _args[13];
lean_object* v___y_1237_ = _args[14];
lean_object* v___y_1238_ = _args[15];
lean_object* v___y_1239_ = _args[16];
_start:
{
lean_object* v_res_1240_; 
v_res_1240_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(v_type_1223_, v_u_1224_, v_instDeclName_1225_, v_declName_1226_, v_expectedInst_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
return v_res_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0(lean_object* v_a_1241_, lean_object* v_s_1242_){
_start:
{
lean_object* v_toRing_1243_; lean_object* v_invFn_x3f_1244_; lean_object* v_divFn_x3f_1245_; lean_object* v_zpowFn_x3f_1246_; lean_object* v_semiringId_x3f_1247_; lean_object* v_commSemiringInst_1248_; lean_object* v_commRingInst_1249_; lean_object* v_noZeroDivInst_x3f_1250_; lean_object* v_fieldInst_x3f_1251_; lean_object* v_powIdentityInst_x3f_1252_; lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1284_; 
v_toRing_1243_ = lean_ctor_get(v_s_1242_, 0);
v_invFn_x3f_1244_ = lean_ctor_get(v_s_1242_, 1);
v_divFn_x3f_1245_ = lean_ctor_get(v_s_1242_, 2);
v_zpowFn_x3f_1246_ = lean_ctor_get(v_s_1242_, 3);
v_semiringId_x3f_1247_ = lean_ctor_get(v_s_1242_, 4);
v_commSemiringInst_1248_ = lean_ctor_get(v_s_1242_, 5);
v_commRingInst_1249_ = lean_ctor_get(v_s_1242_, 6);
v_noZeroDivInst_x3f_1250_ = lean_ctor_get(v_s_1242_, 7);
v_fieldInst_x3f_1251_ = lean_ctor_get(v_s_1242_, 8);
v_powIdentityInst_x3f_1252_ = lean_ctor_get(v_s_1242_, 9);
v_isSharedCheck_1284_ = !lean_is_exclusive(v_s_1242_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1254_ = v_s_1242_;
v_isShared_1255_ = v_isSharedCheck_1284_;
goto v_resetjp_1253_;
}
else
{
lean_inc(v_powIdentityInst_x3f_1252_);
lean_inc(v_fieldInst_x3f_1251_);
lean_inc(v_noZeroDivInst_x3f_1250_);
lean_inc(v_commRingInst_1249_);
lean_inc(v_commSemiringInst_1248_);
lean_inc(v_semiringId_x3f_1247_);
lean_inc(v_zpowFn_x3f_1246_);
lean_inc(v_divFn_x3f_1245_);
lean_inc(v_invFn_x3f_1244_);
lean_inc(v_toRing_1243_);
lean_dec(v_s_1242_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1284_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
lean_object* v_id_1256_; lean_object* v_type_1257_; lean_object* v_u_1258_; lean_object* v_ringInst_1259_; lean_object* v_semiringInst_1260_; lean_object* v_charInst_x3f_1261_; uint8_t v_symbolicChar_1262_; lean_object* v_addFn_x3f_1263_; lean_object* v_subFn_x3f_1264_; lean_object* v_negFn_x3f_1265_; lean_object* v_powFn_x3f_1266_; lean_object* v_intCastFn_x3f_1267_; lean_object* v_natCastFn_x3f_1268_; lean_object* v_natSMulFn_x3f_1269_; lean_object* v_intSMulFn_x3f_1270_; lean_object* v_one_x3f_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1282_; 
v_id_1256_ = lean_ctor_get(v_toRing_1243_, 0);
v_type_1257_ = lean_ctor_get(v_toRing_1243_, 1);
v_u_1258_ = lean_ctor_get(v_toRing_1243_, 2);
v_ringInst_1259_ = lean_ctor_get(v_toRing_1243_, 3);
v_semiringInst_1260_ = lean_ctor_get(v_toRing_1243_, 4);
v_charInst_x3f_1261_ = lean_ctor_get(v_toRing_1243_, 5);
v_symbolicChar_1262_ = lean_ctor_get_uint8(v_toRing_1243_, sizeof(void*)*16);
v_addFn_x3f_1263_ = lean_ctor_get(v_toRing_1243_, 6);
v_subFn_x3f_1264_ = lean_ctor_get(v_toRing_1243_, 8);
v_negFn_x3f_1265_ = lean_ctor_get(v_toRing_1243_, 9);
v_powFn_x3f_1266_ = lean_ctor_get(v_toRing_1243_, 10);
v_intCastFn_x3f_1267_ = lean_ctor_get(v_toRing_1243_, 11);
v_natCastFn_x3f_1268_ = lean_ctor_get(v_toRing_1243_, 12);
v_natSMulFn_x3f_1269_ = lean_ctor_get(v_toRing_1243_, 13);
v_intSMulFn_x3f_1270_ = lean_ctor_get(v_toRing_1243_, 14);
v_one_x3f_1271_ = lean_ctor_get(v_toRing_1243_, 15);
v_isSharedCheck_1282_ = !lean_is_exclusive(v_toRing_1243_);
if (v_isSharedCheck_1282_ == 0)
{
lean_object* v_unused_1283_; 
v_unused_1283_ = lean_ctor_get(v_toRing_1243_, 7);
lean_dec(v_unused_1283_);
v___x_1273_ = v_toRing_1243_;
v_isShared_1274_ = v_isSharedCheck_1282_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_one_x3f_1271_);
lean_inc(v_intSMulFn_x3f_1270_);
lean_inc(v_natSMulFn_x3f_1269_);
lean_inc(v_natCastFn_x3f_1268_);
lean_inc(v_intCastFn_x3f_1267_);
lean_inc(v_powFn_x3f_1266_);
lean_inc(v_negFn_x3f_1265_);
lean_inc(v_subFn_x3f_1264_);
lean_inc(v_addFn_x3f_1263_);
lean_inc(v_charInst_x3f_1261_);
lean_inc(v_semiringInst_1260_);
lean_inc(v_ringInst_1259_);
lean_inc(v_u_1258_);
lean_inc(v_type_1257_);
lean_inc(v_id_1256_);
lean_dec(v_toRing_1243_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1282_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1275_; lean_object* v___x_1277_; 
v___x_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1275_, 0, v_a_1241_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 7, v___x_1275_);
v___x_1277_ = v___x_1273_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v_id_1256_);
lean_ctor_set(v_reuseFailAlloc_1281_, 1, v_type_1257_);
lean_ctor_set(v_reuseFailAlloc_1281_, 2, v_u_1258_);
lean_ctor_set(v_reuseFailAlloc_1281_, 3, v_ringInst_1259_);
lean_ctor_set(v_reuseFailAlloc_1281_, 4, v_semiringInst_1260_);
lean_ctor_set(v_reuseFailAlloc_1281_, 5, v_charInst_x3f_1261_);
lean_ctor_set(v_reuseFailAlloc_1281_, 6, v_addFn_x3f_1263_);
lean_ctor_set(v_reuseFailAlloc_1281_, 7, v___x_1275_);
lean_ctor_set(v_reuseFailAlloc_1281_, 8, v_subFn_x3f_1264_);
lean_ctor_set(v_reuseFailAlloc_1281_, 9, v_negFn_x3f_1265_);
lean_ctor_set(v_reuseFailAlloc_1281_, 10, v_powFn_x3f_1266_);
lean_ctor_set(v_reuseFailAlloc_1281_, 11, v_intCastFn_x3f_1267_);
lean_ctor_set(v_reuseFailAlloc_1281_, 12, v_natCastFn_x3f_1268_);
lean_ctor_set(v_reuseFailAlloc_1281_, 13, v_natSMulFn_x3f_1269_);
lean_ctor_set(v_reuseFailAlloc_1281_, 14, v_intSMulFn_x3f_1270_);
lean_ctor_set(v_reuseFailAlloc_1281_, 15, v_one_x3f_1271_);
lean_ctor_set_uint8(v_reuseFailAlloc_1281_, sizeof(void*)*16, v_symbolicChar_1262_);
v___x_1277_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
lean_object* v___x_1279_; 
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 0, v___x_1277_);
v___x_1279_ = v___x_1254_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v___x_1277_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_invFn_x3f_1244_);
lean_ctor_set(v_reuseFailAlloc_1280_, 2, v_divFn_x3f_1245_);
lean_ctor_set(v_reuseFailAlloc_1280_, 3, v_zpowFn_x3f_1246_);
lean_ctor_set(v_reuseFailAlloc_1280_, 4, v_semiringId_x3f_1247_);
lean_ctor_set(v_reuseFailAlloc_1280_, 5, v_commSemiringInst_1248_);
lean_ctor_set(v_reuseFailAlloc_1280_, 6, v_commRingInst_1249_);
lean_ctor_set(v_reuseFailAlloc_1280_, 7, v_noZeroDivInst_x3f_1250_);
lean_ctor_set(v_reuseFailAlloc_1280_, 8, v_fieldInst_x3f_1251_);
lean_ctor_set(v_reuseFailAlloc_1280_, 9, v_powIdentityInst_x3f_1252_);
v___x_1279_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
return v___x_1279_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v___x_1309_; 
v___x_1309_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
if (lean_obj_tag(v___x_1309_) == 0)
{
lean_object* v_a_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1353_; 
v_a_1310_ = lean_ctor_get(v___x_1309_, 0);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1309_);
if (v_isSharedCheck_1353_ == 0)
{
v___x_1312_ = v___x_1309_;
v_isShared_1313_ = v_isSharedCheck_1353_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_a_1310_);
lean_dec(v___x_1309_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1353_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v_toRing_1314_; lean_object* v_mulFn_x3f_1315_; 
v_toRing_1314_ = lean_ctor_get(v_a_1310_, 0);
lean_inc_ref(v_toRing_1314_);
lean_dec(v_a_1310_);
v_mulFn_x3f_1315_ = lean_ctor_get(v_toRing_1314_, 7);
if (lean_obj_tag(v_mulFn_x3f_1315_) == 1)
{
lean_object* v_val_1316_; lean_object* v___x_1318_; 
lean_inc_ref(v_mulFn_x3f_1315_);
lean_dec_ref(v_toRing_1314_);
v_val_1316_ = lean_ctor_get(v_mulFn_x3f_1315_, 0);
lean_inc(v_val_1316_);
lean_dec_ref_known(v_mulFn_x3f_1315_, 1);
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 0, v_val_1316_);
v___x_1318_ = v___x_1312_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v_val_1316_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
else
{
lean_object* v_type_1320_; lean_object* v_u_1321_; lean_object* v_semiringInst_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v_expectedInst_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_del_object(v___x_1312_);
v_type_1320_ = lean_ctor_get(v_toRing_1314_, 1);
lean_inc_ref_n(v_type_1320_, 3);
v_u_1321_ = lean_ctor_get(v_toRing_1314_, 2);
lean_inc_n(v_u_1321_, 2);
v_semiringInst_1322_ = lean_ctor_get(v_toRing_1314_, 4);
lean_inc_ref(v_semiringInst_1322_);
lean_dec_ref(v_toRing_1314_);
v___x_1323_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__1));
v___x_1324_ = lean_box(0);
v___x_1325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1325_, 0, v_u_1321_);
lean_ctor_set(v___x_1325_, 1, v___x_1324_);
lean_inc_ref(v___x_1325_);
v___x_1326_ = l_Lean_mkConst(v___x_1323_, v___x_1325_);
v___x_1327_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__4));
v___x_1328_ = l_Lean_mkConst(v___x_1327_, v___x_1325_);
v___x_1329_ = l_Lean_mkAppB(v___x_1328_, v_type_1320_, v_semiringInst_1322_);
v_expectedInst_1330_ = l_Lean_mkAppB(v___x_1326_, v_type_1320_, v___x_1329_);
v___x_1331_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___closed__5));
v___x_1332_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__20));
v___x_1333_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2_spec__4(v_type_1320_, v_u_1321_, v___x_1331_, v___x_1332_, v_expectedInst_1330_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
if (lean_obj_tag(v___x_1333_) == 0)
{
lean_object* v_a_1334_; lean_object* v___f_1335_; lean_object* v___x_1336_; 
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
lean_inc_n(v_a_1334_, 2);
lean_dec_ref_known(v___x_1333_, 1);
v___f_1335_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___lam__0), 2, 1);
lean_closure_set(v___f_1335_, 0, v_a_1334_);
v___x_1336_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_1335_, v___y_1297_, v___y_1303_);
if (lean_obj_tag(v___x_1336_) == 0)
{
lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1343_; 
v_isSharedCheck_1343_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; 
v_unused_1344_ = lean_ctor_get(v___x_1336_, 0);
lean_dec(v_unused_1344_);
v___x_1338_ = v___x_1336_;
v_isShared_1339_ = v_isSharedCheck_1343_;
goto v_resetjp_1337_;
}
else
{
lean_dec(v___x_1336_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1343_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v___x_1341_; 
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 0, v_a_1334_);
v___x_1341_ = v___x_1338_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_a_1334_);
v___x_1341_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
return v___x_1341_;
}
}
}
else
{
lean_object* v_a_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1352_; 
lean_dec(v_a_1334_);
v_a_1345_ = lean_ctor_get(v___x_1336_, 0);
v_isSharedCheck_1352_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1352_ == 0)
{
v___x_1347_ = v___x_1336_;
v_isShared_1348_ = v_isSharedCheck_1352_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_a_1345_);
lean_dec(v___x_1336_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1352_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v___x_1350_; 
if (v_isShared_1348_ == 0)
{
v___x_1350_ = v___x_1347_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v_a_1345_);
v___x_1350_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
return v___x_1350_;
}
}
}
}
else
{
return v___x_1333_;
}
}
}
}
else
{
lean_object* v_a_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1361_; 
v_a_1354_ = lean_ctor_get(v___x_1309_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___x_1309_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1356_ = v___x_1309_;
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_a_1354_);
lean_dec(v___x_1309_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v___x_1359_; 
if (v_isShared_1357_ == 0)
{
v___x_1359_ = v___x_1356_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_a_1354_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
return v___x_1359_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2___boxed(lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
v_res_1374_ = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1367_);
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
return v_res_1374_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = lean_unsigned_to_nat(0u);
v___x_1378_ = lean_nat_to_int(v___x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(lean_object* v_k_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v___x_1397_; 
v___x_1397_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
if (lean_obj_tag(v___x_1397_) == 0)
{
lean_object* v_a_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1458_; 
v_a_1398_ = lean_ctor_get(v___x_1397_, 0);
v_isSharedCheck_1458_ = !lean_is_exclusive(v___x_1397_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1400_ = v___x_1397_;
v_isShared_1401_ = v_isSharedCheck_1458_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_a_1398_);
lean_dec(v___x_1397_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1458_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v_toRing_1402_; lean_object* v_type_1403_; lean_object* v_u_1404_; lean_object* v_semiringInst_1405_; lean_object* v___x_1406_; lean_object* v_n_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v_ofNatInst_1412_; lean_object* v___y_1413_; lean_object* v___y_1414_; lean_object* v___y_1415_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v_toRing_1402_ = lean_ctor_get(v_a_1398_, 0);
lean_inc_ref(v_toRing_1402_);
lean_dec(v_a_1398_);
v_type_1403_ = lean_ctor_get(v_toRing_1402_, 1);
lean_inc_ref_n(v_type_1403_, 2);
v_u_1404_ = lean_ctor_get(v_toRing_1402_, 2);
lean_inc(v_u_1404_);
v_semiringInst_1405_ = lean_ctor_get(v_toRing_1402_, 4);
lean_inc_ref(v_semiringInst_1405_);
lean_dec_ref(v_toRing_1402_);
v___x_1406_ = lean_nat_abs(v_k_1384_);
v_n_1407_ = l_Lean_mkRawNatLit(v___x_1406_);
v___x_1408_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__0));
v___x_1409_ = lean_box(0);
v___x_1410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1410_, 0, v_u_1404_);
lean_ctor_set(v___x_1410_, 1, v___x_1409_);
lean_inc_ref(v___x_1410_);
v___x_1442_ = l_Lean_mkConst(v___x_1408_, v___x_1410_);
lean_inc_ref(v_n_1407_);
v___x_1443_ = l_Lean_mkAppB(v___x_1442_, v_type_1403_, v_n_1407_);
v___x_1444_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1443_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
if (lean_obj_tag(v___x_1444_) == 0)
{
lean_object* v_a_1445_; 
v_a_1445_ = lean_ctor_get(v___x_1444_, 0);
lean_inc(v_a_1445_);
lean_dec_ref_known(v___x_1444_, 1);
if (lean_obj_tag(v_a_1445_) == 1)
{
lean_object* v_val_1446_; 
lean_dec_ref(v_semiringInst_1405_);
v_val_1446_ = lean_ctor_get(v_a_1445_, 0);
lean_inc(v_val_1446_);
lean_dec_ref_known(v_a_1445_, 1);
v_ofNatInst_1412_ = v_val_1446_;
v___y_1413_ = v___y_1385_;
v___y_1414_ = v___y_1386_;
v___y_1415_ = v___y_1387_;
v___y_1416_ = v___y_1388_;
v___y_1417_ = v___y_1389_;
v___y_1418_ = v___y_1390_;
v___y_1419_ = v___y_1391_;
v___y_1420_ = v___y_1392_;
v___y_1421_ = v___y_1393_;
v___y_1422_ = v___y_1394_;
v___y_1423_ = v___y_1395_;
goto v___jp_1411_;
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
lean_dec(v_a_1445_);
v___x_1447_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__2));
lean_inc_ref(v___x_1410_);
v___x_1448_ = l_Lean_mkConst(v___x_1447_, v___x_1410_);
lean_inc_ref(v_n_1407_);
lean_inc_ref(v_type_1403_);
v___x_1449_ = l_Lean_mkApp3(v___x_1448_, v_type_1403_, v_semiringInst_1405_, v_n_1407_);
v_ofNatInst_1412_ = v___x_1449_;
v___y_1413_ = v___y_1385_;
v___y_1414_ = v___y_1386_;
v___y_1415_ = v___y_1387_;
v___y_1416_ = v___y_1388_;
v___y_1417_ = v___y_1389_;
v___y_1418_ = v___y_1390_;
v___y_1419_ = v___y_1391_;
v___y_1420_ = v___y_1392_;
v___y_1421_ = v___y_1393_;
v___y_1422_ = v___y_1394_;
v___y_1423_ = v___y_1395_;
goto v___jp_1411_;
}
}
else
{
lean_object* v_a_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1457_; 
lean_dec_ref_known(v___x_1410_, 2);
lean_dec_ref(v_n_1407_);
lean_dec_ref(v_semiringInst_1405_);
lean_dec_ref(v_type_1403_);
lean_del_object(v___x_1400_);
v_a_1450_ = lean_ctor_get(v___x_1444_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1452_ = v___x_1444_;
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_a_1450_);
lean_dec(v___x_1444_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1457_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v___x_1455_; 
if (v_isShared_1453_ == 0)
{
v___x_1455_ = v___x_1452_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_a_1450_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
v___jp_1411_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v_e_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1424_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__8));
v___x_1425_ = l_Lean_mkConst(v___x_1424_, v___x_1410_);
v_e_1426_ = l_Lean_mkApp3(v___x_1425_, v_type_1403_, v_n_1407_, v_ofNatInst_1412_);
v___x_1427_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1);
v___x_1428_ = lean_int_dec_lt(v_k_1384_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1430_; 
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 0, v_e_1426_);
v___x_1430_ = v___x_1400_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_e_1426_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
else
{
lean_object* v___x_1432_; 
lean_del_object(v___x_1400_);
v___x_1432_ = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0(v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
if (lean_obj_tag(v___x_1432_) == 0)
{
lean_object* v_a_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1441_; 
v_a_1433_ = lean_ctor_get(v___x_1432_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v___x_1432_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1435_ = v___x_1432_;
v_isShared_1436_ = v_isSharedCheck_1441_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_a_1433_);
lean_dec(v___x_1432_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1441_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1437_; lean_object* v___x_1439_; 
v___x_1437_ = l_Lean_Expr_app___override(v_a_1433_, v_e_1426_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 0, v___x_1437_);
v___x_1439_ = v___x_1435_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1437_);
v___x_1439_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
return v___x_1439_;
}
}
}
else
{
lean_dec_ref(v_e_1426_);
return v___x_1432_;
}
}
}
}
}
else
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1466_; 
v_a_1459_ = lean_ctor_get(v___x_1397_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1397_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1461_ = v___x_1397_;
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1397_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1464_; 
if (v_isShared_1462_ == 0)
{
v___x_1464_ = v___x_1461_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v_a_1459_);
v___x_1464_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return v___x_1464_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___boxed(lean_object* v_k_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
lean_object* v_res_1480_; 
v_res_1480_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v_k_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v_k_1467_);
return v_res_1480_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3(void){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = lean_unsigned_to_nat(1u);
v___x_1489_ = lean_nat_to_int(v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(lean_object* v_e_1514_, lean_object* v_inst_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_){
_start:
{
lean_object* v___f_1532_; lean_object* v___x_1533_; 
lean_inc_ref(v_a_1516_);
v___f_1532_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___lam__0), 2, 1);
lean_closure_set(v___f_1532_, 0, v_a_1516_);
v___x_1533_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst(v_inst_1515_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1533_) == 0)
{
lean_object* v_a_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1789_; 
v_a_1534_ = lean_ctor_get(v___x_1533_, 0);
v_isSharedCheck_1789_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1536_ = v___x_1533_;
v_isShared_1537_ = v_isSharedCheck_1789_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_a_1534_);
lean_dec(v___x_1533_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1789_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
uint8_t v___x_1538_; 
v___x_1538_ = lean_unbox(v_a_1534_);
lean_dec(v_a_1534_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1541_; 
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v___x_1539_ = lean_box(0);
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 0, v___x_1539_);
v___x_1541_ = v___x_1536_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v___x_1539_);
v___x_1541_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
return v___x_1541_;
}
}
else
{
lean_object* v___x_1543_; 
lean_del_object(v___x_1536_);
v___x_1543_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1780_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1546_ = v___x_1543_;
v_isShared_1547_ = v_isSharedCheck_1780_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1780_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v_fieldInst_x3f_1548_; 
v_fieldInst_x3f_1548_ = lean_ctor_get(v_a_1544_, 8);
lean_inc(v_fieldInst_x3f_1548_);
if (lean_obj_tag(v_fieldInst_x3f_1548_) == 1)
{
lean_object* v_toRing_1549_; lean_object* v_val_1550_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___x_1571_; 
lean_del_object(v___x_1546_);
v_toRing_1549_ = lean_ctor_get(v_a_1544_, 0);
lean_inc_ref(v_toRing_1549_);
lean_dec(v_a_1544_);
v_val_1550_ = lean_ctor_get(v_fieldInst_x3f_1548_, 0);
lean_inc(v_val_1550_);
lean_dec_ref_known(v_fieldInst_x3f_1548_, 1);
v___x_1571_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_1517_, v_a_1518_, v_a_1526_);
if (lean_obj_tag(v___x_1571_) == 0)
{
lean_object* v_a_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1767_; 
v_a_1572_ = lean_ctor_get(v___x_1571_, 0);
v_isSharedCheck_1767_ = !lean_is_exclusive(v___x_1571_);
if (v_isSharedCheck_1767_ == 0)
{
v___x_1574_ = v___x_1571_;
v_isShared_1575_ = v_isSharedCheck_1767_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_a_1572_);
lean_dec(v___x_1571_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1767_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v_invSet_1576_; uint8_t v___x_1577_; 
v_invSet_1576_ = lean_ctor_get(v_a_1572_, 7);
lean_inc_ref(v_invSet_1576_);
lean_dec(v_a_1572_);
v___x_1577_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_invSet_1576_, v_a_1516_);
lean_dec_ref(v_invSet_1576_);
if (v___x_1577_ == 0)
{
lean_object* v___x_1578_; 
lean_del_object(v___x_1574_);
v___x_1578_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_1532_, v_a_1517_, v_a_1518_);
if (lean_obj_tag(v___x_1578_) == 0)
{
lean_object* v___x_1579_; 
lean_dec_ref_known(v___x_1578_, 1);
lean_inc_ref(v_a_1516_);
v___x_1579_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f(v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1579_) == 0)
{
lean_object* v_a_1580_; 
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
lean_inc(v_a_1580_);
lean_dec_ref_known(v___x_1579_, 1);
if (lean_obj_tag(v_a_1580_) == 1)
{
lean_object* v_val_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; uint8_t v___x_1584_; 
v_val_1581_ = lean_ctor_get(v_a_1580_, 0);
lean_inc(v_val_1581_);
lean_dec_ref_known(v_a_1580_, 1);
v___x_1582_ = lean_unsigned_to_nat(0u);
v___x_1583_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1, &l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3___closed__1);
v___x_1584_ = lean_int_dec_eq(v_val_1581_, v___x_1583_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; 
v___x_1585_ = l_Lean_Meta_Grind_Arith_CommRing_hasChar(v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1585_) == 0)
{
lean_object* v_a_1586_; uint8_t v___x_1587_; 
v_a_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_a_1586_);
lean_dec_ref_known(v___x_1585_, 1);
v___x_1587_ = lean_unbox(v_a_1586_);
lean_dec(v_a_1586_);
if (v___x_1587_ == 0)
{
lean_dec(v_val_1581_);
lean_dec_ref(v_e_1514_);
v___y_1552_ = v_a_1518_;
v___y_1553_ = v_a_1519_;
v___y_1554_ = v_a_1520_;
v___y_1555_ = v_a_1521_;
v___y_1556_ = v_a_1522_;
v___y_1557_ = v_a_1523_;
v___y_1558_ = v_a_1524_;
v___y_1559_ = v_a_1525_;
v___y_1560_ = v_a_1526_;
v___y_1561_ = v_a_1527_;
goto v___jp_1551_;
}
else
{
lean_object* v___x_1588_; 
v___x_1588_ = l_Lean_Meta_Grind_Arith_CommRing_getCharInst(v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1588_) == 0)
{
lean_object* v_a_1589_; lean_object* v_fst_1590_; lean_object* v_snd_1591_; lean_object* v___x_1593_; uint8_t v_isShared_1594_; uint8_t v_isSharedCheck_1721_; 
v_a_1589_ = lean_ctor_get(v___x_1588_, 0);
lean_inc(v_a_1589_);
lean_dec_ref_known(v___x_1588_, 1);
v_fst_1590_ = lean_ctor_get(v_a_1589_, 0);
v_snd_1591_ = lean_ctor_get(v_a_1589_, 1);
v_isSharedCheck_1721_ = !lean_is_exclusive(v_a_1589_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1593_ = v_a_1589_;
v_isShared_1594_ = v_isSharedCheck_1721_;
goto v_resetjp_1592_;
}
else
{
lean_inc(v_snd_1591_);
lean_inc(v_fst_1590_);
lean_dec(v_a_1589_);
v___x_1593_ = lean_box(0);
v_isShared_1594_ = v_isSharedCheck_1721_;
goto v_resetjp_1592_;
}
v_resetjp_1592_:
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_nat_dec_eq(v_snd_1591_, v___x_1582_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; uint8_t v___x_1598_; 
lean_inc(v_snd_1591_);
v___x_1596_ = lean_nat_to_int(v_snd_1591_);
v___x_1597_ = lean_int_emod(v_val_1581_, v___x_1596_);
lean_dec(v___x_1596_);
v___x_1598_ = lean_int_dec_eq(v___x_1597_, v___x_1583_);
lean_dec(v___x_1597_);
if (v___x_1598_ == 0)
{
lean_object* v___x_1599_; 
v___x_1599_ = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1599_) == 0)
{
lean_object* v_a_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
v_a_1600_ = lean_ctor_get(v___x_1599_, 0);
lean_inc(v_a_1600_);
lean_dec_ref_known(v___x_1599_, 1);
v___x_1601_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3);
v___x_1602_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1601_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1602_) == 0)
{
lean_object* v_a_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v_a_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v___x_1604_ = l_Lean_mkAppB(v_a_1600_, v_a_1516_, v_e_1514_);
v___x_1605_ = l_Lean_Meta_mkEq(v___x_1604_, v_a_1603_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1605_) == 0)
{
lean_object* v_a_1606_; lean_object* v_type_1607_; lean_object* v_u_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1612_; 
v_a_1606_ = lean_ctor_get(v___x_1605_, 0);
lean_inc(v_a_1606_);
lean_dec_ref_known(v___x_1605_, 1);
v_type_1607_ = lean_ctor_get(v_toRing_1549_, 1);
lean_inc_ref(v_type_1607_);
v_u_1608_ = lean_ctor_get(v_toRing_1549_, 2);
lean_inc(v_u_1608_);
lean_dec_ref(v_toRing_1549_);
v___x_1609_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__5));
v___x_1610_ = lean_box(0);
if (v_isShared_1594_ == 0)
{
lean_ctor_set_tag(v___x_1593_, 1);
lean_ctor_set(v___x_1593_, 1, v___x_1610_);
lean_ctor_set(v___x_1593_, 0, v_u_1608_);
v___x_1612_ = v___x_1593_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v_u_1608_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v___x_1610_);
v___x_1612_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1613_ = l_Lean_mkConst(v___x_1609_, v___x_1612_);
v___x_1614_ = l_Lean_mkNatLit(v_snd_1591_);
v___x_1615_ = l_Lean_mkIntLit(v_val_1581_);
lean_dec(v_val_1581_);
v___x_1616_ = l_Lean_eagerReflBoolTrue;
v___x_1617_ = l_Lean_mkApp6(v___x_1613_, v_type_1607_, v___x_1614_, v_val_1550_, v_fst_1590_, v___x_1615_, v___x_1616_);
v___x_1618_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_a_1606_, v___x_1617_, v_a_1518_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1618_) == 0)
{
lean_dec_ref_known(v___x_1618_, 1);
goto v___jp_1529_;
}
else
{
return v___x_1618_;
}
}
}
else
{
lean_object* v_a_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1627_; 
lean_del_object(v___x_1593_);
lean_dec(v_snd_1591_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
v_a_1620_ = lean_ctor_get(v___x_1605_, 0);
v_isSharedCheck_1627_ = !lean_is_exclusive(v___x_1605_);
if (v_isSharedCheck_1627_ == 0)
{
v___x_1622_ = v___x_1605_;
v_isShared_1623_ = v_isSharedCheck_1627_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_a_1620_);
lean_dec(v___x_1605_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1627_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1625_; 
if (v_isShared_1623_ == 0)
{
v___x_1625_ = v___x_1622_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_a_1620_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
}
else
{
lean_object* v_a_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1635_; 
lean_dec(v_a_1600_);
lean_del_object(v___x_1593_);
lean_dec(v_snd_1591_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1628_ = lean_ctor_get(v___x_1602_, 0);
v_isSharedCheck_1635_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1630_ = v___x_1602_;
v_isShared_1631_ = v_isSharedCheck_1635_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_a_1628_);
lean_dec(v___x_1602_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1635_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___x_1633_; 
if (v_isShared_1631_ == 0)
{
v___x_1633_ = v___x_1630_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v_a_1628_);
v___x_1633_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
return v___x_1633_;
}
}
}
}
else
{
lean_object* v_a_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1643_; 
lean_del_object(v___x_1593_);
lean_dec(v_snd_1591_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1636_ = lean_ctor_get(v___x_1599_, 0);
v_isSharedCheck_1643_ = !lean_is_exclusive(v___x_1599_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1638_ = v___x_1599_;
v_isShared_1639_ = v_isSharedCheck_1643_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_a_1636_);
lean_dec(v___x_1599_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1643_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v___x_1641_; 
if (v_isShared_1639_ == 0)
{
v___x_1641_ = v___x_1638_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v_a_1636_);
v___x_1641_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
return v___x_1641_;
}
}
}
}
else
{
lean_object* v___x_1644_; 
lean_dec_ref(v_a_1516_);
v___x_1644_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1583_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1644_) == 0)
{
lean_object* v_a_1645_; lean_object* v___x_1646_; 
v_a_1645_ = lean_ctor_get(v___x_1644_, 0);
lean_inc(v_a_1645_);
lean_dec_ref_known(v___x_1644_, 1);
v___x_1646_ = l_Lean_Meta_mkEq(v_e_1514_, v_a_1645_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1646_) == 0)
{
lean_object* v_a_1647_; lean_object* v_type_1648_; lean_object* v_u_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1653_; 
v_a_1647_ = lean_ctor_get(v___x_1646_, 0);
lean_inc(v_a_1647_);
lean_dec_ref_known(v___x_1646_, 1);
v_type_1648_ = lean_ctor_get(v_toRing_1549_, 1);
lean_inc_ref(v_type_1648_);
v_u_1649_ = lean_ctor_get(v_toRing_1549_, 2);
lean_inc(v_u_1649_);
lean_dec_ref(v_toRing_1549_);
v___x_1650_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__7));
v___x_1651_ = lean_box(0);
if (v_isShared_1594_ == 0)
{
lean_ctor_set_tag(v___x_1593_, 1);
lean_ctor_set(v___x_1593_, 1, v___x_1651_);
lean_ctor_set(v___x_1593_, 0, v_u_1649_);
v___x_1653_ = v___x_1593_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_u_1649_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v___x_1651_);
v___x_1653_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1654_ = l_Lean_mkConst(v___x_1650_, v___x_1653_);
v___x_1655_ = l_Lean_mkNatLit(v_snd_1591_);
v___x_1656_ = l_Lean_mkIntLit(v_val_1581_);
lean_dec(v_val_1581_);
v___x_1657_ = l_Lean_eagerReflBoolTrue;
v___x_1658_ = l_Lean_mkApp6(v___x_1654_, v_type_1648_, v___x_1655_, v_val_1550_, v_fst_1590_, v___x_1656_, v___x_1657_);
v___x_1659_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_a_1647_, v___x_1658_, v_a_1518_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1659_) == 0)
{
lean_dec_ref_known(v___x_1659_, 1);
goto v___jp_1529_;
}
else
{
return v___x_1659_;
}
}
}
else
{
lean_object* v_a_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1668_; 
lean_del_object(v___x_1593_);
lean_dec(v_snd_1591_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
v_a_1661_ = lean_ctor_get(v___x_1646_, 0);
v_isSharedCheck_1668_ = !lean_is_exclusive(v___x_1646_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1663_ = v___x_1646_;
v_isShared_1664_ = v_isSharedCheck_1668_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_a_1661_);
lean_dec(v___x_1646_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1668_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1666_; 
if (v_isShared_1664_ == 0)
{
v___x_1666_ = v___x_1663_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_a_1661_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
return v___x_1666_;
}
}
}
}
else
{
lean_object* v_a_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1676_; 
lean_del_object(v___x_1593_);
lean_dec(v_snd_1591_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_e_1514_);
v_a_1669_ = lean_ctor_get(v___x_1644_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v___x_1644_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1671_ = v___x_1644_;
v_isShared_1672_ = v_isSharedCheck_1676_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_a_1669_);
lean_dec(v___x_1644_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1676_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
lean_object* v___x_1674_; 
if (v_isShared_1672_ == 0)
{
v___x_1674_ = v___x_1671_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v_a_1669_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
}
}
}
else
{
lean_object* v___x_1677_; 
lean_dec(v_snd_1591_);
v___x_1677_ = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__2(v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1677_) == 0)
{
lean_object* v_a_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v_a_1678_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_a_1678_);
lean_dec_ref_known(v___x_1677_, 1);
v___x_1679_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__3);
v___x_1680_ = l_Lean_Meta_Sym_Arith_denoteNum___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__3(v___x_1679_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1680_) == 0)
{
lean_object* v_a_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v_a_1681_ = lean_ctor_get(v___x_1680_, 0);
lean_inc(v_a_1681_);
lean_dec_ref_known(v___x_1680_, 1);
v___x_1682_ = l_Lean_mkAppB(v_a_1678_, v_a_1516_, v_e_1514_);
v___x_1683_ = l_Lean_Meta_mkEq(v___x_1682_, v_a_1681_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1683_) == 0)
{
lean_object* v_a_1684_; lean_object* v_type_1685_; lean_object* v_u_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1690_; 
v_a_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_a_1684_);
lean_dec_ref_known(v___x_1683_, 1);
v_type_1685_ = lean_ctor_get(v_toRing_1549_, 1);
lean_inc_ref(v_type_1685_);
v_u_1686_ = lean_ctor_get(v_toRing_1549_, 2);
lean_inc(v_u_1686_);
lean_dec_ref(v_toRing_1549_);
v___x_1687_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__9));
v___x_1688_ = lean_box(0);
if (v_isShared_1594_ == 0)
{
lean_ctor_set_tag(v___x_1593_, 1);
lean_ctor_set(v___x_1593_, 1, v___x_1688_);
lean_ctor_set(v___x_1593_, 0, v_u_1686_);
v___x_1690_ = v___x_1593_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_u_1686_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v___x_1688_);
v___x_1690_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1691_ = l_Lean_mkConst(v___x_1687_, v___x_1690_);
v___x_1692_ = l_Lean_mkIntLit(v_val_1581_);
lean_dec(v_val_1581_);
v___x_1693_ = l_Lean_eagerReflBoolTrue;
v___x_1694_ = l_Lean_mkApp5(v___x_1691_, v_type_1685_, v_val_1550_, v_fst_1590_, v___x_1692_, v___x_1693_);
v___x_1695_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushInvFact___redArg(v_a_1684_, v___x_1694_, v_a_1518_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1695_) == 0)
{
lean_dec_ref_known(v___x_1695_, 1);
goto v___jp_1529_;
}
else
{
return v___x_1695_;
}
}
}
else
{
lean_object* v_a_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1704_; 
lean_del_object(v___x_1593_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
v_a_1697_ = lean_ctor_get(v___x_1683_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___x_1683_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1699_ = v___x_1683_;
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_a_1697_);
lean_dec(v___x_1683_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1702_; 
if (v_isShared_1700_ == 0)
{
v___x_1702_ = v___x_1699_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_a_1697_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
else
{
lean_object* v_a_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1712_; 
lean_dec(v_a_1678_);
lean_del_object(v___x_1593_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1705_ = lean_ctor_get(v___x_1680_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1707_ = v___x_1680_;
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_a_1705_);
lean_dec(v___x_1680_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_a_1705_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
}
else
{
lean_object* v_a_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1720_; 
lean_del_object(v___x_1593_);
lean_dec(v_fst_1590_);
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1713_ = lean_ctor_get(v___x_1677_, 0);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___x_1677_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1715_ = v___x_1677_;
v_isShared_1716_ = v_isSharedCheck_1720_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_a_1713_);
lean_dec(v___x_1677_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1720_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v___x_1718_; 
if (v_isShared_1716_ == 0)
{
v___x_1718_ = v___x_1715_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_a_1713_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
return v___x_1718_;
}
}
}
}
}
}
else
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1729_; 
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1722_ = lean_ctor_get(v___x_1588_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1724_ = v___x_1588_;
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1588_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_a_1722_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
else
{
lean_object* v_a_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1737_; 
lean_dec(v_val_1581_);
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1730_ = lean_ctor_get(v___x_1585_, 0);
v_isSharedCheck_1737_ = !lean_is_exclusive(v___x_1585_);
if (v_isSharedCheck_1737_ == 0)
{
v___x_1732_ = v___x_1585_;
v_isShared_1733_ = v_isSharedCheck_1737_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_a_1730_);
lean_dec(v___x_1585_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1737_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1735_; 
if (v_isShared_1733_ == 0)
{
v___x_1735_ = v___x_1732_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1736_; 
v_reuseFailAlloc_1736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1736_, 0, v_a_1730_);
v___x_1735_ = v_reuseFailAlloc_1736_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
return v___x_1735_;
}
}
}
}
else
{
lean_object* v_type_1738_; lean_object* v_u_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec(v_val_1581_);
v_type_1738_ = lean_ctor_get(v_toRing_1549_, 1);
lean_inc_ref(v_type_1738_);
v_u_1739_ = lean_ctor_get(v_toRing_1549_, 2);
lean_inc(v_u_1739_);
lean_dec_ref(v_toRing_1549_);
v___x_1740_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__11));
v___x_1741_ = lean_box(0);
v___x_1742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1742_, 0, v_u_1739_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
v___x_1743_ = l_Lean_mkConst(v___x_1740_, v___x_1742_);
v___x_1744_ = l_Lean_mkAppB(v___x_1743_, v_type_1738_, v_val_1550_);
v___x_1745_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_1514_, v_a_1516_, v___x_1744_, v___x_1577_, v_a_1518_, v_a_1520_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_);
if (lean_obj_tag(v___x_1745_) == 0)
{
lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1753_; 
v_isSharedCheck_1753_ = !lean_is_exclusive(v___x_1745_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; 
v_unused_1754_ = lean_ctor_get(v___x_1745_, 0);
lean_dec(v_unused_1754_);
v___x_1747_ = v___x_1745_;
v_isShared_1748_ = v_isSharedCheck_1753_;
goto v_resetjp_1746_;
}
else
{
lean_dec(v___x_1745_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1753_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1751_; 
v___x_1749_ = lean_box(0);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1749_);
v___x_1751_ = v___x_1747_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v___x_1749_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
}
else
{
return v___x_1745_;
}
}
}
else
{
lean_dec(v_a_1580_);
lean_dec_ref(v_e_1514_);
v___y_1552_ = v_a_1518_;
v___y_1553_ = v_a_1519_;
v___y_1554_ = v_a_1520_;
v___y_1555_ = v_a_1521_;
v___y_1556_ = v_a_1522_;
v___y_1557_ = v_a_1523_;
v___y_1558_ = v_a_1524_;
v___y_1559_ = v_a_1525_;
v___y_1560_ = v_a_1526_;
v___y_1561_ = v_a_1527_;
goto v___jp_1551_;
}
}
else
{
lean_object* v_a_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1762_; 
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1755_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1762_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1757_ = v___x_1579_;
v_isShared_1758_ = v_isSharedCheck_1762_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_a_1755_);
lean_dec(v___x_1579_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1762_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v___x_1760_; 
if (v_isShared_1758_ == 0)
{
v___x_1760_ = v___x_1757_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v_a_1755_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
return v___x_1760_;
}
}
}
}
else
{
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
return v___x_1578_;
}
}
else
{
lean_object* v___x_1763_; lean_object* v___x_1765_; 
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v___x_1763_ = lean_box(0);
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 0, v___x_1763_);
v___x_1765_ = v___x_1574_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1763_);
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
lean_object* v_a_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1775_; 
lean_dec(v_val_1550_);
lean_dec_ref(v_toRing_1549_);
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1768_ = lean_ctor_get(v___x_1571_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1571_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1770_ = v___x_1571_;
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_a_1768_);
lean_dec(v___x_1571_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1773_; 
if (v_isShared_1771_ == 0)
{
v___x_1773_ = v___x_1770_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v_a_1768_);
v___x_1773_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
return v___x_1773_;
}
}
}
v___jp_1551_:
{
lean_object* v_type_1562_; lean_object* v_u_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; 
v_type_1562_ = lean_ctor_get(v_toRing_1549_, 1);
lean_inc_ref(v_type_1562_);
v_u_1563_ = lean_ctor_get(v_toRing_1549_, 2);
lean_inc(v_u_1563_);
lean_dec_ref(v_toRing_1549_);
v___x_1564_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___closed__2));
v___x_1565_ = lean_box(0);
v___x_1566_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1566_, 0, v_u_1563_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
v___x_1567_ = l_Lean_mkConst(v___x_1564_, v___x_1566_);
v___x_1568_ = l_Lean_mkApp3(v___x_1567_, v_type_1562_, v_val_1550_, v_a_1516_);
v___x_1569_ = lean_unsigned_to_nat(0u);
v___x_1570_ = l_Lean_Meta_Grind_pushNewFact(v___x_1568_, v___x_1569_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
return v___x_1570_;
}
}
else
{
lean_object* v___x_1776_; lean_object* v___x_1778_; 
lean_dec(v_fieldInst_x3f_1548_);
lean_dec(v_a_1544_);
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v___x_1776_ = lean_box(0);
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 0, v___x_1776_);
v___x_1778_ = v___x_1546_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v___x_1776_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
return v___x_1778_;
}
}
}
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1788_; 
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1781_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1783_ = v___x_1543_;
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1543_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1786_; 
if (v_isShared_1784_ == 0)
{
v___x_1786_ = v___x_1783_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_a_1781_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
}
}
else
{
lean_object* v_a_1790_; lean_object* v___x_1792_; uint8_t v_isShared_1793_; uint8_t v_isSharedCheck_1797_; 
lean_dec_ref(v___f_1532_);
lean_dec_ref(v_a_1516_);
lean_dec_ref(v_e_1514_);
v_a_1790_ = lean_ctor_get(v___x_1533_, 0);
v_isSharedCheck_1797_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1797_ == 0)
{
v___x_1792_ = v___x_1533_;
v_isShared_1793_ = v_isSharedCheck_1797_;
goto v_resetjp_1791_;
}
else
{
lean_inc(v_a_1790_);
lean_dec(v___x_1533_);
v___x_1792_ = lean_box(0);
v_isShared_1793_ = v_isSharedCheck_1797_;
goto v_resetjp_1791_;
}
v_resetjp_1791_:
{
lean_object* v___x_1795_; 
if (v_isShared_1793_ == 0)
{
v___x_1795_ = v___x_1792_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1796_; 
v_reuseFailAlloc_1796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1796_, 0, v_a_1790_);
v___x_1795_ = v_reuseFailAlloc_1796_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
return v___x_1795_;
}
}
}
v___jp_1529_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1530_ = lean_box(0);
v___x_1531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
return v___x_1531_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv___boxed(lean_object* v_e_1798_, lean_object* v_inst_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(v_e_1798_, v_inst_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
lean_dec(v_a_1811_);
lean_dec_ref(v_a_1810_);
lean_dec(v_a_1809_);
lean_dec_ref(v_a_1808_);
lean_dec(v_a_1807_);
lean_dec_ref(v_a_1806_);
lean_dec(v_a_1805_);
lean_dec_ref(v_a_1804_);
lean_dec(v_a_1803_);
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec_ref(v_inst_1799_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0(lean_object* v_00_u03b2_1814_, lean_object* v_x_1815_, lean_object* v_x_1816_, lean_object* v_x_1817_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0___redArg(v_x_1815_, v_x_1816_, v_x_1817_);
return v___x_1818_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(lean_object* v_00_u03b2_1819_, lean_object* v_x_1820_, lean_object* v_x_1821_){
_start:
{
uint8_t v___x_1822_; 
v___x_1822_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___redArg(v_x_1820_, v_x_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1___boxed(lean_object* v_00_u03b2_1823_, lean_object* v_x_1824_, lean_object* v_x_1825_){
_start:
{
uint8_t v_res_1826_; lean_object* v_r_1827_; 
v_res_1826_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1(v_00_u03b2_1823_, v_x_1824_, v_x_1825_);
lean_dec_ref(v_x_1825_);
lean_dec_ref(v_x_1824_);
v_r_1827_ = lean_box(v_res_1826_);
return v_r_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(lean_object* v_00_u03b2_1828_, lean_object* v_x_1829_, size_t v_x_1830_, size_t v_x_1831_, lean_object* v_x_1832_, lean_object* v_x_1833_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg(v_x_1829_, v_x_1830_, v_x_1831_, v_x_1832_, v_x_1833_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1835_, lean_object* v_x_1836_, lean_object* v_x_1837_, lean_object* v_x_1838_, lean_object* v_x_1839_, lean_object* v_x_1840_){
_start:
{
size_t v_x_79774__boxed_1841_; size_t v_x_79775__boxed_1842_; lean_object* v_res_1843_; 
v_x_79774__boxed_1841_ = lean_unbox_usize(v_x_1837_);
lean_dec(v_x_1837_);
v_x_79775__boxed_1842_ = lean_unbox_usize(v_x_1838_);
lean_dec(v_x_1838_);
v_res_1843_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0(v_00_u03b2_1835_, v_x_1836_, v_x_79774__boxed_1841_, v_x_79775__boxed_1842_, v_x_1839_, v_x_1840_);
return v_res_1843_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(lean_object* v_00_u03b2_1844_, lean_object* v_x_1845_, size_t v_x_1846_, lean_object* v_x_1847_){
_start:
{
uint8_t v___x_1848_; 
v___x_1848_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___redArg(v_x_1845_, v_x_1846_, v_x_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1849_, lean_object* v_x_1850_, lean_object* v_x_1851_, lean_object* v_x_1852_){
_start:
{
size_t v_x_79791__boxed_1853_; uint8_t v_res_1854_; lean_object* v_r_1855_; 
v_x_79791__boxed_1853_ = lean_unbox_usize(v_x_1851_);
lean_dec(v_x_1851_);
v_res_1854_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2(v_00_u03b2_1849_, v_x_1850_, v_x_79791__boxed_1853_, v_x_1852_);
lean_dec_ref(v_x_1852_);
lean_dec_ref(v_x_1850_);
v_r_1855_ = lean_box(v_res_1854_);
return v_r_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1856_, lean_object* v_n_1857_, lean_object* v_k_1858_, lean_object* v_v_1859_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1___redArg(v_n_1857_, v_k_1858_, v_v_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1861_, size_t v_depth_1862_, lean_object* v_keys_1863_, lean_object* v_vals_1864_, lean_object* v_heq_1865_, lean_object* v_i_1866_, lean_object* v_entries_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___redArg(v_depth_1862_, v_keys_1863_, v_vals_1864_, v_i_1866_, v_entries_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1869_, lean_object* v_depth_1870_, lean_object* v_keys_1871_, lean_object* v_vals_1872_, lean_object* v_heq_1873_, lean_object* v_i_1874_, lean_object* v_entries_1875_){
_start:
{
size_t v_depth_boxed_1876_; lean_object* v_res_1877_; 
v_depth_boxed_1876_ = lean_unbox_usize(v_depth_1870_);
lean_dec(v_depth_1870_);
v_res_1877_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__2(v_00_u03b2_1869_, v_depth_boxed_1876_, v_keys_1871_, v_vals_1872_, v_heq_1873_, v_i_1874_, v_entries_1875_);
lean_dec_ref(v_vals_1872_);
lean_dec_ref(v_keys_1871_);
return v_res_1877_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1878_, lean_object* v_keys_1879_, lean_object* v_vals_1880_, lean_object* v_heq_1881_, lean_object* v_i_1882_, lean_object* v_k_1883_){
_start:
{
uint8_t v___x_1884_; 
v___x_1884_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___redArg(v_keys_1879_, v_i_1882_, v_k_1883_);
return v___x_1884_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1885_, lean_object* v_keys_1886_, lean_object* v_vals_1887_, lean_object* v_heq_1888_, lean_object* v_i_1889_, lean_object* v_k_1890_){
_start:
{
uint8_t v_res_1891_; lean_object* v_r_1892_; 
v_res_1891_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__1_spec__2_spec__5(v_00_u03b2_1885_, v_keys_1886_, v_vals_1887_, v_heq_1888_, v_i_1889_, v_k_1890_);
lean_dec_ref(v_k_1890_);
lean_dec_ref(v_vals_1887_);
lean_dec_ref(v_keys_1886_);
v_r_1892_ = lean_box(v_res_1891_);
return v_r_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_1893_, lean_object* v_x_1894_, lean_object* v_x_1895_, lean_object* v_x_1896_, lean_object* v_x_1897_){
_start:
{
lean_object* v___x_1898_; 
v___x_1898_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0_spec__1_spec__5___redArg(v_x_1894_, v_x_1895_, v_x_1896_, v_x_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0(lean_object* v_size_1899_, lean_object* v_s_1900_){
_start:
{
lean_object* v_toRingState_1901_; lean_object* v_denoteEntries_1902_; lean_object* v_nextId_1903_; lean_object* v_steps_1904_; lean_object* v_queue_1905_; lean_object* v_basis_1906_; lean_object* v_diseqs_1907_; uint8_t v_recheck_1908_; lean_object* v_invSet_1909_; lean_object* v_numEq0_x3f_1910_; uint8_t v_numEq0Updated_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1918_; 
v_toRingState_1901_ = lean_ctor_get(v_s_1900_, 0);
v_denoteEntries_1902_ = lean_ctor_get(v_s_1900_, 1);
v_nextId_1903_ = lean_ctor_get(v_s_1900_, 2);
v_steps_1904_ = lean_ctor_get(v_s_1900_, 3);
v_queue_1905_ = lean_ctor_get(v_s_1900_, 4);
v_basis_1906_ = lean_ctor_get(v_s_1900_, 5);
v_diseqs_1907_ = lean_ctor_get(v_s_1900_, 6);
v_recheck_1908_ = lean_ctor_get_uint8(v_s_1900_, sizeof(void*)*10);
v_invSet_1909_ = lean_ctor_get(v_s_1900_, 7);
v_numEq0_x3f_1910_ = lean_ctor_get(v_s_1900_, 9);
v_numEq0Updated_1911_ = lean_ctor_get_uint8(v_s_1900_, sizeof(void*)*10 + 1);
v_isSharedCheck_1918_ = !lean_is_exclusive(v_s_1900_);
if (v_isSharedCheck_1918_ == 0)
{
lean_object* v_unused_1919_; 
v_unused_1919_ = lean_ctor_get(v_s_1900_, 8);
lean_dec(v_unused_1919_);
v___x_1913_ = v_s_1900_;
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_numEq0_x3f_1910_);
lean_inc(v_invSet_1909_);
lean_inc(v_diseqs_1907_);
lean_inc(v_basis_1906_);
lean_inc(v_queue_1905_);
lean_inc(v_steps_1904_);
lean_inc(v_nextId_1903_);
lean_inc(v_denoteEntries_1902_);
lean_inc(v_toRingState_1901_);
lean_dec(v_s_1900_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1916_; 
if (v_isShared_1914_ == 0)
{
lean_ctor_set(v___x_1913_, 8, v_size_1899_);
v___x_1916_ = v___x_1913_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_toRingState_1901_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_denoteEntries_1902_);
lean_ctor_set(v_reuseFailAlloc_1917_, 2, v_nextId_1903_);
lean_ctor_set(v_reuseFailAlloc_1917_, 3, v_steps_1904_);
lean_ctor_set(v_reuseFailAlloc_1917_, 4, v_queue_1905_);
lean_ctor_set(v_reuseFailAlloc_1917_, 5, v_basis_1906_);
lean_ctor_set(v_reuseFailAlloc_1917_, 6, v_diseqs_1907_);
lean_ctor_set(v_reuseFailAlloc_1917_, 7, v_invSet_1909_);
lean_ctor_set(v_reuseFailAlloc_1917_, 8, v_size_1899_);
lean_ctor_set(v_reuseFailAlloc_1917_, 9, v_numEq0_x3f_1910_);
lean_ctor_set_uint8(v_reuseFailAlloc_1917_, sizeof(void*)*10, v_recheck_1908_);
lean_ctor_set_uint8(v_reuseFailAlloc_1917_, sizeof(void*)*10 + 1, v_numEq0Updated_1911_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
return v___x_1916_;
}
}
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1920_; double v___x_1921_; 
v___x_1920_ = lean_unsigned_to_nat(0u);
v___x_1921_ = lean_float_of_nat(v___x_1920_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(lean_object* v_cls_1925_, lean_object* v_msg_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_){
_start:
{
lean_object* v_ref_1932_; lean_object* v___x_1933_; lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1979_; 
v_ref_1932_ = lean_ctor_get(v___y_1929_, 2);
v___x_1933_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1936_ = v___x_1933_;
v_isShared_1937_ = v_isSharedCheck_1979_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v___x_1933_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1979_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1938_; lean_object* v_traceState_1939_; lean_object* v_env_1940_; lean_object* v_nextMacroScope_1941_; lean_object* v_ngen_1942_; lean_object* v_auxDeclNGen_1943_; lean_object* v_cache_1944_; lean_object* v_recordedDeps_1945_; lean_object* v_messages_1946_; lean_object* v_infoState_1947_; lean_object* v_snapshotTasks_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1978_; 
v___x_1938_ = lean_st_ref_take(v___y_1930_);
v_traceState_1939_ = lean_ctor_get(v___x_1938_, 4);
v_env_1940_ = lean_ctor_get(v___x_1938_, 0);
v_nextMacroScope_1941_ = lean_ctor_get(v___x_1938_, 1);
v_ngen_1942_ = lean_ctor_get(v___x_1938_, 2);
v_auxDeclNGen_1943_ = lean_ctor_get(v___x_1938_, 3);
v_cache_1944_ = lean_ctor_get(v___x_1938_, 5);
v_recordedDeps_1945_ = lean_ctor_get(v___x_1938_, 6);
v_messages_1946_ = lean_ctor_get(v___x_1938_, 7);
v_infoState_1947_ = lean_ctor_get(v___x_1938_, 8);
v_snapshotTasks_1948_ = lean_ctor_get(v___x_1938_, 9);
v_isSharedCheck_1978_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1978_ == 0)
{
v___x_1950_ = v___x_1938_;
v_isShared_1951_ = v_isSharedCheck_1978_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_snapshotTasks_1948_);
lean_inc(v_infoState_1947_);
lean_inc(v_messages_1946_);
lean_inc(v_recordedDeps_1945_);
lean_inc(v_cache_1944_);
lean_inc(v_traceState_1939_);
lean_inc(v_auxDeclNGen_1943_);
lean_inc(v_ngen_1942_);
lean_inc(v_nextMacroScope_1941_);
lean_inc(v_env_1940_);
lean_dec(v___x_1938_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1978_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
uint64_t v_tid_1952_; lean_object* v_traces_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1977_; 
v_tid_1952_ = lean_ctor_get_uint64(v_traceState_1939_, sizeof(void*)*1);
v_traces_1953_ = lean_ctor_get(v_traceState_1939_, 0);
v_isSharedCheck_1977_ = !lean_is_exclusive(v_traceState_1939_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1955_ = v_traceState_1939_;
v_isShared_1956_ = v_isSharedCheck_1977_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_traces_1953_);
lean_dec(v_traceState_1939_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1977_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; double v___x_1959_; uint8_t v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1968_; 
v___x_1957_ = lean_box(0);
v___x_1958_ = lean_box(0);
v___x_1959_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0);
v___x_1960_ = 0;
v___x_1961_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_1962_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1962_, 0, v_cls_1925_);
lean_ctor_set(v___x_1962_, 1, v___x_1958_);
lean_ctor_set(v___x_1962_, 2, v___x_1961_);
lean_ctor_set_float(v___x_1962_, sizeof(void*)*3, v___x_1959_);
lean_ctor_set_float(v___x_1962_, sizeof(void*)*3 + 8, v___x_1959_);
lean_ctor_set_uint8(v___x_1962_, sizeof(void*)*3 + 16, v___x_1960_);
v___x_1963_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2));
v___x_1964_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1962_);
lean_ctor_set(v___x_1964_, 1, v_a_1934_);
lean_ctor_set(v___x_1964_, 2, v___x_1963_);
lean_inc(v_ref_1932_);
v___x_1965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1965_, 0, v_ref_1932_);
lean_ctor_set(v___x_1965_, 1, v___x_1964_);
v___x_1966_ = l_Lean_PersistentArray_push___redArg(v_traces_1953_, v___x_1965_);
if (v_isShared_1956_ == 0)
{
lean_ctor_set(v___x_1955_, 0, v___x_1966_);
v___x_1968_ = v___x_1955_;
goto v_reusejp_1967_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v___x_1966_);
lean_ctor_set_uint64(v_reuseFailAlloc_1976_, sizeof(void*)*1, v_tid_1952_);
v___x_1968_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1967_;
}
v_reusejp_1967_:
{
lean_object* v___x_1970_; 
if (v_isShared_1951_ == 0)
{
lean_ctor_set(v___x_1950_, 4, v___x_1968_);
v___x_1970_ = v___x_1950_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v_env_1940_);
lean_ctor_set(v_reuseFailAlloc_1975_, 1, v_nextMacroScope_1941_);
lean_ctor_set(v_reuseFailAlloc_1975_, 2, v_ngen_1942_);
lean_ctor_set(v_reuseFailAlloc_1975_, 3, v_auxDeclNGen_1943_);
lean_ctor_set(v_reuseFailAlloc_1975_, 4, v___x_1968_);
lean_ctor_set(v_reuseFailAlloc_1975_, 5, v_cache_1944_);
lean_ctor_set(v_reuseFailAlloc_1975_, 6, v_recordedDeps_1945_);
lean_ctor_set(v_reuseFailAlloc_1975_, 7, v_messages_1946_);
lean_ctor_set(v_reuseFailAlloc_1975_, 8, v_infoState_1947_);
lean_ctor_set(v_reuseFailAlloc_1975_, 9, v_snapshotTasks_1948_);
v___x_1970_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
lean_object* v___x_1971_; lean_object* v___x_1973_; 
v___x_1971_ = lean_st_ref_put(v___y_1930_, v___x_1970_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 0, v___x_1957_);
v___x_1973_ = v___x_1936_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1957_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___boxed(lean_object* v_cls_1980_, lean_object* v_msg_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v_cls_1980_, v_msg_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
return v_res_1987_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8(void){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2003_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5));
v___x_2004_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7));
v___x_2005_ = l_Lean_Name_append(v___x_2004_, v___x_2003_);
return v___x_2005_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10(void){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__9));
v___x_2008_ = l_Lean_stringToMessageData(v___x_2007_);
return v___x_2008_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2010_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__11));
v___x_2011_ = l_Lean_stringToMessageData(v___x_2010_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(lean_object* v_a_2012_, lean_object* v_snd_2013_, lean_object* v_fst_2014_, lean_object* v_fst_2015_, lean_object* v___x_2016_, lean_object* v_range_2017_, lean_object* v_b_2018_, lean_object* v_i_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v_stop_2032_; lean_object* v_step_2033_; uint8_t v___x_2034_; 
v_stop_2032_ = lean_ctor_get(v_range_2017_, 1);
v_step_2033_ = lean_ctor_get(v_range_2017_, 2);
v___x_2034_ = lean_nat_dec_lt(v_i_2019_, v_stop_2032_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2035_; 
lean_dec(v_i_2019_);
lean_dec_ref(v_fst_2015_);
lean_dec_ref(v_fst_2014_);
lean_dec(v_snd_2013_);
lean_dec_ref(v_a_2012_);
v___x_2035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2035_, 0, v_b_2018_);
return v___x_2035_;
}
else
{
lean_object* v_size_2036_; lean_object* v___x_2037_; lean_object* v___y_2039_; lean_object* v___y_2040_; lean_object* v___y_2041_; lean_object* v___y_2042_; lean_object* v___y_2043_; lean_object* v___y_2044_; lean_object* v___y_2045_; lean_object* v___y_2046_; lean_object* v___y_2047_; lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v___y_2064_; lean_object* v___x_2090_; uint8_t v___x_2091_; 
v_size_2036_ = lean_ctor_get(v___x_2016_, 2);
v___x_2037_ = lean_box(0);
v___x_2090_ = l_Lean_instInhabitedExpr;
v___x_2091_ = lean_nat_dec_lt(v_i_2019_, v_size_2036_);
if (v___x_2091_ == 0)
{
lean_object* v___x_2092_; 
v___x_2092_ = l_outOfBounds___redArg(v___x_2090_);
v___y_2064_ = v___x_2092_;
goto v___jp_2063_;
}
else
{
lean_object* v___x_2093_; 
v___x_2093_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2090_, v___x_2016_, v_i_2019_);
v___y_2064_ = v___x_2093_;
goto v___jp_2063_;
}
v___jp_2038_:
{
lean_object* v_toRing_2050_; lean_object* v_type_2051_; lean_object* v_u_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
v_toRing_2050_ = lean_ctor_get(v_a_2012_, 0);
v_type_2051_ = lean_ctor_get(v_toRing_2050_, 1);
v_u_2052_ = lean_ctor_get(v_toRing_2050_, 2);
v___x_2053_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__2));
v___x_2054_ = lean_box(0);
lean_inc(v_u_2052_);
v___x_2055_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2055_, 0, v_u_2052_);
lean_ctor_set(v___x_2055_, 1, v___x_2054_);
v___x_2056_ = l_Lean_mkConst(v___x_2053_, v___x_2055_);
lean_inc(v_snd_2013_);
v___x_2057_ = l_Lean_mkNatLit(v_snd_2013_);
lean_inc_ref(v_fst_2015_);
lean_inc_ref(v_fst_2014_);
lean_inc_ref(v_type_2051_);
v___x_2058_ = l_Lean_mkApp5(v___x_2056_, v_type_2051_, v_fst_2014_, v___x_2057_, v_fst_2015_, v___y_2039_);
v___x_2059_ = lean_unsigned_to_nat(0u);
v___x_2060_ = l_Lean_Meta_Grind_pushNewFact(v___x_2058_, v___x_2059_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
if (lean_obj_tag(v___x_2060_) == 0)
{
lean_object* v___x_2061_; 
lean_dec_ref_known(v___x_2060_, 1);
v___x_2061_ = lean_nat_add(v_i_2019_, v_step_2033_);
lean_dec(v_i_2019_);
v_b_2018_ = v___x_2037_;
v_i_2019_ = v___x_2061_;
goto _start;
}
else
{
lean_dec(v_i_2019_);
lean_dec_ref(v_fst_2015_);
lean_dec_ref(v_fst_2014_);
lean_dec(v_snd_2013_);
lean_dec_ref(v_a_2012_);
return v___x_2060_;
}
}
v___jp_2063_:
{
lean_object* v_toCold_2065_; lean_object* v_options_2066_; uint8_t v_hasTrace_2067_; 
v_toCold_2065_ = lean_ctor_get(v___y_2029_, 0);
v_options_2066_ = lean_ctor_get(v_toCold_2065_, 2);
v_hasTrace_2067_ = lean_ctor_get_uint8(v_options_2066_, sizeof(void*)*1);
if (v_hasTrace_2067_ == 0)
{
v___y_2039_ = v___y_2064_;
v___y_2040_ = v___y_2021_;
v___y_2041_ = v___y_2022_;
v___y_2042_ = v___y_2023_;
v___y_2043_ = v___y_2024_;
v___y_2044_ = v___y_2025_;
v___y_2045_ = v___y_2026_;
v___y_2046_ = v___y_2027_;
v___y_2047_ = v___y_2028_;
v___y_2048_ = v___y_2029_;
v___y_2049_ = v___y_2030_;
goto v___jp_2038_;
}
else
{
lean_object* v_inheritedTraceOptions_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; uint8_t v___x_2071_; 
v_inheritedTraceOptions_2068_ = lean_ctor_get(v_toCold_2065_, 11);
v___x_2069_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__5));
v___x_2070_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__8);
v___x_2071_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2068_, v_options_2066_, v___x_2070_);
if (v___x_2071_ == 0)
{
v___y_2039_ = v___y_2064_;
v___y_2040_ = v___y_2021_;
v___y_2041_ = v___y_2022_;
v___y_2042_ = v___y_2023_;
v___y_2043_ = v___y_2024_;
v___y_2044_ = v___y_2025_;
v___y_2045_ = v___y_2026_;
v___y_2046_ = v___y_2027_;
v___y_2047_ = v___y_2028_;
v___y_2048_ = v___y_2029_;
v___y_2049_ = v___y_2030_;
goto v___jp_2038_;
}
else
{
lean_object* v___x_2072_; 
v___x_2072_ = l_Lean_Meta_Grind_updateLastTag(v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
if (lean_obj_tag(v___x_2072_) == 0)
{
lean_object* v___x_2074_; uint8_t v_isShared_2075_; uint8_t v_isSharedCheck_2088_; 
v_isSharedCheck_2088_ = !lean_is_exclusive(v___x_2072_);
if (v_isSharedCheck_2088_ == 0)
{
lean_object* v_unused_2089_; 
v_unused_2089_ = lean_ctor_get(v___x_2072_, 0);
lean_dec(v_unused_2089_);
v___x_2074_ = v___x_2072_;
v_isShared_2075_ = v_isSharedCheck_2088_;
goto v_resetjp_2073_;
}
else
{
lean_dec(v___x_2072_);
v___x_2074_ = lean_box(0);
v_isShared_2075_ = v_isSharedCheck_2088_;
goto v_resetjp_2073_;
}
v_resetjp_2073_:
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2076_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__10);
v___x_2077_ = l_Nat_reprFast(v_snd_2013_);
if (v_isShared_2075_ == 0)
{
lean_ctor_set_tag(v___x_2074_, 3);
lean_ctor_set(v___x_2074_, 0, v___x_2077_);
v___x_2079_ = v___x_2074_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2080_ = l_Lean_MessageData_ofFormat(v___x_2079_);
v___x_2081_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2076_);
lean_ctor_set(v___x_2081_, 1, v___x_2080_);
v___x_2082_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__12);
v___x_2083_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2081_);
lean_ctor_set(v___x_2083_, 1, v___x_2082_);
lean_inc_ref(v___y_2064_);
v___x_2084_ = l_Lean_MessageData_ofExpr(v___y_2064_);
v___x_2085_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2083_);
lean_ctor_set(v___x_2085_, 1, v___x_2084_);
v___x_2086_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v___x_2069_, v___x_2085_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
if (lean_obj_tag(v___x_2086_) == 0)
{
lean_dec_ref_known(v___x_2086_, 1);
v___y_2039_ = v___y_2064_;
v___y_2040_ = v___y_2021_;
v___y_2041_ = v___y_2022_;
v___y_2042_ = v___y_2023_;
v___y_2043_ = v___y_2024_;
v___y_2044_ = v___y_2025_;
v___y_2045_ = v___y_2026_;
v___y_2046_ = v___y_2027_;
v___y_2047_ = v___y_2028_;
v___y_2048_ = v___y_2029_;
v___y_2049_ = v___y_2030_;
goto v___jp_2038_;
}
else
{
lean_dec_ref(v___y_2064_);
lean_dec(v_i_2019_);
lean_dec_ref(v_fst_2015_);
lean_dec_ref(v_fst_2014_);
lean_dec(v_snd_2013_);
lean_dec_ref(v_a_2012_);
return v___x_2086_;
}
}
}
}
else
{
lean_dec_ref(v___y_2064_);
lean_dec(v_i_2019_);
lean_dec_ref(v_fst_2015_);
lean_dec_ref(v_fst_2014_);
lean_dec(v_snd_2013_);
lean_dec_ref(v_a_2012_);
return v___x_2072_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_a_2094_ = _args[0];
lean_object* v_snd_2095_ = _args[1];
lean_object* v_fst_2096_ = _args[2];
lean_object* v_fst_2097_ = _args[3];
lean_object* v___x_2098_ = _args[4];
lean_object* v_range_2099_ = _args[5];
lean_object* v_b_2100_ = _args[6];
lean_object* v_i_2101_ = _args[7];
lean_object* v___y_2102_ = _args[8];
lean_object* v___y_2103_ = _args[9];
lean_object* v___y_2104_ = _args[10];
lean_object* v___y_2105_ = _args[11];
lean_object* v___y_2106_ = _args[12];
lean_object* v___y_2107_ = _args[13];
lean_object* v___y_2108_ = _args[14];
lean_object* v___y_2109_ = _args[15];
lean_object* v___y_2110_ = _args[16];
lean_object* v___y_2111_ = _args[17];
lean_object* v___y_2112_ = _args[18];
lean_object* v___y_2113_ = _args[19];
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_2094_, v_snd_2095_, v_fst_2096_, v_fst_2097_, v___x_2098_, v_range_2099_, v_b_2100_, v_i_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
lean_dec(v___y_2106_);
lean_dec_ref(v___y_2105_);
lean_dec(v___y_2104_);
lean_dec(v___y_2103_);
lean_dec_ref(v___y_2102_);
lean_dec_ref(v_range_2099_);
lean_dec_ref(v___x_2098_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_){
_start:
{
lean_object* v___x_2127_; 
v___x_2127_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_);
if (lean_obj_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2181_; 
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2130_ = v___x_2127_;
v_isShared_2131_ = v_isSharedCheck_2181_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2181_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v_powIdentityInst_x3f_2132_; 
v_powIdentityInst_x3f_2132_ = lean_ctor_get(v_a_2128_, 9);
if (lean_obj_tag(v_powIdentityInst_x3f_2132_) == 1)
{
lean_object* v_val_2133_; lean_object* v_snd_2134_; lean_object* v_fst_2135_; lean_object* v_fst_2136_; lean_object* v_snd_2137_; lean_object* v___x_2138_; 
lean_del_object(v___x_2130_);
v_val_2133_ = lean_ctor_get(v_powIdentityInst_x3f_2132_, 0);
v_snd_2134_ = lean_ctor_get(v_val_2133_, 1);
v_fst_2135_ = lean_ctor_get(v_val_2133_, 0);
lean_inc(v_fst_2135_);
v_fst_2136_ = lean_ctor_get(v_snd_2134_, 0);
lean_inc(v_fst_2136_);
v_snd_2137_ = lean_ctor_get(v_snd_2134_, 1);
lean_inc(v_snd_2137_);
v___x_2138_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2115_, v_a_2116_, v_a_2124_);
if (lean_obj_tag(v___x_2138_) == 0)
{
lean_object* v_a_2139_; lean_object* v_powIdentityVarCount_2140_; lean_object* v___x_2141_; 
v_a_2139_ = lean_ctor_get(v___x_2138_, 0);
lean_inc(v_a_2139_);
lean_dec_ref_known(v___x_2138_, 1);
v_powIdentityVarCount_2140_ = lean_ctor_get(v_a_2139_, 8);
lean_inc(v_powIdentityVarCount_2140_);
lean_dec(v_a_2139_);
v___x_2141_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v_a_2115_, v_a_2116_, v_a_2124_);
if (lean_obj_tag(v___x_2141_) == 0)
{
lean_object* v_a_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2160_; 
v_a_2142_ = lean_ctor_get(v___x_2141_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v___x_2141_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2144_ = v___x_2141_;
v_isShared_2145_ = v_isSharedCheck_2160_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_a_2142_);
lean_dec(v___x_2141_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2160_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v_toRingState_2146_; lean_object* v_vars_2147_; lean_object* v_size_2148_; uint8_t v___x_2149_; 
v_toRingState_2146_ = lean_ctor_get(v_a_2142_, 0);
lean_inc_ref(v_toRingState_2146_);
lean_dec(v_a_2142_);
v_vars_2147_ = lean_ctor_get(v_toRingState_2146_, 0);
lean_inc_ref(v_vars_2147_);
lean_dec_ref(v_toRingState_2146_);
v_size_2148_ = lean_ctor_get(v_vars_2147_, 2);
v___x_2149_ = lean_nat_dec_le(v_size_2148_, v_powIdentityVarCount_2140_);
if (v___x_2149_ == 0)
{
lean_object* v___f_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
lean_del_object(v___x_2144_);
lean_inc_n(v_size_2148_, 2);
v___f_2150_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___lam__0), 2, 1);
lean_closure_set(v___f_2150_, 0, v_size_2148_);
v___x_2151_ = lean_unsigned_to_nat(1u);
lean_inc(v_powIdentityVarCount_2140_);
v___x_2152_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2152_, 0, v_powIdentityVarCount_2140_);
lean_ctor_set(v___x_2152_, 1, v_size_2148_);
lean_ctor_set(v___x_2152_, 2, v___x_2151_);
v___x_2153_ = lean_box(0);
v___x_2154_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_2128_, v_snd_2137_, v_fst_2136_, v_fst_2135_, v_vars_2147_, v___x_2152_, v___x_2153_, v_powIdentityVarCount_2140_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_);
lean_dec_ref_known(v___x_2152_, 3);
lean_dec_ref(v_vars_2147_);
if (lean_obj_tag(v___x_2154_) == 0)
{
lean_object* v___x_2155_; 
lean_dec_ref_known(v___x_2154_, 1);
v___x_2155_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_2150_, v_a_2115_, v_a_2116_);
return v___x_2155_;
}
else
{
lean_dec_ref(v___f_2150_);
return v___x_2154_;
}
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2158_; 
lean_dec_ref(v_vars_2147_);
lean_dec(v_powIdentityVarCount_2140_);
lean_dec(v_snd_2137_);
lean_dec(v_fst_2136_);
lean_dec(v_fst_2135_);
lean_dec(v_a_2128_);
v___x_2156_ = lean_box(0);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 0, v___x_2156_);
v___x_2158_ = v___x_2144_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
lean_dec(v_powIdentityVarCount_2140_);
lean_dec(v_snd_2137_);
lean_dec(v_fst_2136_);
lean_dec(v_fst_2135_);
lean_dec(v_a_2128_);
v_a_2161_ = lean_ctor_get(v___x_2141_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2141_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2141_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_a_2161_);
lean_dec(v___x_2141_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2166_; 
if (v_isShared_2164_ == 0)
{
v___x_2166_ = v___x_2163_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_a_2161_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
else
{
lean_object* v_a_2169_; lean_object* v___x_2171_; uint8_t v_isShared_2172_; uint8_t v_isSharedCheck_2176_; 
lean_dec(v_snd_2137_);
lean_dec(v_fst_2136_);
lean_dec(v_fst_2135_);
lean_dec(v_a_2128_);
v_a_2169_ = lean_ctor_get(v___x_2138_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___x_2138_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2171_ = v___x_2138_;
v_isShared_2172_ = v_isSharedCheck_2176_;
goto v_resetjp_2170_;
}
else
{
lean_inc(v_a_2169_);
lean_dec(v___x_2138_);
v___x_2171_ = lean_box(0);
v_isShared_2172_ = v_isSharedCheck_2176_;
goto v_resetjp_2170_;
}
v_resetjp_2170_:
{
lean_object* v___x_2174_; 
if (v_isShared_2172_ == 0)
{
v___x_2174_ = v___x_2171_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_a_2169_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
}
else
{
lean_object* v___x_2177_; lean_object* v___x_2179_; 
lean_dec(v_a_2128_);
v___x_2177_ = lean_box(0);
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 0, v___x_2177_);
v___x_2179_ = v___x_2130_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___x_2177_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
return v___x_2179_;
}
}
}
}
else
{
lean_object* v_a_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2189_; 
v_a_2182_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2184_ = v___x_2127_;
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_a_2182_);
lean_dec(v___x_2127_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_a_2182_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars___boxed(lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_){
_start:
{
lean_object* v_res_2202_; 
v_res_2202_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_);
lean_dec(v_a_2200_);
lean_dec_ref(v_a_2199_);
lean_dec(v_a_2198_);
lean_dec_ref(v_a_2197_);
lean_dec(v_a_2196_);
lean_dec_ref(v_a_2195_);
lean_dec(v_a_2194_);
lean_dec_ref(v_a_2193_);
lean_dec(v_a_2192_);
lean_dec(v_a_2191_);
lean_dec_ref(v_a_2190_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(lean_object* v_cls_2203_, lean_object* v_msg_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_){
_start:
{
lean_object* v___x_2217_; 
v___x_2217_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v_cls_2203_, v_msg_2204_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___boxed(lean_object* v_cls_2218_, lean_object* v_msg_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0(v_cls_2218_, v_msg_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_);
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec_ref(v___y_2227_);
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(lean_object* v_a_2233_, lean_object* v_snd_2234_, lean_object* v_fst_2235_, lean_object* v_fst_2236_, lean_object* v___x_2237_, lean_object* v_range_2238_, lean_object* v_b_2239_, lean_object* v_i_2240_, lean_object* v_hs_2241_, lean_object* v_hl_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
lean_object* v___x_2255_; 
v___x_2255_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg(v_a_2233_, v_snd_2234_, v_fst_2235_, v_fst_2236_, v___x_2237_, v_range_2238_, v_b_2239_, v_i_2240_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___boxed(lean_object** _args){
lean_object* v_a_2256_ = _args[0];
lean_object* v_snd_2257_ = _args[1];
lean_object* v_fst_2258_ = _args[2];
lean_object* v_fst_2259_ = _args[3];
lean_object* v___x_2260_ = _args[4];
lean_object* v_range_2261_ = _args[5];
lean_object* v_b_2262_ = _args[6];
lean_object* v_i_2263_ = _args[7];
lean_object* v_hs_2264_ = _args[8];
lean_object* v_hl_2265_ = _args[9];
lean_object* v___y_2266_ = _args[10];
lean_object* v___y_2267_ = _args[11];
lean_object* v___y_2268_ = _args[12];
lean_object* v___y_2269_ = _args[13];
lean_object* v___y_2270_ = _args[14];
lean_object* v___y_2271_ = _args[15];
lean_object* v___y_2272_ = _args[16];
lean_object* v___y_2273_ = _args[17];
lean_object* v___y_2274_ = _args[18];
lean_object* v___y_2275_ = _args[19];
lean_object* v___y_2276_ = _args[20];
lean_object* v___y_2277_ = _args[21];
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1(v_a_2256_, v_snd_2257_, v_fst_2258_, v_fst_2259_, v___x_2260_, v_range_2261_, v_b_2262_, v_i_2263_, v_hs_2264_, v_hl_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
lean_dec(v___y_2276_);
lean_dec_ref(v___y_2275_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
lean_dec(v___y_2272_);
lean_dec_ref(v___y_2271_);
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
lean_dec(v___y_2268_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
lean_dec_ref(v_range_2261_);
lean_dec_ref(v___x_2260_);
return v_res_2278_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0(void){
_start:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; 
v___x_2279_ = lean_unsigned_to_nat(0u);
v___x_2280_ = l_Lean_Level_ofNat(v___x_2279_);
return v___x_2280_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1(void){
_start:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
v___x_2281_ = lean_box(0);
v___x_2282_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__0);
v___x_2283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2283_, 0, v___x_2282_);
lean_ctor_set(v___x_2283_, 1, v___x_2281_);
return v___x_2283_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2(void){
_start:
{
lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
v___x_2284_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__1);
v___x_2285_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2286_ = l_Lean_mkConst(v___x_2285_, v___x_2284_);
return v___x_2286_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5(void){
_start:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2290_ = lean_box(0);
v___x_2291_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__4));
v___x_2292_ = l_Lean_mkConst(v___x_2291_, v___x_2290_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(lean_object* v_ring_2299_, lean_object* v_intCastFn_2300_, lean_object* v_e_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_){
_start:
{
lean_object* v___x_2313_; uint8_t v___x_2314_; 
v___x_2313_ = l_Lean_Expr_cleanupAnnotations(v_e_2301_);
v___x_2314_ = l_Lean_Expr_isApp(v___x_2313_);
if (v___x_2314_ == 0)
{
lean_dec_ref(v___x_2313_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_intCastFn_2300_);
lean_dec_ref(v_ring_2299_);
goto v___jp_2310_;
}
else
{
lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___x_2315_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2313_);
v___x_2316_ = l_Lean_Expr_isApp(v___x_2315_);
if (v___x_2316_ == 0)
{
lean_dec_ref(v___x_2315_);
lean_dec_ref(v___x_2313_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_intCastFn_2300_);
lean_dec_ref(v_ring_2299_);
goto v___jp_2310_;
}
else
{
lean_object* v___x_2317_; uint8_t v___x_2318_; 
v___x_2317_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2315_);
lean_dec_ref(v___x_2315_);
v___x_2318_ = l_Lean_Expr_isApp(v___x_2317_);
if (v___x_2318_ == 0)
{
lean_dec_ref(v___x_2317_);
lean_dec_ref(v___x_2313_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_intCastFn_2300_);
lean_dec_ref(v_ring_2299_);
goto v___jp_2310_;
}
else
{
lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2319_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2317_);
lean_dec_ref(v___x_2317_);
v___x_2320_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2321_ = l_Lean_Expr_isConstOf(v___x_2319_, v___x_2320_);
lean_dec_ref(v___x_2319_);
if (v___x_2321_ == 0)
{
lean_dec_ref(v___x_2313_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_intCastFn_2300_);
lean_dec_ref(v_ring_2299_);
goto v___jp_2310_;
}
else
{
lean_object* v_arg_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v_natCastInt_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v_arg_2322_ = lean_ctor_get(v___x_2313_, 1);
lean_inc_ref_n(v_arg_2322_, 2);
lean_dec_ref(v___x_2313_);
v___x_2323_ = lean_box(0);
v___x_2324_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__2);
v___x_2325_ = l_Lean_Int_mkType;
v___x_2326_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__5);
v_natCastInt_2327_ = l_Lean_mkApp3(v___x_2324_, v___x_2325_, v___x_2326_, v_arg_2322_);
v___x_2328_ = l_Lean_Expr_app___override(v_intCastFn_2300_, v_natCastInt_2327_);
lean_inc_ref(v_e_2301_);
v___x_2329_ = l_Lean_Meta_mkEq(v___x_2328_, v_e_2301_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_);
if (lean_obj_tag(v___x_2329_) == 0)
{
lean_object* v_a_2330_; lean_object* v___x_2331_; 
v_a_2330_ = lean_ctor_get(v___x_2329_, 0);
lean_inc(v_a_2330_);
lean_dec_ref_known(v___x_2329_, 1);
v___x_2331_ = l_Lean_Meta_Sym_canon(v_a_2330_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_);
if (lean_obj_tag(v___x_2331_) == 0)
{
lean_object* v_a_2332_; lean_object* v___x_2333_; 
v_a_2332_ = lean_ctor_get(v___x_2331_, 0);
lean_inc(v_a_2332_);
lean_dec_ref_known(v___x_2331_, 1);
v___x_2333_ = l_Lean_Meta_Sym_shareCommon(v_a_2332_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_);
if (lean_obj_tag(v___x_2333_) == 0)
{
lean_object* v_a_2334_; lean_object* v_type_2335_; lean_object* v_u_2336_; lean_object* v_ringInst_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; 
v_a_2334_ = lean_ctor_get(v___x_2333_, 0);
lean_inc(v_a_2334_);
lean_dec_ref_known(v___x_2333_, 1);
v_type_2335_ = lean_ctor_get(v_ring_2299_, 1);
lean_inc_ref(v_type_2335_);
v_u_2336_ = lean_ctor_get(v_ring_2299_, 2);
lean_inc(v_u_2336_);
v_ringInst_2337_ = lean_ctor_get(v_ring_2299_, 3);
lean_inc_ref(v_ringInst_2337_);
lean_dec_ref(v_ring_2299_);
v___x_2338_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___closed__7));
v___x_2339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2339_, 0, v_u_2336_);
lean_ctor_set(v___x_2339_, 1, v___x_2323_);
v___x_2340_ = l_Lean_mkConst(v___x_2338_, v___x_2339_);
v___x_2341_ = l_Lean_mkApp3(v___x_2340_, v_type_2335_, v_ringInst_2337_, v_arg_2322_);
v___x_2342_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_2301_, v_a_2302_);
lean_dec_ref(v_e_2301_);
if (lean_obj_tag(v___x_2342_) == 0)
{
lean_object* v_a_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; 
v_a_2343_ = lean_ctor_get(v___x_2342_, 0);
lean_inc(v_a_2343_);
lean_dec_ref_known(v___x_2342_, 1);
lean_inc(v_a_2334_);
v___x_2344_ = l_Lean_Meta_mkExpectedPropHint(v___x_2341_, v_a_2334_);
v___x_2345_ = l_Lean_Meta_Grind_pushNewFactCore___redArg(v_a_2334_, v___x_2344_, v_a_2343_, v_a_2302_);
return v___x_2345_;
}
else
{
lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2353_; 
lean_dec_ref(v___x_2341_);
lean_dec(v_a_2334_);
v_a_2346_ = lean_ctor_get(v___x_2342_, 0);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2348_ = v___x_2342_;
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_dec(v___x_2342_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2351_; 
if (v_isShared_2349_ == 0)
{
v___x_2351_ = v___x_2348_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_a_2346_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
}
else
{
lean_object* v_a_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2361_; 
lean_dec_ref(v_arg_2322_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_ring_2299_);
v_a_2354_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2361_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2361_ == 0)
{
v___x_2356_ = v___x_2333_;
v_isShared_2357_ = v_isSharedCheck_2361_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_a_2354_);
lean_dec(v___x_2333_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2361_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2359_; 
if (v_isShared_2357_ == 0)
{
v___x_2359_ = v___x_2356_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v_a_2354_);
v___x_2359_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
return v___x_2359_;
}
}
}
}
else
{
lean_object* v_a_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2369_; 
lean_dec_ref(v_arg_2322_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_ring_2299_);
v_a_2362_ = lean_ctor_get(v___x_2331_, 0);
v_isSharedCheck_2369_ = !lean_is_exclusive(v___x_2331_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2364_ = v___x_2331_;
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_a_2362_);
lean_dec(v___x_2331_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2367_; 
if (v_isShared_2365_ == 0)
{
v___x_2367_ = v___x_2364_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_a_2362_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
return v___x_2367_;
}
}
}
}
else
{
lean_object* v_a_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2377_; 
lean_dec_ref(v_arg_2322_);
lean_dec_ref(v_e_2301_);
lean_dec_ref(v_ring_2299_);
v_a_2370_ = lean_ctor_get(v___x_2329_, 0);
v_isSharedCheck_2377_ = !lean_is_exclusive(v___x_2329_);
if (v_isSharedCheck_2377_ == 0)
{
v___x_2372_ = v___x_2329_;
v_isShared_2373_ = v_isSharedCheck_2377_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_a_2370_);
lean_dec(v___x_2329_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2377_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v___x_2375_; 
if (v_isShared_2373_ == 0)
{
v___x_2375_ = v___x_2372_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2376_; 
v_reuseFailAlloc_2376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2376_, 0, v_a_2370_);
v___x_2375_ = v_reuseFailAlloc_2376_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
return v___x_2375_;
}
}
}
}
}
}
}
v___jp_2310_:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = lean_box(0);
v___x_2312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2311_);
return v___x_2312_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg___boxed(lean_object* v_ring_2378_, lean_object* v_intCastFn_2379_, lean_object* v_e_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_){
_start:
{
lean_object* v_res_2389_; 
v_res_2389_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_ring_2378_, v_intCastFn_2379_, v_e_2380_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_);
lean_dec(v_a_2387_);
lean_dec_ref(v_a_2386_);
lean_dec(v_a_2385_);
lean_dec_ref(v_a_2384_);
lean_dec(v_a_2383_);
lean_dec_ref(v_a_2382_);
lean_dec(v_a_2381_);
return v_res_2389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(lean_object* v_ring_2390_, lean_object* v_intCastFn_2391_, lean_object* v_e_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
lean_object* v___x_2404_; 
v___x_2404_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_ring_2390_, v_intCastFn_2391_, v_e_2392_, v_a_2393_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed(lean_object* v_ring_2405_, lean_object* v_intCastFn_2406_, lean_object* v_e_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact(v_ring_2405_, v_intCastFn_2406_, v_e_2407_, v_a_2408_, v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
lean_dec(v_a_2417_);
lean_dec_ref(v_a_2416_);
lean_dec(v_a_2415_);
lean_dec_ref(v_a_2414_);
lean_dec(v_a_2413_);
lean_dec_ref(v_a_2412_);
lean_dec(v_a_2411_);
lean_dec_ref(v_a_2410_);
lean_dec(v_a_2409_);
lean_dec(v_a_2408_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0(lean_object* v_e_2420_, lean_object* v_s_2421_){
_start:
{
lean_object* v_vars_2422_; lean_object* v_varMap_2423_; lean_object* v_denote_2424_; lean_object* v_natCastSet_2425_; lean_object* v_natCasts_2426_; uint8_t v_hasIntCast_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2435_; 
v_vars_2422_ = lean_ctor_get(v_s_2421_, 0);
v_varMap_2423_ = lean_ctor_get(v_s_2421_, 1);
v_denote_2424_ = lean_ctor_get(v_s_2421_, 2);
v_natCastSet_2425_ = lean_ctor_get(v_s_2421_, 3);
v_natCasts_2426_ = lean_ctor_get(v_s_2421_, 4);
v_hasIntCast_2427_ = lean_ctor_get_uint8(v_s_2421_, sizeof(void*)*5);
v_isSharedCheck_2435_ = !lean_is_exclusive(v_s_2421_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2429_ = v_s_2421_;
v_isShared_2430_ = v_isSharedCheck_2435_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_natCasts_2426_);
lean_inc(v_natCastSet_2425_);
lean_inc(v_denote_2424_);
lean_inc(v_varMap_2423_);
lean_inc(v_vars_2422_);
lean_dec(v_s_2421_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2435_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v___x_2431_; lean_object* v___x_2433_; 
v___x_2431_ = l_Lean_PersistentArray_push___redArg(v_natCasts_2426_, v_e_2420_);
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 4, v___x_2431_);
v___x_2433_ = v___x_2429_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v_vars_2422_);
lean_ctor_set(v_reuseFailAlloc_2434_, 1, v_varMap_2423_);
lean_ctor_set(v_reuseFailAlloc_2434_, 2, v_denote_2424_);
lean_ctor_set(v_reuseFailAlloc_2434_, 3, v_natCastSet_2425_);
lean_ctor_set(v_reuseFailAlloc_2434_, 4, v___x_2431_);
lean_ctor_set_uint8(v_reuseFailAlloc_2434_, sizeof(void*)*5, v_hasIntCast_2427_);
v___x_2433_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
return v___x_2433_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1(lean_object* v___f_2436_, lean_object* v___f_2437_, lean_object* v_e_2438_, lean_object* v_s_2439_){
_start:
{
lean_object* v_vars_2440_; lean_object* v_varMap_2441_; lean_object* v_denote_2442_; lean_object* v_natCastSet_2443_; lean_object* v_natCasts_2444_; uint8_t v_hasIntCast_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2454_; 
v_vars_2440_ = lean_ctor_get(v_s_2439_, 0);
v_varMap_2441_ = lean_ctor_get(v_s_2439_, 1);
v_denote_2442_ = lean_ctor_get(v_s_2439_, 2);
v_natCastSet_2443_ = lean_ctor_get(v_s_2439_, 3);
v_natCasts_2444_ = lean_ctor_get(v_s_2439_, 4);
v_hasIntCast_2445_ = lean_ctor_get_uint8(v_s_2439_, sizeof(void*)*5);
v_isSharedCheck_2454_ = !lean_is_exclusive(v_s_2439_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2447_ = v_s_2439_;
v_isShared_2448_ = v_isSharedCheck_2454_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_natCasts_2444_);
lean_inc(v_natCastSet_2443_);
lean_inc(v_denote_2442_);
lean_inc(v_varMap_2441_);
lean_inc(v_vars_2440_);
lean_dec(v_s_2439_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2454_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2449_ = lean_box(0);
v___x_2450_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2436_, v___f_2437_, v_natCastSet_2443_, v_e_2438_, v___x_2449_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 3, v___x_2450_);
v___x_2452_ = v___x_2447_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_vars_2440_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v_varMap_2441_);
lean_ctor_set(v_reuseFailAlloc_2453_, 2, v_denote_2442_);
lean_ctor_set(v_reuseFailAlloc_2453_, 3, v___x_2450_);
lean_ctor_set(v_reuseFailAlloc_2453_, 4, v_natCasts_2444_);
lean_ctor_set_uint8(v_reuseFailAlloc_2453_, sizeof(void*)*5, v_hasIntCast_2445_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2(lean_object* v_____do__lift_2455_, lean_object* v_e_2456_, lean_object* v_inst_2457_, lean_object* v_____do__lift_2458_){
_start:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed), 14, 3);
lean_closure_set(v___x_2459_, 0, v_____do__lift_2455_);
lean_closure_set(v___x_2459_, 1, v_____do__lift_2458_);
lean_closure_set(v___x_2459_, 2, v_e_2456_);
v___x_2460_ = lean_apply_2(v_inst_2457_, lean_box(0), v___x_2459_);
return v___x_2460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3(lean_object* v_e_2461_, lean_object* v_inst_2462_, lean_object* v_inst_2463_, lean_object* v_inst_2464_, lean_object* v_inst_2465_, lean_object* v_inst_2466_, lean_object* v_toBind_2467_, lean_object* v_____do__lift_2468_){
_start:
{
lean_object* v___f_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; 
v___f_2469_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2469_, 0, v_____do__lift_2468_);
lean_closure_set(v___f_2469_, 1, v_e_2461_);
lean_closure_set(v___f_2469_, 2, v_inst_2462_);
v___x_2470_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2463_, v_inst_2464_, v_inst_2465_, v_inst_2466_);
v___x_2471_ = lean_apply_4(v_toBind_2467_, lean_box(0), lean_box(0), v___x_2470_, v___f_2469_);
return v___x_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(lean_object* v_modifyRingState_2472_, lean_object* v___f_2473_, lean_object* v_inst_2474_, lean_object* v_toBind_2475_, lean_object* v___f_2476_, lean_object* v_____do__lift_2477_){
_start:
{
uint8_t v_hasIntCast_2478_; 
v_hasIntCast_2478_ = lean_ctor_get_uint8(v_____do__lift_2477_, sizeof(void*)*5);
if (v_hasIntCast_2478_ == 0)
{
lean_object* v___x_2479_; 
lean_dec(v___f_2476_);
lean_dec(v_toBind_2475_);
lean_dec_ref(v_inst_2474_);
v___x_2479_ = lean_apply_1(v_modifyRingState_2472_, v___f_2473_);
return v___x_2479_;
}
else
{
lean_object* v_getRing_2480_; lean_object* v___x_2481_; 
lean_dec_ref(v___f_2473_);
lean_dec(v_modifyRingState_2472_);
v_getRing_2480_ = lean_ctor_get(v_inst_2474_, 0);
lean_inc(v_getRing_2480_);
lean_dec_ref(v_inst_2474_);
v___x_2481_ = lean_apply_4(v_toBind_2475_, lean_box(0), lean_box(0), v_getRing_2480_, v___f_2476_);
return v___x_2481_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed(lean_object* v_modifyRingState_2482_, lean_object* v___f_2483_, lean_object* v_inst_2484_, lean_object* v_toBind_2485_, lean_object* v___f_2486_, lean_object* v_____do__lift_2487_){
_start:
{
lean_object* v_res_2488_; 
v_res_2488_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4(v_modifyRingState_2482_, v___f_2483_, v_inst_2484_, v_toBind_2485_, v___f_2486_, v_____do__lift_2487_);
lean_dec_ref(v_____do__lift_2487_);
return v_res_2488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5(lean_object* v_toBind_2489_, lean_object* v_getRingState_2490_, lean_object* v___f_2491_, lean_object* v_____r_2492_){
_start:
{
lean_object* v___x_2493_; 
v___x_2493_ = lean_apply_4(v_toBind_2489_, lean_box(0), lean_box(0), v_getRingState_2490_, v___f_2491_);
return v___x_2493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(lean_object* v_arg_2494_, lean_object* v_toPure_2495_, lean_object* v_modifyRingState_2496_, lean_object* v___f_2497_, lean_object* v_toBind_2498_, lean_object* v___f_2499_, lean_object* v_____do__lift_2500_){
_start:
{
lean_object* v___x_2501_; size_t v___x_2502_; size_t v___x_2503_; uint8_t v___x_2504_; 
v___x_2501_ = l_Lean_Expr_appArg_x21(v_____do__lift_2500_);
v___x_2502_ = lean_ptr_addr(v___x_2501_);
lean_dec_ref(v___x_2501_);
v___x_2503_ = lean_ptr_addr(v_arg_2494_);
v___x_2504_ = lean_usize_dec_eq(v___x_2502_, v___x_2503_);
if (v___x_2504_ == 0)
{
lean_object* v___x_2505_; lean_object* v___x_2506_; 
lean_dec(v___f_2499_);
lean_dec(v_toBind_2498_);
lean_dec_ref(v___f_2497_);
lean_dec(v_modifyRingState_2496_);
v___x_2505_ = lean_box(0);
v___x_2506_ = lean_apply_2(v_toPure_2495_, lean_box(0), v___x_2505_);
return v___x_2506_;
}
else
{
lean_object* v___x_2507_; lean_object* v___x_2508_; 
lean_dec(v_toPure_2495_);
v___x_2507_ = lean_apply_1(v_modifyRingState_2496_, v___f_2497_);
v___x_2508_ = lean_apply_4(v_toBind_2498_, lean_box(0), lean_box(0), v___x_2507_, v___f_2499_);
return v___x_2508_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed(lean_object* v_arg_2509_, lean_object* v_toPure_2510_, lean_object* v_modifyRingState_2511_, lean_object* v___f_2512_, lean_object* v_toBind_2513_, lean_object* v___f_2514_, lean_object* v_____do__lift_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6(v_arg_2509_, v_toPure_2510_, v_modifyRingState_2511_, v___f_2512_, v_toBind_2513_, v___f_2514_, v_____do__lift_2515_);
lean_dec_ref(v_____do__lift_2515_);
lean_dec_ref(v_arg_2509_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7(lean_object* v___f_2517_, lean_object* v___f_2518_, lean_object* v_e_2519_, lean_object* v_inst_2520_, lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_inst_2523_, lean_object* v_toBind_2524_, lean_object* v___f_2525_, lean_object* v_toPure_2526_, lean_object* v_____do__lift_2527_){
_start:
{
lean_object* v_natCastSet_2528_; uint8_t v___x_2529_; 
v_natCastSet_2528_ = lean_ctor_get(v_____do__lift_2527_, 3);
lean_inc_ref(v_natCastSet_2528_);
lean_dec_ref(v_____do__lift_2527_);
v___x_2529_ = l_Lean_PersistentHashMap_contains___redArg(v___f_2517_, v___f_2518_, v_natCastSet_2528_, v_e_2519_);
if (v___x_2529_ == 0)
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
lean_dec(v_toPure_2526_);
v___x_2530_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2520_, v_inst_2521_, v_inst_2522_, v_inst_2523_);
v___x_2531_ = lean_apply_4(v_toBind_2524_, lean_box(0), lean_box(0), v___x_2530_, v___f_2525_);
return v___x_2531_;
}
else
{
lean_object* v___x_2532_; lean_object* v___x_2533_; 
lean_dec(v___f_2525_);
lean_dec(v_toBind_2524_);
lean_dec_ref(v_inst_2523_);
lean_dec_ref(v_inst_2522_);
lean_dec_ref(v_inst_2521_);
lean_dec(v_inst_2520_);
v___x_2532_ = lean_box(0);
v___x_2533_ = lean_apply_2(v_toPure_2526_, lean_box(0), v___x_2532_);
return v___x_2533_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0(void){
_start:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2534_ = lean_unsigned_to_nat(32u);
v___x_2535_ = lean_mk_empty_array_with_capacity(v___x_2534_);
v___x_2536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
return v___x_2536_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1(void){
_start:
{
size_t v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2537_ = ((size_t)5ULL);
v___x_2538_ = lean_unsigned_to_nat(0u);
v___x_2539_ = lean_unsigned_to_nat(32u);
v___x_2540_ = lean_mk_empty_array_with_capacity(v___x_2539_);
v___x_2541_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__0);
v___x_2542_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2542_, 0, v___x_2541_);
lean_ctor_set(v___x_2542_, 1, v___x_2540_);
lean_ctor_set(v___x_2542_, 2, v___x_2538_);
lean_ctor_set(v___x_2542_, 3, v___x_2538_);
lean_ctor_set_usize(v___x_2542_, 4, v___x_2537_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(uint8_t v___x_2543_, lean_object* v_s_2544_){
_start:
{
lean_object* v_vars_2545_; lean_object* v_varMap_2546_; lean_object* v_denote_2547_; lean_object* v_natCastSet_2548_; lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2556_; 
v_vars_2545_ = lean_ctor_get(v_s_2544_, 0);
v_varMap_2546_ = lean_ctor_get(v_s_2544_, 1);
v_denote_2547_ = lean_ctor_get(v_s_2544_, 2);
v_natCastSet_2548_ = lean_ctor_get(v_s_2544_, 3);
v_isSharedCheck_2556_ = !lean_is_exclusive(v_s_2544_);
if (v_isSharedCheck_2556_ == 0)
{
lean_object* v_unused_2557_; 
v_unused_2557_ = lean_ctor_get(v_s_2544_, 4);
lean_dec(v_unused_2557_);
v___x_2550_ = v_s_2544_;
v_isShared_2551_ = v_isSharedCheck_2556_;
goto v_resetjp_2549_;
}
else
{
lean_inc(v_natCastSet_2548_);
lean_inc(v_denote_2547_);
lean_inc(v_varMap_2546_);
lean_inc(v_vars_2545_);
lean_dec(v_s_2544_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2556_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v___x_2552_; lean_object* v___x_2554_; 
v___x_2552_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1);
if (v_isShared_2551_ == 0)
{
lean_ctor_set(v___x_2550_, 4, v___x_2552_);
v___x_2554_ = v___x_2550_;
goto v_reusejp_2553_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v_vars_2545_);
lean_ctor_set(v_reuseFailAlloc_2555_, 1, v_varMap_2546_);
lean_ctor_set(v_reuseFailAlloc_2555_, 2, v_denote_2547_);
lean_ctor_set(v_reuseFailAlloc_2555_, 3, v_natCastSet_2548_);
lean_ctor_set(v_reuseFailAlloc_2555_, 4, v___x_2552_);
v___x_2554_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2553_;
}
v_reusejp_2553_:
{
lean_ctor_set_uint8(v___x_2554_, sizeof(void*)*5, v___x_2543_);
return v___x_2554_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed(lean_object* v___x_2558_, lean_object* v_s_2559_){
_start:
{
uint8_t v___x_1155__boxed_2560_; lean_object* v_res_2561_; 
v___x_1155__boxed_2560_ = lean_unbox(v___x_2558_);
v_res_2561_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8(v___x_1155__boxed_2560_, v_s_2559_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9(lean_object* v_ring_2562_, lean_object* v_intCastFn_2563_, lean_object* v_inst_2564_, lean_object* v_e_2565_){
_start:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2566_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___boxed), 14, 3);
lean_closure_set(v___x_2566_, 0, v_ring_2562_);
lean_closure_set(v___x_2566_, 1, v_intCastFn_2563_);
lean_closure_set(v___x_2566_, 2, v_e_2565_);
v___x_2567_ = lean_apply_2(v_inst_2564_, lean_box(0), v___x_2566_);
return v___x_2567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10(lean_object* v_ring_2568_, lean_object* v_inst_2569_, lean_object* v_inst_2570_, lean_object* v_natCasts_2571_, lean_object* v_intCastFn_2572_){
_start:
{
lean_object* v___f_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; 
v___f_2573_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__9), 4, 3);
lean_closure_set(v___f_2573_, 0, v_ring_2568_);
lean_closure_set(v___f_2573_, 1, v_intCastFn_2572_);
lean_closure_set(v___f_2573_, 2, v_inst_2569_);
v___x_2574_ = lean_unsigned_to_nat(0u);
v___x_2575_ = l_Lean_PersistentArray_forM___redArg(v_inst_2570_, v_natCasts_2571_, v___f_2573_, v___x_2574_);
return v___x_2575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11(lean_object* v_inst_2576_, lean_object* v_inst_2577_, lean_object* v_natCasts_2578_, lean_object* v_toBind_2579_, lean_object* v___x_2580_, lean_object* v_ring_2581_){
_start:
{
lean_object* v___f_2582_; lean_object* v___x_2583_; 
v___f_2582_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__10), 5, 4);
lean_closure_set(v___f_2582_, 0, v_ring_2581_);
lean_closure_set(v___f_2582_, 1, v_inst_2576_);
lean_closure_set(v___f_2582_, 2, v_inst_2577_);
lean_closure_set(v___f_2582_, 3, v_natCasts_2578_);
v___x_2583_ = lean_apply_4(v_toBind_2579_, lean_box(0), lean_box(0), v___x_2580_, v___f_2582_);
return v___x_2583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12(lean_object* v_inst_2584_, lean_object* v_toBind_2585_, lean_object* v___f_2586_, lean_object* v_____r_2587_){
_start:
{
lean_object* v_getRing_2588_; lean_object* v___x_2589_; 
v_getRing_2588_ = lean_ctor_get(v_inst_2584_, 0);
lean_inc(v_getRing_2588_);
lean_dec_ref(v_inst_2584_);
v___x_2589_ = lean_apply_4(v_toBind_2585_, lean_box(0), lean_box(0), v_getRing_2588_, v___f_2586_);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13(lean_object* v_inst_2590_, lean_object* v_inst_2591_, lean_object* v_toBind_2592_, lean_object* v___x_2593_, lean_object* v_inst_2594_, lean_object* v_modifyRingState_2595_, lean_object* v___f_2596_, lean_object* v_____do__lift_2597_){
_start:
{
lean_object* v_natCasts_2598_; lean_object* v___f_2599_; lean_object* v___f_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; 
v_natCasts_2598_ = lean_ctor_get(v_____do__lift_2597_, 4);
lean_inc_ref(v_natCasts_2598_);
lean_dec_ref(v_____do__lift_2597_);
lean_inc_n(v_toBind_2592_, 2);
v___f_2599_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__11), 6, 5);
lean_closure_set(v___f_2599_, 0, v_inst_2590_);
lean_closure_set(v___f_2599_, 1, v_inst_2591_);
lean_closure_set(v___f_2599_, 2, v_natCasts_2598_);
lean_closure_set(v___f_2599_, 3, v_toBind_2592_);
lean_closure_set(v___f_2599_, 4, v___x_2593_);
v___f_2600_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__12), 4, 3);
lean_closure_set(v___f_2600_, 0, v_inst_2594_);
lean_closure_set(v___f_2600_, 1, v_toBind_2592_);
lean_closure_set(v___f_2600_, 2, v___f_2599_);
v___x_2601_ = lean_apply_1(v_modifyRingState_2595_, v___f_2596_);
v___x_2602_ = lean_apply_4(v_toBind_2592_, lean_box(0), lean_box(0), v___x_2601_, v___f_2600_);
return v___x_2602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(lean_object* v_arg_2603_, lean_object* v_toPure_2604_, lean_object* v_toBind_2605_, lean_object* v_getRingState_2606_, lean_object* v___f_2607_, lean_object* v_____do__lift_2608_){
_start:
{
lean_object* v___x_2609_; size_t v___x_2610_; size_t v___x_2611_; uint8_t v___x_2612_; 
v___x_2609_ = l_Lean_Expr_appArg_x21(v_____do__lift_2608_);
v___x_2610_ = lean_ptr_addr(v___x_2609_);
lean_dec_ref(v___x_2609_);
v___x_2611_ = lean_ptr_addr(v_arg_2603_);
v___x_2612_ = lean_usize_dec_eq(v___x_2610_, v___x_2611_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
lean_dec(v___f_2607_);
lean_dec(v_getRingState_2606_);
lean_dec(v_toBind_2605_);
v___x_2613_ = lean_box(0);
v___x_2614_ = lean_apply_2(v_toPure_2604_, lean_box(0), v___x_2613_);
return v___x_2614_;
}
else
{
lean_object* v___x_2615_; 
lean_dec(v_toPure_2604_);
v___x_2615_ = lean_apply_4(v_toBind_2605_, lean_box(0), lean_box(0), v_getRingState_2606_, v___f_2607_);
return v___x_2615_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed(lean_object* v_arg_2616_, lean_object* v_toPure_2617_, lean_object* v_toBind_2618_, lean_object* v_getRingState_2619_, lean_object* v___f_2620_, lean_object* v_____do__lift_2621_){
_start:
{
lean_object* v_res_2622_; 
v_res_2622_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14(v_arg_2616_, v_toPure_2617_, v_toBind_2618_, v_getRingState_2619_, v___f_2620_, v_____do__lift_2621_);
lean_dec_ref(v_____do__lift_2621_);
lean_dec_ref(v_arg_2616_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(lean_object* v_arg_2623_, lean_object* v_inst_2624_, lean_object* v_inst_2625_, lean_object* v_inst_2626_, lean_object* v_inst_2627_, lean_object* v_inst_2628_, lean_object* v_toBind_2629_, lean_object* v_modifyRingState_2630_, lean_object* v___f_2631_, lean_object* v_arg_2632_, lean_object* v_toPure_2633_, lean_object* v_getRingState_2634_, lean_object* v_____do__lift_2635_){
_start:
{
uint8_t v_hasIntCast_2636_; 
v_hasIntCast_2636_ = lean_ctor_get_uint8(v_____do__lift_2635_, sizeof(void*)*5);
if (v_hasIntCast_2636_ == 0)
{
lean_object* v___x_2637_; 
v___x_2637_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_2623_);
if (lean_obj_tag(v___x_2637_) == 0)
{
lean_object* v___x_2638_; lean_object* v___f_2639_; lean_object* v___f_2640_; lean_object* v___x_2641_; 
lean_inc_ref(v_inst_2627_);
lean_inc_ref(v_inst_2625_);
v___x_2638_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2624_, v_inst_2625_, v_inst_2626_, v_inst_2627_);
lean_inc(v___x_2638_);
lean_inc_n(v_toBind_2629_, 2);
v___f_2639_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__13), 8, 7);
lean_closure_set(v___f_2639_, 0, v_inst_2628_);
lean_closure_set(v___f_2639_, 1, v_inst_2625_);
lean_closure_set(v___f_2639_, 2, v_toBind_2629_);
lean_closure_set(v___f_2639_, 3, v___x_2638_);
lean_closure_set(v___f_2639_, 4, v_inst_2627_);
lean_closure_set(v___f_2639_, 5, v_modifyRingState_2630_);
lean_closure_set(v___f_2639_, 6, v___f_2631_);
v___f_2640_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__14___boxed), 6, 5);
lean_closure_set(v___f_2640_, 0, v_arg_2632_);
lean_closure_set(v___f_2640_, 1, v_toPure_2633_);
lean_closure_set(v___f_2640_, 2, v_toBind_2629_);
lean_closure_set(v___f_2640_, 3, v_getRingState_2634_);
lean_closure_set(v___f_2640_, 4, v___f_2639_);
v___x_2641_ = lean_apply_4(v_toBind_2629_, lean_box(0), lean_box(0), v___x_2638_, v___f_2640_);
return v___x_2641_;
}
else
{
lean_object* v___x_2642_; lean_object* v___x_2643_; 
lean_dec_ref_known(v___x_2637_, 1);
lean_dec(v_getRingState_2634_);
lean_dec_ref(v_arg_2632_);
lean_dec_ref(v___f_2631_);
lean_dec(v_modifyRingState_2630_);
lean_dec(v_toBind_2629_);
lean_dec(v_inst_2628_);
lean_dec_ref(v_inst_2627_);
lean_dec_ref(v_inst_2626_);
lean_dec_ref(v_inst_2625_);
lean_dec(v_inst_2624_);
v___x_2642_ = lean_box(0);
v___x_2643_ = lean_apply_2(v_toPure_2633_, lean_box(0), v___x_2642_);
return v___x_2643_;
}
}
else
{
lean_object* v___x_2644_; lean_object* v___x_2645_; 
lean_dec(v_getRingState_2634_);
lean_dec_ref(v_arg_2632_);
lean_dec_ref(v___f_2631_);
lean_dec(v_modifyRingState_2630_);
lean_dec(v_toBind_2629_);
lean_dec(v_inst_2628_);
lean_dec_ref(v_inst_2627_);
lean_dec_ref(v_inst_2626_);
lean_dec_ref(v_inst_2625_);
lean_dec(v_inst_2624_);
v___x_2644_ = lean_box(0);
v___x_2645_ = lean_apply_2(v_toPure_2633_, lean_box(0), v___x_2644_);
return v___x_2645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed(lean_object* v_arg_2646_, lean_object* v_inst_2647_, lean_object* v_inst_2648_, lean_object* v_inst_2649_, lean_object* v_inst_2650_, lean_object* v_inst_2651_, lean_object* v_toBind_2652_, lean_object* v_modifyRingState_2653_, lean_object* v___f_2654_, lean_object* v_arg_2655_, lean_object* v_toPure_2656_, lean_object* v_getRingState_2657_, lean_object* v_____do__lift_2658_){
_start:
{
lean_object* v_res_2659_; 
v_res_2659_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15(v_arg_2646_, v_inst_2647_, v_inst_2648_, v_inst_2649_, v_inst_2650_, v_inst_2651_, v_toBind_2652_, v_modifyRingState_2653_, v___f_2654_, v_arg_2655_, v_toPure_2656_, v_getRingState_2657_, v_____do__lift_2658_);
lean_dec_ref(v_____do__lift_2658_);
lean_dec_ref(v_arg_2646_);
return v_res_2659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(lean_object* v_toPure_2660_, lean_object* v_inst_2661_, lean_object* v___f_2662_, lean_object* v_inst_2663_, lean_object* v_toBind_2664_, lean_object* v___f_2665_, lean_object* v___f_2666_, lean_object* v___f_2667_, lean_object* v___f_2668_, lean_object* v_e_2669_, lean_object* v_inst_2670_, lean_object* v_inst_2671_, lean_object* v_inst_2672_, lean_object* v_inst_2673_, lean_object* v_____x_2674_){
_start:
{
lean_object* v___x_2678_; uint8_t v___x_2679_; 
v___x_2678_ = l_Lean_Expr_cleanupAnnotations(v_____x_2674_);
v___x_2679_ = l_Lean_Expr_isApp(v___x_2678_);
if (v___x_2679_ == 0)
{
lean_dec_ref(v___x_2678_);
lean_dec(v_inst_2673_);
lean_dec_ref(v_inst_2672_);
lean_dec_ref(v_inst_2671_);
lean_dec(v_inst_2670_);
lean_dec_ref(v_e_2669_);
lean_dec_ref(v___f_2668_);
lean_dec_ref(v___f_2667_);
lean_dec_ref(v___f_2666_);
lean_dec(v___f_2665_);
lean_dec(v_toBind_2664_);
lean_dec_ref(v_inst_2663_);
lean_dec_ref(v___f_2662_);
lean_dec_ref(v_inst_2661_);
goto v___jp_2675_;
}
else
{
lean_object* v___x_2680_; uint8_t v___x_2681_; 
v___x_2680_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2678_);
v___x_2681_ = l_Lean_Expr_isApp(v___x_2680_);
if (v___x_2681_ == 0)
{
lean_dec_ref(v___x_2680_);
lean_dec_ref(v___x_2678_);
lean_dec(v_inst_2673_);
lean_dec_ref(v_inst_2672_);
lean_dec_ref(v_inst_2671_);
lean_dec(v_inst_2670_);
lean_dec_ref(v_e_2669_);
lean_dec_ref(v___f_2668_);
lean_dec_ref(v___f_2667_);
lean_dec_ref(v___f_2666_);
lean_dec(v___f_2665_);
lean_dec(v_toBind_2664_);
lean_dec_ref(v_inst_2663_);
lean_dec_ref(v___f_2662_);
lean_dec_ref(v_inst_2661_);
goto v___jp_2675_;
}
else
{
lean_object* v___x_2682_; uint8_t v___x_2683_; 
v___x_2682_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2680_);
v___x_2683_ = l_Lean_Expr_isApp(v___x_2682_);
if (v___x_2683_ == 0)
{
lean_dec_ref(v___x_2682_);
lean_dec_ref(v___x_2680_);
lean_dec_ref(v___x_2678_);
lean_dec(v_inst_2673_);
lean_dec_ref(v_inst_2672_);
lean_dec_ref(v_inst_2671_);
lean_dec(v_inst_2670_);
lean_dec_ref(v_e_2669_);
lean_dec_ref(v___f_2668_);
lean_dec_ref(v___f_2667_);
lean_dec_ref(v___f_2666_);
lean_dec(v___f_2665_);
lean_dec(v_toBind_2664_);
lean_dec_ref(v_inst_2663_);
lean_dec_ref(v___f_2662_);
lean_dec_ref(v_inst_2661_);
goto v___jp_2675_;
}
else
{
lean_object* v_arg_2684_; lean_object* v_arg_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; uint8_t v___x_2688_; 
v_arg_2684_ = lean_ctor_get(v___x_2678_, 1);
lean_inc_ref(v_arg_2684_);
lean_dec_ref(v___x_2678_);
v_arg_2685_ = lean_ctor_get(v___x_2680_, 1);
lean_inc_ref(v_arg_2685_);
lean_dec_ref(v___x_2680_);
v___x_2686_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2682_);
lean_dec_ref(v___x_2682_);
v___x_2687_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_2688_ = l_Lean_Expr_isConstOf(v___x_2686_, v___x_2687_);
if (v___x_2688_ == 0)
{
lean_object* v___x_2689_; uint8_t v___x_2690_; 
lean_dec(v_inst_2673_);
v___x_2689_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_2690_ = l_Lean_Expr_isConstOf(v___x_2686_, v___x_2689_);
lean_dec_ref(v___x_2686_);
if (v___x_2690_ == 0)
{
lean_dec_ref(v_arg_2685_);
lean_dec_ref(v_arg_2684_);
lean_dec_ref(v_inst_2672_);
lean_dec_ref(v_inst_2671_);
lean_dec(v_inst_2670_);
lean_dec_ref(v_e_2669_);
lean_dec_ref(v___f_2668_);
lean_dec_ref(v___f_2667_);
lean_dec_ref(v___f_2666_);
lean_dec(v___f_2665_);
lean_dec(v_toBind_2664_);
lean_dec_ref(v_inst_2663_);
lean_dec_ref(v___f_2662_);
lean_dec_ref(v_inst_2661_);
goto v___jp_2675_;
}
else
{
uint8_t v___x_2691_; 
v___x_2691_ = l_Lean_Meta_Sym_isNatValue(v_arg_2684_);
lean_dec_ref(v_arg_2684_);
if (v___x_2691_ == 0)
{
lean_object* v_getRingState_2692_; lean_object* v_modifyRingState_2693_; lean_object* v___f_2694_; lean_object* v___f_2695_; lean_object* v___f_2696_; lean_object* v___f_2697_; lean_object* v___x_2698_; 
v_getRingState_2692_ = lean_ctor_get(v_inst_2661_, 0);
lean_inc_n(v_getRingState_2692_, 2);
v_modifyRingState_2693_ = lean_ctor_get(v_inst_2661_, 1);
lean_inc_n(v_modifyRingState_2693_, 2);
lean_dec_ref(v_inst_2661_);
lean_inc_n(v_toBind_2664_, 4);
lean_inc_ref(v_inst_2663_);
v___f_2694_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2694_, 0, v_modifyRingState_2693_);
lean_closure_set(v___f_2694_, 1, v___f_2662_);
lean_closure_set(v___f_2694_, 2, v_inst_2663_);
lean_closure_set(v___f_2694_, 3, v_toBind_2664_);
lean_closure_set(v___f_2694_, 4, v___f_2665_);
v___f_2695_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__5), 4, 3);
lean_closure_set(v___f_2695_, 0, v_toBind_2664_);
lean_closure_set(v___f_2695_, 1, v_getRingState_2692_);
lean_closure_set(v___f_2695_, 2, v___f_2694_);
lean_inc(v_toPure_2660_);
v___f_2696_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__6___boxed), 7, 6);
lean_closure_set(v___f_2696_, 0, v_arg_2685_);
lean_closure_set(v___f_2696_, 1, v_toPure_2660_);
lean_closure_set(v___f_2696_, 2, v_modifyRingState_2693_);
lean_closure_set(v___f_2696_, 3, v___f_2666_);
lean_closure_set(v___f_2696_, 4, v_toBind_2664_);
lean_closure_set(v___f_2696_, 5, v___f_2695_);
v___f_2697_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__7), 11, 10);
lean_closure_set(v___f_2697_, 0, v___f_2667_);
lean_closure_set(v___f_2697_, 1, v___f_2668_);
lean_closure_set(v___f_2697_, 2, v_e_2669_);
lean_closure_set(v___f_2697_, 3, v_inst_2670_);
lean_closure_set(v___f_2697_, 4, v_inst_2671_);
lean_closure_set(v___f_2697_, 5, v_inst_2672_);
lean_closure_set(v___f_2697_, 6, v_inst_2663_);
lean_closure_set(v___f_2697_, 7, v_toBind_2664_);
lean_closure_set(v___f_2697_, 8, v___f_2696_);
lean_closure_set(v___f_2697_, 9, v_toPure_2660_);
v___x_2698_ = lean_apply_4(v_toBind_2664_, lean_box(0), lean_box(0), v_getRingState_2692_, v___f_2697_);
return v___x_2698_;
}
else
{
lean_object* v___x_2699_; lean_object* v___x_2700_; 
lean_dec_ref(v_arg_2685_);
lean_dec_ref(v_inst_2672_);
lean_dec_ref(v_inst_2671_);
lean_dec(v_inst_2670_);
lean_dec_ref(v_e_2669_);
lean_dec_ref(v___f_2668_);
lean_dec_ref(v___f_2667_);
lean_dec_ref(v___f_2666_);
lean_dec(v___f_2665_);
lean_dec(v_toBind_2664_);
lean_dec_ref(v_inst_2663_);
lean_dec_ref(v___f_2662_);
lean_dec_ref(v_inst_2661_);
v___x_2699_ = lean_box(0);
v___x_2700_ = lean_apply_2(v_toPure_2660_, lean_box(0), v___x_2699_);
return v___x_2700_;
}
}
}
else
{
lean_object* v_getRingState_2701_; lean_object* v_modifyRingState_2702_; lean_object* v___x_2703_; lean_object* v___f_2704_; lean_object* v___f_2705_; lean_object* v___x_2706_; 
lean_dec_ref(v___x_2686_);
lean_dec_ref(v_e_2669_);
lean_dec_ref(v___f_2668_);
lean_dec_ref(v___f_2667_);
lean_dec_ref(v___f_2666_);
lean_dec(v___f_2665_);
lean_dec_ref(v___f_2662_);
v_getRingState_2701_ = lean_ctor_get(v_inst_2661_, 0);
lean_inc_n(v_getRingState_2701_, 2);
v_modifyRingState_2702_ = lean_ctor_get(v_inst_2661_, 1);
lean_inc(v_modifyRingState_2702_);
lean_dec_ref(v_inst_2661_);
v___x_2703_ = lean_box(v___x_2688_);
v___f_2704_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_2704_, 0, v___x_2703_);
lean_inc(v_toBind_2664_);
v___f_2705_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__15___boxed), 13, 12);
lean_closure_set(v___f_2705_, 0, v_arg_2684_);
lean_closure_set(v___f_2705_, 1, v_inst_2670_);
lean_closure_set(v___f_2705_, 2, v_inst_2671_);
lean_closure_set(v___f_2705_, 3, v_inst_2672_);
lean_closure_set(v___f_2705_, 4, v_inst_2663_);
lean_closure_set(v___f_2705_, 5, v_inst_2673_);
lean_closure_set(v___f_2705_, 6, v_toBind_2664_);
lean_closure_set(v___f_2705_, 7, v_modifyRingState_2702_);
lean_closure_set(v___f_2705_, 8, v___f_2704_);
lean_closure_set(v___f_2705_, 9, v_arg_2685_);
lean_closure_set(v___f_2705_, 10, v_toPure_2660_);
lean_closure_set(v___f_2705_, 11, v_getRingState_2701_);
v___x_2706_ = lean_apply_4(v_toBind_2664_, lean_box(0), lean_box(0), v_getRingState_2701_, v___f_2705_);
return v___x_2706_;
}
}
}
}
v___jp_2675_:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; 
v___x_2676_ = lean_box(0);
v___x_2677_ = lean_apply_2(v_toPure_2660_, lean_box(0), v___x_2676_);
return v___x_2677_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed(lean_object* v_toPure_2707_, lean_object* v_inst_2708_, lean_object* v___f_2709_, lean_object* v_inst_2710_, lean_object* v_toBind_2711_, lean_object* v___f_2712_, lean_object* v___f_2713_, lean_object* v___f_2714_, lean_object* v___f_2715_, lean_object* v_e_2716_, lean_object* v_inst_2717_, lean_object* v_inst_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_____x_2721_){
_start:
{
lean_object* v_res_2722_; 
v_res_2722_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16(v_toPure_2707_, v_inst_2708_, v___f_2709_, v_inst_2710_, v_toBind_2711_, v___f_2712_, v___f_2713_, v___f_2714_, v___f_2715_, v_e_2716_, v_inst_2717_, v_inst_2718_, v_inst_2719_, v_inst_2720_, v_____x_2721_);
lean_dec_ref(v_____x_2721_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(lean_object* v_inst_2725_, lean_object* v_inst_2726_, lean_object* v_inst_2727_, lean_object* v_inst_2728_, lean_object* v_inst_2729_, lean_object* v_inst_2730_, lean_object* v_e_2731_){
_start:
{
lean_object* v_toApplicative_2732_; lean_object* v_toBind_2733_; lean_object* v_toPure_2734_; lean_object* v___f_2735_; lean_object* v___f_2736_; lean_object* v___f_2737_; lean_object* v___f_2738_; lean_object* v___f_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___f_2742_; lean_object* v___x_2743_; 
v_toApplicative_2732_ = lean_ctor_get(v_inst_2727_, 0);
v_toBind_2733_ = lean_ctor_get(v_inst_2727_, 1);
lean_inc_n(v_toBind_2733_, 3);
v_toPure_2734_ = lean_ctor_get(v_toApplicative_2732_, 1);
lean_inc(v_toPure_2734_);
lean_inc_ref_n(v_e_2731_, 4);
v___f_2735_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2735_, 0, v_e_2731_);
v___f_2736_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__0));
v___f_2737_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___closed__1));
v___f_2738_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2738_, 0, v___f_2736_);
lean_closure_set(v___f_2738_, 1, v___f_2737_);
lean_closure_set(v___f_2738_, 2, v_e_2731_);
lean_inc_ref(v_inst_2729_);
lean_inc_ref(v_inst_2728_);
lean_inc_ref(v_inst_2727_);
lean_inc_n(v_inst_2726_, 2);
lean_inc(v_inst_2725_);
v___f_2739_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2739_, 0, v_e_2731_);
lean_closure_set(v___f_2739_, 1, v_inst_2725_);
lean_closure_set(v___f_2739_, 2, v_inst_2726_);
lean_closure_set(v___f_2739_, 3, v_inst_2727_);
lean_closure_set(v___f_2739_, 4, v_inst_2728_);
lean_closure_set(v___f_2739_, 5, v_inst_2729_);
lean_closure_set(v___f_2739_, 6, v_toBind_2733_);
v___x_2740_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_2740_, 0, v_e_2731_);
v___x_2741_ = lean_apply_2(v_inst_2726_, lean_box(0), v___x_2740_);
v___f_2742_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__16___boxed), 15, 14);
lean_closure_set(v___f_2742_, 0, v_toPure_2734_);
lean_closure_set(v___f_2742_, 1, v_inst_2730_);
lean_closure_set(v___f_2742_, 2, v___f_2735_);
lean_closure_set(v___f_2742_, 3, v_inst_2729_);
lean_closure_set(v___f_2742_, 4, v_toBind_2733_);
lean_closure_set(v___f_2742_, 5, v___f_2739_);
lean_closure_set(v___f_2742_, 6, v___f_2738_);
lean_closure_set(v___f_2742_, 7, v___f_2736_);
lean_closure_set(v___f_2742_, 8, v___f_2737_);
lean_closure_set(v___f_2742_, 9, v_e_2731_);
lean_closure_set(v___f_2742_, 10, v_inst_2726_);
lean_closure_set(v___f_2742_, 11, v_inst_2727_);
lean_closure_set(v___f_2742_, 12, v_inst_2728_);
lean_closure_set(v___f_2742_, 13, v_inst_2725_);
v___x_2743_ = lean_apply_4(v_toBind_2733_, lean_box(0), lean_box(0), v___x_2741_, v___f_2742_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(lean_object* v_m_2744_, lean_object* v_inst_2745_, lean_object* v_inst_2746_, lean_object* v_inst_2747_, lean_object* v_inst_2748_, lean_object* v_inst_2749_, lean_object* v_inst_2750_, lean_object* v_inst_2751_, lean_object* v_e_2752_){
_start:
{
lean_object* v___x_2753_; 
v___x_2753_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg(v_inst_2745_, v_inst_2746_, v_inst_2748_, v_inst_2749_, v_inst_2750_, v_inst_2751_, v_e_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___boxed(lean_object* v_m_2754_, lean_object* v_inst_2755_, lean_object* v_inst_2756_, lean_object* v_inst_2757_, lean_object* v_inst_2758_, lean_object* v_inst_2759_, lean_object* v_inst_2760_, lean_object* v_inst_2761_, lean_object* v_e_2762_){
_start:
{
lean_object* v_res_2763_; 
v_res_2763_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast(v_m_2754_, v_inst_2755_, v_inst_2756_, v_inst_2757_, v_inst_2758_, v_inst_2759_, v_inst_2760_, v_inst_2761_, v_e_2762_);
lean_dec_ref(v_inst_2757_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_as_2766_, size_t v_i_2767_, size_t v_stop_2768_, lean_object* v_b_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_){
_start:
{
uint8_t v___x_2778_; 
v___x_2778_ = lean_usize_dec_eq(v_i_2767_, v_stop_2768_);
if (v___x_2778_ == 0)
{
lean_object* v___x_2779_; lean_object* v___x_2780_; 
v___x_2779_ = lean_array_uget_borrowed(v_as_2766_, v_i_2767_);
lean_inc(v___x_2779_);
lean_inc_ref(v_a_2765_);
lean_inc_ref(v_a_2764_);
v___x_2780_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_a_2764_, v_a_2765_, v___x_2779_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_);
if (lean_obj_tag(v___x_2780_) == 0)
{
lean_object* v_a_2781_; size_t v___x_2782_; size_t v___x_2783_; 
v_a_2781_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2781_);
lean_dec_ref_known(v___x_2780_, 1);
v___x_2782_ = ((size_t)1ULL);
v___x_2783_ = lean_usize_add(v_i_2767_, v___x_2782_);
v_i_2767_ = v___x_2783_;
v_b_2769_ = v_a_2781_;
goto _start;
}
else
{
lean_dec_ref(v_a_2765_);
lean_dec_ref(v_a_2764_);
return v___x_2780_;
}
}
else
{
lean_object* v___x_2785_; 
lean_dec_ref(v_a_2765_);
lean_dec_ref(v_a_2764_);
v___x_2785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2785_, 0, v_b_2769_);
return v___x_2785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg___boxed(lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_as_2788_, lean_object* v_i_2789_, lean_object* v_stop_2790_, lean_object* v_b_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_){
_start:
{
size_t v_i_boxed_2800_; size_t v_stop_boxed_2801_; lean_object* v_res_2802_; 
v_i_boxed_2800_ = lean_unbox_usize(v_i_2789_);
lean_dec(v_i_2789_);
v_stop_boxed_2801_ = lean_unbox_usize(v_stop_2790_);
lean_dec(v_stop_2790_);
v_res_2802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2786_, v_a_2787_, v_as_2788_, v_i_boxed_2800_, v_stop_boxed_2801_, v_b_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
lean_dec(v___y_2798_);
lean_dec_ref(v___y_2797_);
lean_dec(v___y_2796_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2794_);
lean_dec_ref(v___y_2793_);
lean_dec(v___y_2792_);
lean_dec_ref(v_as_2788_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_x_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_){
_start:
{
if (lean_obj_tag(v_x_2805_) == 0)
{
lean_object* v_cs_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2832_; 
v_cs_2818_ = lean_ctor_get(v_x_2805_, 0);
v_isSharedCheck_2832_ = !lean_is_exclusive(v_x_2805_);
if (v_isSharedCheck_2832_ == 0)
{
v___x_2820_ = v_x_2805_;
v_isShared_2821_ = v_isSharedCheck_2832_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_cs_2818_);
lean_dec(v_x_2805_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2832_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; uint8_t v___x_2825_; 
v___x_2822_ = lean_unsigned_to_nat(0u);
v___x_2823_ = lean_array_get_size(v_cs_2818_);
v___x_2824_ = lean_box(0);
v___x_2825_ = lean_nat_dec_lt(v___x_2822_, v___x_2823_);
if (v___x_2825_ == 0)
{
lean_object* v___x_2827_; 
lean_dec_ref(v_cs_2818_);
lean_dec_ref(v_a_2804_);
lean_dec_ref(v_a_2803_);
if (v_isShared_2821_ == 0)
{
lean_ctor_set(v___x_2820_, 0, v___x_2824_);
v___x_2827_ = v___x_2820_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v___x_2824_);
v___x_2827_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
return v___x_2827_;
}
}
else
{
size_t v___x_2829_; size_t v___x_2830_; lean_object* v___x_2831_; 
lean_del_object(v___x_2820_);
v___x_2829_ = ((size_t)0ULL);
v___x_2830_ = lean_usize_of_nat(v___x_2823_);
v___x_2831_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2803_, v_a_2804_, v_cs_2818_, v___x_2829_, v___x_2830_, v___x_2824_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_);
lean_dec_ref(v_cs_2818_);
return v___x_2831_;
}
}
}
else
{
lean_object* v_vs_2833_; lean_object* v___x_2835_; uint8_t v_isShared_2836_; uint8_t v_isSharedCheck_2847_; 
v_vs_2833_ = lean_ctor_get(v_x_2805_, 0);
v_isSharedCheck_2847_ = !lean_is_exclusive(v_x_2805_);
if (v_isSharedCheck_2847_ == 0)
{
v___x_2835_ = v_x_2805_;
v_isShared_2836_ = v_isSharedCheck_2847_;
goto v_resetjp_2834_;
}
else
{
lean_inc(v_vs_2833_);
lean_dec(v_x_2805_);
v___x_2835_ = lean_box(0);
v_isShared_2836_ = v_isSharedCheck_2847_;
goto v_resetjp_2834_;
}
v_resetjp_2834_:
{
lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; 
v___x_2837_ = lean_unsigned_to_nat(0u);
v___x_2838_ = lean_array_get_size(v_vs_2833_);
v___x_2839_ = lean_box(0);
v___x_2840_ = lean_nat_dec_lt(v___x_2837_, v___x_2838_);
if (v___x_2840_ == 0)
{
lean_object* v___x_2842_; 
lean_dec_ref(v_vs_2833_);
lean_dec_ref(v_a_2804_);
lean_dec_ref(v_a_2803_);
if (v_isShared_2836_ == 0)
{
lean_ctor_set_tag(v___x_2835_, 0);
lean_ctor_set(v___x_2835_, 0, v___x_2839_);
v___x_2842_ = v___x_2835_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v___x_2839_);
v___x_2842_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
return v___x_2842_;
}
}
else
{
size_t v___x_2844_; size_t v___x_2845_; lean_object* v___x_2846_; 
lean_del_object(v___x_2835_);
v___x_2844_ = ((size_t)0ULL);
v___x_2845_ = lean_usize_of_nat(v___x_2838_);
v___x_2846_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2803_, v_a_2804_, v_vs_2833_, v___x_2844_, v___x_2845_, v___x_2839_, v___y_2807_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_);
lean_dec_ref(v_vs_2833_);
return v___x_2846_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_as_2850_, size_t v_i_2851_, size_t v_stop_2852_, lean_object* v_b_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_){
_start:
{
uint8_t v___x_2866_; 
v___x_2866_ = lean_usize_dec_eq(v_i_2851_, v_stop_2852_);
if (v___x_2866_ == 0)
{
lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2867_ = lean_array_uget_borrowed(v_as_2850_, v_i_2851_);
lean_inc(v___x_2867_);
lean_inc_ref(v_a_2849_);
lean_inc_ref(v_a_2848_);
v___x_2868_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2848_, v_a_2849_, v___x_2867_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_);
if (lean_obj_tag(v___x_2868_) == 0)
{
lean_object* v_a_2869_; size_t v___x_2870_; size_t v___x_2871_; 
v_a_2869_ = lean_ctor_get(v___x_2868_, 0);
lean_inc(v_a_2869_);
lean_dec_ref_known(v___x_2868_, 1);
v___x_2870_ = ((size_t)1ULL);
v___x_2871_ = lean_usize_add(v_i_2851_, v___x_2870_);
v_i_2851_ = v___x_2871_;
v_b_2853_ = v_a_2869_;
goto _start;
}
else
{
lean_dec_ref(v_a_2849_);
lean_dec_ref(v_a_2848_);
return v___x_2868_;
}
}
else
{
lean_object* v___x_2873_; 
lean_dec_ref(v_a_2849_);
lean_dec_ref(v_a_2848_);
v___x_2873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2873_, 0, v_b_2853_);
return v___x_2873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23___boxed(lean_object** _args){
lean_object* v_a_2874_ = _args[0];
lean_object* v_a_2875_ = _args[1];
lean_object* v_as_2876_ = _args[2];
lean_object* v_i_2877_ = _args[3];
lean_object* v_stop_2878_ = _args[4];
lean_object* v_b_2879_ = _args[5];
lean_object* v___y_2880_ = _args[6];
lean_object* v___y_2881_ = _args[7];
lean_object* v___y_2882_ = _args[8];
lean_object* v___y_2883_ = _args[9];
lean_object* v___y_2884_ = _args[10];
lean_object* v___y_2885_ = _args[11];
lean_object* v___y_2886_ = _args[12];
lean_object* v___y_2887_ = _args[13];
lean_object* v___y_2888_ = _args[14];
lean_object* v___y_2889_ = _args[15];
lean_object* v___y_2890_ = _args[16];
lean_object* v___y_2891_ = _args[17];
_start:
{
size_t v_i_boxed_2892_; size_t v_stop_boxed_2893_; lean_object* v_res_2894_; 
v_i_boxed_2892_ = lean_unbox_usize(v_i_2877_);
lean_dec(v_i_2877_);
v_stop_boxed_2893_ = lean_unbox_usize(v_stop_2878_);
lean_dec(v_stop_2878_);
v_res_2894_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2874_, v_a_2875_, v_as_2876_, v_i_boxed_2892_, v_stop_boxed_2893_, v_b_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_);
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec(v___y_2886_);
lean_dec_ref(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec_ref(v___y_2883_);
lean_dec(v___y_2882_);
lean_dec(v___y_2881_);
lean_dec(v___y_2880_);
lean_dec_ref(v_as_2876_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22___boxed(lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_x_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v_res_2910_; 
v_res_2910_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2895_, v_a_2896_, v_x_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_);
lean_dec(v___y_2908_);
lean_dec_ref(v___y_2907_);
lean_dec(v___y_2906_);
lean_dec_ref(v___y_2905_);
lean_dec(v___y_2904_);
lean_dec_ref(v___y_2903_);
lean_dec(v___y_2902_);
lean_dec_ref(v___y_2901_);
lean_dec(v___y_2900_);
lean_dec(v___y_2899_);
lean_dec(v___y_2898_);
return v_res_2910_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0(void){
_start:
{
lean_object* v___x_2911_; 
v___x_2911_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_x_2914_, size_t v_x_2915_, size_t v_x_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_){
_start:
{
if (lean_obj_tag(v_x_2914_) == 0)
{
lean_object* v_cs_2929_; lean_object* v___x_2930_; size_t v___x_2931_; lean_object* v_j_2932_; lean_object* v___x_2933_; size_t v___x_2934_; size_t v___x_2935_; size_t v___x_2936_; size_t v___x_2937_; size_t v___x_2938_; size_t v___x_2939_; lean_object* v___x_2940_; 
v_cs_2929_ = lean_ctor_get(v_x_2914_, 0);
lean_inc_ref(v_cs_2929_);
lean_dec_ref_known(v_x_2914_, 1);
v___x_2930_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0);
v___x_2931_ = lean_usize_shift_right(v_x_2915_, v_x_2916_);
v_j_2932_ = lean_usize_to_nat(v___x_2931_);
v___x_2933_ = lean_array_get_borrowed(v___x_2930_, v_cs_2929_, v_j_2932_);
v___x_2934_ = ((size_t)1ULL);
v___x_2935_ = lean_usize_shift_left(v___x_2934_, v_x_2916_);
v___x_2936_ = lean_usize_sub(v___x_2935_, v___x_2934_);
v___x_2937_ = lean_usize_land(v_x_2915_, v___x_2936_);
v___x_2938_ = ((size_t)5ULL);
v___x_2939_ = lean_usize_sub(v_x_2916_, v___x_2938_);
lean_inc(v___x_2933_);
lean_inc_ref(v_a_2913_);
lean_inc_ref(v_a_2912_);
v___x_2940_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2912_, v_a_2913_, v___x_2933_, v___x_2937_, v___x_2939_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_);
if (lean_obj_tag(v___x_2940_) == 0)
{
lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2955_; 
v_isSharedCheck_2955_ = !lean_is_exclusive(v___x_2940_);
if (v_isSharedCheck_2955_ == 0)
{
lean_object* v_unused_2956_; 
v_unused_2956_ = lean_ctor_get(v___x_2940_, 0);
lean_dec(v_unused_2956_);
v___x_2942_ = v___x_2940_;
v_isShared_2943_ = v_isSharedCheck_2955_;
goto v_resetjp_2941_;
}
else
{
lean_dec(v___x_2940_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2955_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; uint8_t v___x_2948_; 
v___x_2944_ = lean_unsigned_to_nat(1u);
v___x_2945_ = lean_nat_add(v_j_2932_, v___x_2944_);
lean_dec(v_j_2932_);
v___x_2946_ = lean_array_get_size(v_cs_2929_);
v___x_2947_ = lean_box(0);
v___x_2948_ = lean_nat_dec_lt(v___x_2945_, v___x_2946_);
if (v___x_2948_ == 0)
{
lean_object* v___x_2950_; 
lean_dec(v___x_2945_);
lean_dec_ref(v_cs_2929_);
lean_dec_ref(v_a_2913_);
lean_dec_ref(v_a_2912_);
if (v_isShared_2943_ == 0)
{
lean_ctor_set(v___x_2942_, 0, v___x_2947_);
v___x_2950_ = v___x_2942_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v___x_2947_);
v___x_2950_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
return v___x_2950_;
}
}
else
{
size_t v___x_2952_; size_t v___x_2953_; lean_object* v___x_2954_; 
lean_del_object(v___x_2942_);
v___x_2952_ = lean_usize_of_nat(v___x_2945_);
lean_dec(v___x_2945_);
v___x_2953_ = lean_usize_of_nat(v___x_2946_);
v___x_2954_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__23(v_a_2912_, v_a_2913_, v_cs_2929_, v___x_2952_, v___x_2953_, v___x_2947_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_);
lean_dec_ref(v_cs_2929_);
return v___x_2954_;
}
}
}
else
{
lean_dec(v_j_2932_);
lean_dec_ref(v_cs_2929_);
lean_dec_ref(v_a_2913_);
lean_dec_ref(v_a_2912_);
return v___x_2940_;
}
}
else
{
lean_object* v_vs_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_2971_; 
v_vs_2957_ = lean_ctor_get(v_x_2914_, 0);
v_isSharedCheck_2971_ = !lean_is_exclusive(v_x_2914_);
if (v_isSharedCheck_2971_ == 0)
{
v___x_2959_ = v_x_2914_;
v_isShared_2960_ = v_isSharedCheck_2971_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_vs_2957_);
lean_dec(v_x_2914_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_2971_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; uint8_t v___x_2964_; 
v___x_2961_ = lean_usize_to_nat(v_x_2915_);
v___x_2962_ = lean_array_get_size(v_vs_2957_);
v___x_2963_ = lean_box(0);
v___x_2964_ = lean_nat_dec_lt(v___x_2961_, v___x_2962_);
if (v___x_2964_ == 0)
{
lean_object* v___x_2966_; 
lean_dec(v___x_2961_);
lean_dec_ref(v_vs_2957_);
lean_dec_ref(v_a_2913_);
lean_dec_ref(v_a_2912_);
if (v_isShared_2960_ == 0)
{
lean_ctor_set_tag(v___x_2959_, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2963_);
v___x_2966_ = v___x_2959_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2967_; 
v_reuseFailAlloc_2967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2967_, 0, v___x_2963_);
v___x_2966_ = v_reuseFailAlloc_2967_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
return v___x_2966_;
}
}
else
{
size_t v___x_2968_; size_t v___x_2969_; lean_object* v___x_2970_; 
lean_del_object(v___x_2959_);
v___x_2968_ = lean_usize_of_nat(v___x_2961_);
lean_dec(v___x_2961_);
v___x_2969_ = lean_usize_of_nat(v___x_2962_);
v___x_2970_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2912_, v_a_2913_, v_vs_2957_, v___x_2968_, v___x_2969_, v___x_2963_, v___y_2918_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_);
lean_dec_ref(v_vs_2957_);
return v___x_2970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___boxed(lean_object** _args){
lean_object* v_a_2972_ = _args[0];
lean_object* v_a_2973_ = _args[1];
lean_object* v_x_2974_ = _args[2];
lean_object* v_x_2975_ = _args[3];
lean_object* v_x_2976_ = _args[4];
lean_object* v___y_2977_ = _args[5];
lean_object* v___y_2978_ = _args[6];
lean_object* v___y_2979_ = _args[7];
lean_object* v___y_2980_ = _args[8];
lean_object* v___y_2981_ = _args[9];
lean_object* v___y_2982_ = _args[10];
lean_object* v___y_2983_ = _args[11];
lean_object* v___y_2984_ = _args[12];
lean_object* v___y_2985_ = _args[13];
lean_object* v___y_2986_ = _args[14];
lean_object* v___y_2987_ = _args[15];
lean_object* v___y_2988_ = _args[16];
_start:
{
size_t v_x_130788__boxed_2989_; size_t v_x_130789__boxed_2990_; lean_object* v_res_2991_; 
v_x_130788__boxed_2989_ = lean_unbox_usize(v_x_2975_);
lean_dec(v_x_2975_);
v_x_130789__boxed_2990_ = lean_unbox_usize(v_x_2976_);
lean_dec(v_x_2976_);
v_res_2991_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_2972_, v_a_2973_, v_x_2974_, v_x_130788__boxed_2989_, v_x_130789__boxed_2990_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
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
lean_dec(v___y_2977_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_t_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_){
_start:
{
lean_object* v_root_3007_; lean_object* v_tail_3008_; lean_object* v___x_3009_; 
v_root_3007_ = lean_ctor_get(v_t_2994_, 0);
lean_inc_ref(v_root_3007_);
v_tail_3008_ = lean_ctor_get(v_t_2994_, 1);
lean_inc_ref(v_tail_3008_);
lean_dec_ref(v_t_2994_);
lean_inc_ref(v_a_2993_);
lean_inc_ref(v_a_2992_);
v___x_3009_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16_spec__22(v_a_2992_, v_a_2993_, v_root_3007_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_);
if (lean_obj_tag(v___x_3009_) == 0)
{
lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3023_; 
v_isSharedCheck_3023_ = !lean_is_exclusive(v___x_3009_);
if (v_isSharedCheck_3023_ == 0)
{
lean_object* v_unused_3024_; 
v_unused_3024_ = lean_ctor_get(v___x_3009_, 0);
lean_dec(v_unused_3024_);
v___x_3011_ = v___x_3009_;
v_isShared_3012_ = v_isSharedCheck_3023_;
goto v_resetjp_3010_;
}
else
{
lean_dec(v___x_3009_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3023_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; uint8_t v___x_3016_; 
v___x_3013_ = lean_unsigned_to_nat(0u);
v___x_3014_ = lean_array_get_size(v_tail_3008_);
v___x_3015_ = lean_box(0);
v___x_3016_ = lean_nat_dec_lt(v___x_3013_, v___x_3014_);
if (v___x_3016_ == 0)
{
lean_object* v___x_3018_; 
lean_dec_ref(v_tail_3008_);
lean_dec_ref(v_a_2993_);
lean_dec_ref(v_a_2992_);
if (v_isShared_3012_ == 0)
{
lean_ctor_set(v___x_3011_, 0, v___x_3015_);
v___x_3018_ = v___x_3011_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v___x_3015_);
v___x_3018_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
return v___x_3018_;
}
}
else
{
size_t v___x_3020_; size_t v___x_3021_; lean_object* v___x_3022_; 
lean_del_object(v___x_3011_);
v___x_3020_ = ((size_t)0ULL);
v___x_3021_ = lean_usize_of_nat(v___x_3014_);
v___x_3022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_2992_, v_a_2993_, v_tail_3008_, v___x_3020_, v___x_3021_, v___x_3015_, v___y_2996_, v___y_3000_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_);
lean_dec_ref(v_tail_3008_);
return v___x_3022_;
}
}
}
else
{
lean_dec_ref(v_tail_3008_);
lean_dec_ref(v_a_2993_);
lean_dec_ref(v_a_2992_);
return v___x_3009_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18___boxed(lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_t_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_){
_start:
{
lean_object* v_res_3040_; 
v_res_3040_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(v_a_3025_, v_a_3026_, v_t_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
lean_dec(v___y_3034_);
lean_dec_ref(v___y_3033_);
lean_dec(v___y_3032_);
lean_dec_ref(v___y_3031_);
lean_dec(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec(v___y_3028_);
return v_res_3040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(lean_object* v_a_3041_, lean_object* v_a_3042_, lean_object* v_t_3043_, lean_object* v_start_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v___x_3057_; uint8_t v___x_3058_; 
v___x_3057_ = lean_unsigned_to_nat(0u);
v___x_3058_ = lean_nat_dec_eq(v_start_3044_, v___x_3057_);
if (v___x_3058_ == 0)
{
lean_object* v_root_3059_; lean_object* v_tail_3060_; size_t v_shift_3061_; lean_object* v_tailOff_3062_; uint8_t v___x_3063_; 
v_root_3059_ = lean_ctor_get(v_t_3043_, 0);
lean_inc_ref(v_root_3059_);
v_tail_3060_ = lean_ctor_get(v_t_3043_, 1);
lean_inc_ref(v_tail_3060_);
v_shift_3061_ = lean_ctor_get_usize(v_t_3043_, 4);
v_tailOff_3062_ = lean_ctor_get(v_t_3043_, 3);
lean_inc(v_tailOff_3062_);
lean_dec_ref(v_t_3043_);
v___x_3063_ = lean_nat_dec_le(v_tailOff_3062_, v_start_3044_);
if (v___x_3063_ == 0)
{
size_t v___x_3064_; lean_object* v___x_3065_; 
lean_dec(v_tailOff_3062_);
v___x_3064_ = lean_usize_of_nat(v_start_3044_);
lean_inc_ref(v_a_3042_);
lean_inc_ref(v_a_3041_);
v___x_3065_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16(v_a_3041_, v_a_3042_, v_root_3059_, v___x_3064_, v_shift_3061_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
if (lean_obj_tag(v___x_3065_) == 0)
{
lean_object* v___x_3067_; uint8_t v_isShared_3068_; uint8_t v_isSharedCheck_3078_; 
v_isSharedCheck_3078_ = !lean_is_exclusive(v___x_3065_);
if (v_isSharedCheck_3078_ == 0)
{
lean_object* v_unused_3079_; 
v_unused_3079_ = lean_ctor_get(v___x_3065_, 0);
lean_dec(v_unused_3079_);
v___x_3067_ = v___x_3065_;
v_isShared_3068_ = v_isSharedCheck_3078_;
goto v_resetjp_3066_;
}
else
{
lean_dec(v___x_3065_);
v___x_3067_ = lean_box(0);
v_isShared_3068_ = v_isSharedCheck_3078_;
goto v_resetjp_3066_;
}
v_resetjp_3066_:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; uint8_t v___x_3071_; 
v___x_3069_ = lean_array_get_size(v_tail_3060_);
v___x_3070_ = lean_box(0);
v___x_3071_ = lean_nat_dec_lt(v___x_3057_, v___x_3069_);
if (v___x_3071_ == 0)
{
lean_object* v___x_3073_; 
lean_dec_ref(v_tail_3060_);
lean_dec_ref(v_a_3042_);
lean_dec_ref(v_a_3041_);
if (v_isShared_3068_ == 0)
{
lean_ctor_set(v___x_3067_, 0, v___x_3070_);
v___x_3073_ = v___x_3067_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3070_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
return v___x_3073_;
}
}
else
{
size_t v___x_3075_; size_t v___x_3076_; lean_object* v___x_3077_; 
lean_del_object(v___x_3067_);
v___x_3075_ = ((size_t)0ULL);
v___x_3076_ = lean_usize_of_nat(v___x_3069_);
v___x_3077_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_3041_, v_a_3042_, v_tail_3060_, v___x_3075_, v___x_3076_, v___x_3070_, v___y_3046_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
lean_dec_ref(v_tail_3060_);
return v___x_3077_;
}
}
}
else
{
lean_dec_ref(v_tail_3060_);
lean_dec_ref(v_a_3042_);
lean_dec_ref(v_a_3041_);
return v___x_3065_;
}
}
else
{
lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; uint8_t v___x_3083_; 
lean_dec_ref(v_root_3059_);
v___x_3080_ = lean_nat_sub(v_start_3044_, v_tailOff_3062_);
lean_dec(v_tailOff_3062_);
v___x_3081_ = lean_array_get_size(v_tail_3060_);
v___x_3082_ = lean_box(0);
v___x_3083_ = lean_nat_dec_lt(v___x_3080_, v___x_3081_);
if (v___x_3083_ == 0)
{
lean_object* v___x_3084_; 
lean_dec(v___x_3080_);
lean_dec_ref(v_tail_3060_);
lean_dec_ref(v_a_3042_);
lean_dec_ref(v_a_3041_);
v___x_3084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3082_);
return v___x_3084_;
}
else
{
size_t v___x_3085_; size_t v___x_3086_; lean_object* v___x_3087_; 
v___x_3085_ = lean_usize_of_nat(v___x_3080_);
lean_dec(v___x_3080_);
v___x_3086_ = lean_usize_of_nat(v___x_3081_);
v___x_3087_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_3041_, v_a_3042_, v_tail_3060_, v___x_3085_, v___x_3086_, v___x_3082_, v___y_3046_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
lean_dec_ref(v_tail_3060_);
return v___x_3087_;
}
}
}
else
{
lean_object* v___x_3088_; 
v___x_3088_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__18(v_a_3041_, v_a_3042_, v_t_3043_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
return v___x_3088_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8___boxed(lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_t_3091_, lean_object* v_start_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_){
_start:
{
lean_object* v_res_3105_; 
v_res_3105_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(v_a_3089_, v_a_3090_, v_t_3091_, v_start_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_, v___y_3102_, v___y_3103_);
lean_dec(v___y_3103_);
lean_dec_ref(v___y_3102_);
lean_dec(v___y_3101_);
lean_dec_ref(v___y_3100_);
lean_dec(v___y_3099_);
lean_dec_ref(v___y_3098_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec(v___y_3095_);
lean_dec(v___y_3094_);
lean_dec(v___y_3093_);
lean_dec(v_start_3092_);
return v_res_3105_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_keys_3106_, lean_object* v_i_3107_, lean_object* v_k_3108_){
_start:
{
lean_object* v___x_3109_; uint8_t v___x_3110_; 
v___x_3109_ = lean_array_get_size(v_keys_3106_);
v___x_3110_ = lean_nat_dec_lt(v_i_3107_, v___x_3109_);
if (v___x_3110_ == 0)
{
lean_dec(v_i_3107_);
return v___x_3110_;
}
else
{
lean_object* v_k_x27_3111_; size_t v___x_3112_; size_t v___x_3113_; uint8_t v___x_3114_; 
v_k_x27_3111_ = lean_array_fget_borrowed(v_keys_3106_, v_i_3107_);
v___x_3112_ = lean_ptr_addr(v_k_3108_);
v___x_3113_ = lean_ptr_addr(v_k_x27_3111_);
v___x_3114_ = lean_usize_dec_eq(v___x_3112_, v___x_3113_);
if (v___x_3114_ == 0)
{
lean_object* v___x_3115_; lean_object* v___x_3116_; 
v___x_3115_ = lean_unsigned_to_nat(1u);
v___x_3116_ = lean_nat_add(v_i_3107_, v___x_3115_);
lean_dec(v_i_3107_);
v_i_3107_ = v___x_3116_;
goto _start;
}
else
{
lean_dec(v_i_3107_);
return v___x_3110_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_keys_3118_, lean_object* v_i_3119_, lean_object* v_k_3120_){
_start:
{
uint8_t v_res_3121_; lean_object* v_r_3122_; 
v_res_3121_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_keys_3118_, v_i_3119_, v_k_3120_);
lean_dec_ref(v_k_3120_);
lean_dec_ref(v_keys_3118_);
v_r_3122_ = lean_box(v_res_3121_);
return v_r_3122_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(lean_object* v_x_3123_, size_t v_x_3124_, lean_object* v_x_3125_){
_start:
{
if (lean_obj_tag(v_x_3123_) == 0)
{
lean_object* v_es_3126_; lean_object* v___x_3127_; size_t v___x_3128_; size_t v___x_3129_; lean_object* v_j_3130_; lean_object* v___x_3131_; 
v_es_3126_ = lean_ctor_get(v_x_3123_, 0);
v___x_3127_ = lean_box(2);
v___x_3128_ = ((size_t)31ULL);
v___x_3129_ = lean_usize_land(v_x_3124_, v___x_3128_);
v_j_3130_ = lean_usize_to_nat(v___x_3129_);
v___x_3131_ = lean_array_get_borrowed(v___x_3127_, v_es_3126_, v_j_3130_);
lean_dec(v_j_3130_);
switch(lean_obj_tag(v___x_3131_))
{
case 0:
{
lean_object* v_key_3132_; size_t v___x_3133_; size_t v___x_3134_; uint8_t v___x_3135_; 
v_key_3132_ = lean_ctor_get(v___x_3131_, 0);
v___x_3133_ = lean_ptr_addr(v_x_3125_);
v___x_3134_ = lean_ptr_addr(v_key_3132_);
v___x_3135_ = lean_usize_dec_eq(v___x_3133_, v___x_3134_);
return v___x_3135_;
}
case 1:
{
lean_object* v_node_3136_; size_t v___x_3137_; size_t v___x_3138_; 
v_node_3136_ = lean_ctor_get(v___x_3131_, 0);
v___x_3137_ = ((size_t)5ULL);
v___x_3138_ = lean_usize_shift_right(v_x_3124_, v___x_3137_);
v_x_3123_ = v_node_3136_;
v_x_3124_ = v___x_3138_;
goto _start;
}
default: 
{
uint8_t v___x_3140_; 
v___x_3140_ = 0;
return v___x_3140_;
}
}
}
else
{
lean_object* v_ks_3141_; lean_object* v___x_3142_; uint8_t v___x_3143_; 
v_ks_3141_ = lean_ctor_get(v_x_3123_, 0);
v___x_3142_ = lean_unsigned_to_nat(0u);
v___x_3143_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_ks_3141_, v___x_3142_, v_x_3125_);
return v___x_3143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_3144_, lean_object* v_x_3145_, lean_object* v_x_3146_){
_start:
{
size_t v_x_131116__boxed_3147_; uint8_t v_res_3148_; lean_object* v_r_3149_; 
v_x_131116__boxed_3147_ = lean_unbox_usize(v_x_3145_);
lean_dec(v_x_3145_);
v_res_3148_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_3144_, v_x_131116__boxed_3147_, v_x_3146_);
lean_dec_ref(v_x_3146_);
lean_dec_ref(v_x_3144_);
v_r_3149_ = lean_box(v_res_3148_);
return v_r_3149_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(lean_object* v_x_3150_, lean_object* v_x_3151_){
_start:
{
size_t v___x_3152_; size_t v___x_3153_; size_t v___x_3154_; uint64_t v___x_3155_; size_t v___x_3156_; uint8_t v___x_3157_; 
v___x_3152_ = lean_ptr_addr(v_x_3151_);
v___x_3153_ = ((size_t)3ULL);
v___x_3154_ = lean_usize_shift_right(v___x_3152_, v___x_3153_);
v___x_3155_ = lean_usize_to_uint64(v___x_3154_);
v___x_3156_ = lean_uint64_to_usize(v___x_3155_);
v___x_3157_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_3150_, v___x_3156_, v_x_3151_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg___boxed(lean_object* v_x_3158_, lean_object* v_x_3159_){
_start:
{
uint8_t v_res_3160_; lean_object* v_r_3161_; 
v_res_3160_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_x_3158_, v_x_3159_);
lean_dec_ref(v_x_3159_);
lean_dec_ref(v_x_3158_);
v_r_3161_ = lean_box(v_res_3160_);
return v_r_3161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0(lean_object* v_a_3162_, lean_object* v_s_3163_){
_start:
{
lean_object* v_id_3164_; lean_object* v_type_3165_; lean_object* v_u_3166_; lean_object* v_ringInst_3167_; lean_object* v_semiringInst_3168_; lean_object* v_charInst_x3f_3169_; uint8_t v_symbolicChar_3170_; lean_object* v_addFn_x3f_3171_; lean_object* v_mulFn_x3f_3172_; lean_object* v_subFn_x3f_3173_; lean_object* v_negFn_x3f_3174_; lean_object* v_powFn_x3f_3175_; lean_object* v_natCastFn_x3f_3176_; lean_object* v_natSMulFn_x3f_3177_; lean_object* v_intSMulFn_x3f_3178_; lean_object* v_one_x3f_3179_; lean_object* v___x_3181_; uint8_t v_isShared_3182_; uint8_t v_isSharedCheck_3187_; 
v_id_3164_ = lean_ctor_get(v_s_3163_, 0);
v_type_3165_ = lean_ctor_get(v_s_3163_, 1);
v_u_3166_ = lean_ctor_get(v_s_3163_, 2);
v_ringInst_3167_ = lean_ctor_get(v_s_3163_, 3);
v_semiringInst_3168_ = lean_ctor_get(v_s_3163_, 4);
v_charInst_x3f_3169_ = lean_ctor_get(v_s_3163_, 5);
v_symbolicChar_3170_ = lean_ctor_get_uint8(v_s_3163_, sizeof(void*)*16);
v_addFn_x3f_3171_ = lean_ctor_get(v_s_3163_, 6);
v_mulFn_x3f_3172_ = lean_ctor_get(v_s_3163_, 7);
v_subFn_x3f_3173_ = lean_ctor_get(v_s_3163_, 8);
v_negFn_x3f_3174_ = lean_ctor_get(v_s_3163_, 9);
v_powFn_x3f_3175_ = lean_ctor_get(v_s_3163_, 10);
v_natCastFn_x3f_3176_ = lean_ctor_get(v_s_3163_, 12);
v_natSMulFn_x3f_3177_ = lean_ctor_get(v_s_3163_, 13);
v_intSMulFn_x3f_3178_ = lean_ctor_get(v_s_3163_, 14);
v_one_x3f_3179_ = lean_ctor_get(v_s_3163_, 15);
v_isSharedCheck_3187_ = !lean_is_exclusive(v_s_3163_);
if (v_isSharedCheck_3187_ == 0)
{
lean_object* v_unused_3188_; 
v_unused_3188_ = lean_ctor_get(v_s_3163_, 11);
lean_dec(v_unused_3188_);
v___x_3181_ = v_s_3163_;
v_isShared_3182_ = v_isSharedCheck_3187_;
goto v_resetjp_3180_;
}
else
{
lean_inc(v_one_x3f_3179_);
lean_inc(v_intSMulFn_x3f_3178_);
lean_inc(v_natSMulFn_x3f_3177_);
lean_inc(v_natCastFn_x3f_3176_);
lean_inc(v_powFn_x3f_3175_);
lean_inc(v_negFn_x3f_3174_);
lean_inc(v_subFn_x3f_3173_);
lean_inc(v_mulFn_x3f_3172_);
lean_inc(v_addFn_x3f_3171_);
lean_inc(v_charInst_x3f_3169_);
lean_inc(v_semiringInst_3168_);
lean_inc(v_ringInst_3167_);
lean_inc(v_u_3166_);
lean_inc(v_type_3165_);
lean_inc(v_id_3164_);
lean_dec(v_s_3163_);
v___x_3181_ = lean_box(0);
v_isShared_3182_ = v_isSharedCheck_3187_;
goto v_resetjp_3180_;
}
v_resetjp_3180_:
{
lean_object* v___x_3183_; lean_object* v___x_3185_; 
v___x_3183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3183_, 0, v_a_3162_);
if (v_isShared_3182_ == 0)
{
lean_ctor_set(v___x_3181_, 11, v___x_3183_);
v___x_3185_ = v___x_3181_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_id_3164_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_type_3165_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v_u_3166_);
lean_ctor_set(v_reuseFailAlloc_3186_, 3, v_ringInst_3167_);
lean_ctor_set(v_reuseFailAlloc_3186_, 4, v_semiringInst_3168_);
lean_ctor_set(v_reuseFailAlloc_3186_, 5, v_charInst_x3f_3169_);
lean_ctor_set(v_reuseFailAlloc_3186_, 6, v_addFn_x3f_3171_);
lean_ctor_set(v_reuseFailAlloc_3186_, 7, v_mulFn_x3f_3172_);
lean_ctor_set(v_reuseFailAlloc_3186_, 8, v_subFn_x3f_3173_);
lean_ctor_set(v_reuseFailAlloc_3186_, 9, v_negFn_x3f_3174_);
lean_ctor_set(v_reuseFailAlloc_3186_, 10, v_powFn_x3f_3175_);
lean_ctor_set(v_reuseFailAlloc_3186_, 11, v___x_3183_);
lean_ctor_set(v_reuseFailAlloc_3186_, 12, v_natCastFn_x3f_3176_);
lean_ctor_set(v_reuseFailAlloc_3186_, 13, v_natSMulFn_x3f_3177_);
lean_ctor_set(v_reuseFailAlloc_3186_, 14, v_intSMulFn_x3f_3178_);
lean_ctor_set(v_reuseFailAlloc_3186_, 15, v_one_x3f_3179_);
lean_ctor_set_uint8(v_reuseFailAlloc_3186_, sizeof(void*)*16, v_symbolicChar_3170_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
return v___x_3185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_){
_start:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3200_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
if (lean_obj_tag(v___x_3212_) == 0)
{
lean_object* v_a_3213_; lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3288_; 
v_a_3213_ = lean_ctor_get(v___x_3212_, 0);
v_isSharedCheck_3288_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3215_ = v___x_3212_;
v_isShared_3216_ = v_isSharedCheck_3288_;
goto v_resetjp_3214_;
}
else
{
lean_inc(v_a_3213_);
lean_dec(v___x_3212_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3288_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v_intCastFn_x3f_3217_; 
v_intCastFn_x3f_3217_ = lean_ctor_get(v_a_3213_, 11);
if (lean_obj_tag(v_intCastFn_x3f_3217_) == 1)
{
lean_object* v_val_3218_; lean_object* v___x_3220_; 
lean_inc_ref(v_intCastFn_x3f_3217_);
lean_dec(v_a_3213_);
v_val_3218_ = lean_ctor_get(v_intCastFn_x3f_3217_, 0);
lean_inc(v_val_3218_);
lean_dec_ref_known(v_intCastFn_x3f_3217_, 1);
if (v_isShared_3216_ == 0)
{
lean_ctor_set(v___x_3215_, 0, v_val_3218_);
v___x_3220_ = v___x_3215_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v_val_3218_);
v___x_3220_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
return v___x_3220_;
}
}
else
{
lean_object* v_type_3222_; lean_object* v_u_3223_; lean_object* v_ringInst_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v_inst_x27_3229_; lean_object* v_inst_3231_; lean_object* v___y_3232_; lean_object* v___y_3233_; lean_object* v___y_3234_; lean_object* v___y_3235_; lean_object* v___y_3236_; lean_object* v___y_3237_; lean_object* v___y_3238_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v_instType_3266_; lean_object* v___x_3267_; 
lean_del_object(v___x_3215_);
v_type_3222_ = lean_ctor_get(v_a_3213_, 1);
lean_inc_ref_n(v_type_3222_, 3);
v_u_3223_ = lean_ctor_get(v_a_3213_, 2);
lean_inc(v_u_3223_);
v_ringInst_3224_ = lean_ctor_get(v_a_3213_, 3);
lean_inc_ref(v_ringInst_3224_);
lean_dec(v_a_3213_);
v___x_3225_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0));
v___x_3226_ = lean_box(0);
v___x_3227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3227_, 0, v_u_3223_);
lean_ctor_set(v___x_3227_, 1, v___x_3226_);
lean_inc_ref_n(v___x_3227_, 2);
v___x_3228_ = l_Lean_mkConst(v___x_3225_, v___x_3227_);
v_inst_x27_3229_ = l_Lean_mkAppB(v___x_3228_, v_type_3222_, v_ringInst_3224_);
v___x_3264_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1));
v___x_3265_ = l_Lean_mkConst(v___x_3264_, v___x_3227_);
v_instType_3266_ = l_Lean_Expr_app___override(v___x_3265_, v_type_3222_);
v___x_3267_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3266_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
if (lean_obj_tag(v___x_3267_) == 0)
{
lean_object* v_a_3268_; 
v_a_3268_ = lean_ctor_get(v___x_3267_, 0);
lean_inc(v_a_3268_);
lean_dec_ref_known(v___x_3267_, 1);
if (lean_obj_tag(v_a_3268_) == 0)
{
v_inst_3231_ = v_inst_x27_3229_;
v___y_3232_ = v___y_3200_;
v___y_3233_ = v___y_3205_;
v___y_3234_ = v___y_3206_;
v___y_3235_ = v___y_3207_;
v___y_3236_ = v___y_3208_;
v___y_3237_ = v___y_3209_;
v___y_3238_ = v___y_3210_;
goto v___jp_3230_;
}
else
{
lean_object* v_val_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; 
v_val_3269_ = lean_ctor_get(v_a_3268_, 0);
lean_inc_n(v_val_3269_, 2);
lean_dec_ref_known(v_a_3268_, 1);
v___x_3270_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3));
v___x_3271_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3270_, v_val_3269_, v_inst_x27_3229_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
if (lean_obj_tag(v___x_3271_) == 0)
{
lean_dec_ref_known(v___x_3271_, 1);
v_inst_3231_ = v_val_3269_;
v___y_3232_ = v___y_3200_;
v___y_3233_ = v___y_3205_;
v___y_3234_ = v___y_3206_;
v___y_3235_ = v___y_3207_;
v___y_3236_ = v___y_3208_;
v___y_3237_ = v___y_3209_;
v___y_3238_ = v___y_3210_;
goto v___jp_3230_;
}
else
{
lean_object* v_a_3272_; lean_object* v___x_3274_; uint8_t v_isShared_3275_; uint8_t v_isSharedCheck_3279_; 
lean_dec(v_val_3269_);
lean_dec_ref_known(v___x_3227_, 2);
lean_dec_ref(v_type_3222_);
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
v_isSharedCheck_3279_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3274_ = v___x_3271_;
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
else
{
lean_inc(v_a_3272_);
lean_dec(v___x_3271_);
v___x_3274_ = lean_box(0);
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
v_resetjp_3273_:
{
lean_object* v___x_3277_; 
if (v_isShared_3275_ == 0)
{
v___x_3277_ = v___x_3274_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_a_3272_);
v___x_3277_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
return v___x_3277_;
}
}
}
}
}
else
{
lean_object* v_a_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3287_; 
lean_dec_ref(v_inst_x27_3229_);
lean_dec_ref_known(v___x_3227_, 2);
lean_dec_ref(v_type_3222_);
v_a_3280_ = lean_ctor_get(v___x_3267_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___x_3267_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3282_ = v___x_3267_;
v_isShared_3283_ = v_isSharedCheck_3287_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_a_3280_);
lean_dec(v___x_3267_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3287_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v___x_3285_; 
if (v_isShared_3283_ == 0)
{
v___x_3285_ = v___x_3282_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v_a_3280_);
v___x_3285_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
return v___x_3285_;
}
}
}
v___jp_3230_:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v___x_3239_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3240_ = l_Lean_mkConst(v___x_3239_, v___x_3227_);
v___x_3241_ = l_Lean_mkAppB(v___x_3240_, v_type_3222_, v_inst_3231_);
v___x_3242_ = l_Lean_Meta_Sym_canon(v___x_3241_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, v___y_3238_);
if (lean_obj_tag(v___x_3242_) == 0)
{
lean_object* v_a_3243_; lean_object* v___x_3244_; 
v_a_3243_ = lean_ctor_get(v___x_3242_, 0);
lean_inc(v_a_3243_);
lean_dec_ref_known(v___x_3242_, 1);
v___x_3244_ = l_Lean_Meta_Sym_shareCommon(v_a_3243_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, v___y_3238_);
if (lean_obj_tag(v___x_3244_) == 0)
{
lean_object* v_a_3245_; lean_object* v___f_3246_; lean_object* v___x_3247_; 
v_a_3245_ = lean_ctor_get(v___x_3244_, 0);
lean_inc_n(v_a_3245_, 2);
lean_dec_ref_known(v___x_3244_, 1);
v___f_3246_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___lam__0), 2, 1);
lean_closure_set(v___f_3246_, 0, v_a_3245_);
v___x_3247_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(v___f_3246_, v___y_3232_, v___y_3234_);
if (lean_obj_tag(v___x_3247_) == 0)
{
lean_object* v___x_3249_; uint8_t v_isShared_3250_; uint8_t v_isSharedCheck_3254_; 
v_isSharedCheck_3254_ = !lean_is_exclusive(v___x_3247_);
if (v_isSharedCheck_3254_ == 0)
{
lean_object* v_unused_3255_; 
v_unused_3255_ = lean_ctor_get(v___x_3247_, 0);
lean_dec(v_unused_3255_);
v___x_3249_ = v___x_3247_;
v_isShared_3250_ = v_isSharedCheck_3254_;
goto v_resetjp_3248_;
}
else
{
lean_dec(v___x_3247_);
v___x_3249_ = lean_box(0);
v_isShared_3250_ = v_isSharedCheck_3254_;
goto v_resetjp_3248_;
}
v_resetjp_3248_:
{
lean_object* v___x_3252_; 
if (v_isShared_3250_ == 0)
{
lean_ctor_set(v___x_3249_, 0, v_a_3245_);
v___x_3252_ = v___x_3249_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v_a_3245_);
v___x_3252_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
return v___x_3252_;
}
}
}
else
{
lean_object* v_a_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3263_; 
lean_dec(v_a_3245_);
v_a_3256_ = lean_ctor_get(v___x_3247_, 0);
v_isSharedCheck_3263_ = !lean_is_exclusive(v___x_3247_);
if (v_isSharedCheck_3263_ == 0)
{
v___x_3258_ = v___x_3247_;
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_a_3256_);
lean_dec(v___x_3247_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v___x_3261_; 
if (v_isShared_3259_ == 0)
{
v___x_3261_ = v___x_3258_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_a_3256_);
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
return v___x_3244_;
}
}
else
{
return v___x_3242_;
}
}
}
}
}
else
{
lean_object* v_a_3289_; lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3296_; 
v_a_3289_ = lean_ctor_get(v___x_3212_, 0);
v_isSharedCheck_3296_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3296_ == 0)
{
v___x_3291_ = v___x_3212_;
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
else
{
lean_inc(v_a_3289_);
lean_dec(v___x_3212_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
lean_object* v___x_3294_; 
if (v_isShared_3292_ == 0)
{
v___x_3294_ = v___x_3291_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_a_3289_);
v___x_3294_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
return v___x_3294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___boxed(lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v_res_3309_; 
v_res_3309_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
lean_dec(v___y_3307_);
lean_dec_ref(v___y_3306_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec(v___y_3301_);
lean_dec_ref(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec(v___y_3297_);
return v_res_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0(lean_object* v_a_3310_, lean_object* v_s_3311_){
_start:
{
lean_object* v_id_3312_; lean_object* v_type_3313_; lean_object* v_u_3314_; lean_object* v_ringInst_3315_; lean_object* v_semiringInst_3316_; lean_object* v_charInst_x3f_3317_; uint8_t v_symbolicChar_3318_; lean_object* v_addFn_x3f_3319_; lean_object* v_mulFn_x3f_3320_; lean_object* v_subFn_x3f_3321_; lean_object* v_negFn_x3f_3322_; lean_object* v_powFn_x3f_3323_; lean_object* v_intCastFn_x3f_3324_; lean_object* v_natSMulFn_x3f_3325_; lean_object* v_intSMulFn_x3f_3326_; lean_object* v_one_x3f_3327_; lean_object* v___x_3329_; uint8_t v_isShared_3330_; uint8_t v_isSharedCheck_3335_; 
v_id_3312_ = lean_ctor_get(v_s_3311_, 0);
v_type_3313_ = lean_ctor_get(v_s_3311_, 1);
v_u_3314_ = lean_ctor_get(v_s_3311_, 2);
v_ringInst_3315_ = lean_ctor_get(v_s_3311_, 3);
v_semiringInst_3316_ = lean_ctor_get(v_s_3311_, 4);
v_charInst_x3f_3317_ = lean_ctor_get(v_s_3311_, 5);
v_symbolicChar_3318_ = lean_ctor_get_uint8(v_s_3311_, sizeof(void*)*16);
v_addFn_x3f_3319_ = lean_ctor_get(v_s_3311_, 6);
v_mulFn_x3f_3320_ = lean_ctor_get(v_s_3311_, 7);
v_subFn_x3f_3321_ = lean_ctor_get(v_s_3311_, 8);
v_negFn_x3f_3322_ = lean_ctor_get(v_s_3311_, 9);
v_powFn_x3f_3323_ = lean_ctor_get(v_s_3311_, 10);
v_intCastFn_x3f_3324_ = lean_ctor_get(v_s_3311_, 11);
v_natSMulFn_x3f_3325_ = lean_ctor_get(v_s_3311_, 13);
v_intSMulFn_x3f_3326_ = lean_ctor_get(v_s_3311_, 14);
v_one_x3f_3327_ = lean_ctor_get(v_s_3311_, 15);
v_isSharedCheck_3335_ = !lean_is_exclusive(v_s_3311_);
if (v_isSharedCheck_3335_ == 0)
{
lean_object* v_unused_3336_; 
v_unused_3336_ = lean_ctor_get(v_s_3311_, 12);
lean_dec(v_unused_3336_);
v___x_3329_ = v_s_3311_;
v_isShared_3330_ = v_isSharedCheck_3335_;
goto v_resetjp_3328_;
}
else
{
lean_inc(v_one_x3f_3327_);
lean_inc(v_intSMulFn_x3f_3326_);
lean_inc(v_natSMulFn_x3f_3325_);
lean_inc(v_intCastFn_x3f_3324_);
lean_inc(v_powFn_x3f_3323_);
lean_inc(v_negFn_x3f_3322_);
lean_inc(v_subFn_x3f_3321_);
lean_inc(v_mulFn_x3f_3320_);
lean_inc(v_addFn_x3f_3319_);
lean_inc(v_charInst_x3f_3317_);
lean_inc(v_semiringInst_3316_);
lean_inc(v_ringInst_3315_);
lean_inc(v_u_3314_);
lean_inc(v_type_3313_);
lean_inc(v_id_3312_);
lean_dec(v_s_3311_);
v___x_3329_ = lean_box(0);
v_isShared_3330_ = v_isSharedCheck_3335_;
goto v_resetjp_3328_;
}
v_resetjp_3328_:
{
lean_object* v___x_3331_; lean_object* v___x_3333_; 
v___x_3331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3331_, 0, v_a_3310_);
if (v_isShared_3330_ == 0)
{
lean_ctor_set(v___x_3329_, 12, v___x_3331_);
v___x_3333_ = v___x_3329_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v_id_3312_);
lean_ctor_set(v_reuseFailAlloc_3334_, 1, v_type_3313_);
lean_ctor_set(v_reuseFailAlloc_3334_, 2, v_u_3314_);
lean_ctor_set(v_reuseFailAlloc_3334_, 3, v_ringInst_3315_);
lean_ctor_set(v_reuseFailAlloc_3334_, 4, v_semiringInst_3316_);
lean_ctor_set(v_reuseFailAlloc_3334_, 5, v_charInst_x3f_3317_);
lean_ctor_set(v_reuseFailAlloc_3334_, 6, v_addFn_x3f_3319_);
lean_ctor_set(v_reuseFailAlloc_3334_, 7, v_mulFn_x3f_3320_);
lean_ctor_set(v_reuseFailAlloc_3334_, 8, v_subFn_x3f_3321_);
lean_ctor_set(v_reuseFailAlloc_3334_, 9, v_negFn_x3f_3322_);
lean_ctor_set(v_reuseFailAlloc_3334_, 10, v_powFn_x3f_3323_);
lean_ctor_set(v_reuseFailAlloc_3334_, 11, v_intCastFn_x3f_3324_);
lean_ctor_set(v_reuseFailAlloc_3334_, 12, v___x_3331_);
lean_ctor_set(v_reuseFailAlloc_3334_, 13, v_natSMulFn_x3f_3325_);
lean_ctor_set(v_reuseFailAlloc_3334_, 14, v_intSMulFn_x3f_3326_);
lean_ctor_set(v_reuseFailAlloc_3334_, 15, v_one_x3f_3327_);
lean_ctor_set_uint8(v_reuseFailAlloc_3334_, sizeof(void*)*16, v_symbolicChar_3318_);
v___x_3333_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
return v___x_3333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(lean_object* v_u_3344_, lean_object* v_type_3345_, lean_object* v_semiringInst_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v_inst_x27_3358_; lean_object* v_inst_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v_instType_3375_; lean_object* v___x_3376_; 
v___x_3354_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0));
v___x_3355_ = lean_box(0);
v___x_3356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3356_, 0, v_u_3344_);
lean_ctor_set(v___x_3356_, 1, v___x_3355_);
lean_inc_ref_n(v___x_3356_, 2);
v___x_3357_ = l_Lean_mkConst(v___x_3354_, v___x_3356_);
lean_inc_ref_n(v_type_3345_, 2);
v_inst_x27_3358_ = l_Lean_mkAppB(v___x_3357_, v_type_3345_, v_semiringInst_3346_);
v___x_3373_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1));
v___x_3374_ = l_Lean_mkConst(v___x_3373_, v___x_3356_);
v_instType_3375_ = l_Lean_Expr_app___override(v___x_3374_, v_type_3345_);
v___x_3376_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3375_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
if (lean_obj_tag(v___x_3376_) == 0)
{
lean_object* v_a_3377_; 
v_a_3377_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_a_3377_);
lean_dec_ref_known(v___x_3376_, 1);
if (lean_obj_tag(v_a_3377_) == 0)
{
v_inst_3360_ = v_inst_x27_3358_;
v___y_3361_ = v___y_3347_;
v___y_3362_ = v___y_3348_;
v___y_3363_ = v___y_3349_;
v___y_3364_ = v___y_3350_;
v___y_3365_ = v___y_3351_;
v___y_3366_ = v___y_3352_;
goto v___jp_3359_;
}
else
{
lean_object* v_val_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v_val_3378_ = lean_ctor_get(v_a_3377_, 0);
lean_inc_n(v_val_3378_, 2);
lean_dec_ref_known(v_a_3377_, 1);
v___x_3379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3380_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3379_, v_val_3378_, v_inst_x27_3358_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
if (lean_obj_tag(v___x_3380_) == 0)
{
lean_dec_ref_known(v___x_3380_, 1);
v_inst_3360_ = v_val_3378_;
v___y_3361_ = v___y_3347_;
v___y_3362_ = v___y_3348_;
v___y_3363_ = v___y_3349_;
v___y_3364_ = v___y_3350_;
v___y_3365_ = v___y_3351_;
v___y_3366_ = v___y_3352_;
goto v___jp_3359_;
}
else
{
lean_object* v_a_3381_; lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3388_; 
lean_dec(v_val_3378_);
lean_dec_ref_known(v___x_3356_, 2);
lean_dec_ref(v_type_3345_);
v_a_3381_ = lean_ctor_get(v___x_3380_, 0);
v_isSharedCheck_3388_ = !lean_is_exclusive(v___x_3380_);
if (v_isSharedCheck_3388_ == 0)
{
v___x_3383_ = v___x_3380_;
v_isShared_3384_ = v_isSharedCheck_3388_;
goto v_resetjp_3382_;
}
else
{
lean_inc(v_a_3381_);
lean_dec(v___x_3380_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3388_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3386_; 
if (v_isShared_3384_ == 0)
{
v___x_3386_ = v___x_3383_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v_a_3381_);
v___x_3386_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
return v___x_3386_;
}
}
}
}
}
else
{
lean_object* v_a_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3396_; 
lean_dec_ref(v_inst_x27_3358_);
lean_dec_ref_known(v___x_3356_, 2);
lean_dec_ref(v_type_3345_);
v_a_3389_ = lean_ctor_get(v___x_3376_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3376_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3391_ = v___x_3376_;
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_a_3389_);
lean_dec(v___x_3376_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v___x_3394_; 
if (v_isShared_3392_ == 0)
{
v___x_3394_ = v___x_3391_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v_a_3389_);
v___x_3394_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
return v___x_3394_;
}
}
}
v___jp_3359_:
{
lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3367_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3368_ = l_Lean_mkConst(v___x_3367_, v___x_3356_);
v___x_3369_ = l_Lean_mkAppB(v___x_3368_, v_type_3345_, v_inst_3360_);
v___x_3370_ = l_Lean_Meta_Sym_canon(v___x_3369_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
if (lean_obj_tag(v___x_3370_) == 0)
{
lean_object* v_a_3371_; lean_object* v___x_3372_; 
v_a_3371_ = lean_ctor_get(v___x_3370_, 0);
lean_inc(v_a_3371_);
lean_dec_ref_known(v___x_3370_, 1);
v___x_3372_ = l_Lean_Meta_Sym_shareCommon(v_a_3371_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
return v___x_3372_;
}
else
{
return v___x_3370_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___boxed(lean_object* v_u_3397_, lean_object* v_type_3398_, lean_object* v_semiringInst_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_3397_, v_type_3398_, v_semiringInst_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_);
lean_dec(v___y_3405_);
lean_dec_ref(v___y_3404_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
lean_object* v___x_3420_; 
v___x_3420_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
if (lean_obj_tag(v___x_3420_) == 0)
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3453_; 
v_a_3421_ = lean_ctor_get(v___x_3420_, 0);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___x_3420_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3423_ = v___x_3420_;
v_isShared_3424_ = v_isSharedCheck_3453_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3420_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3453_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v_natCastFn_x3f_3425_; 
v_natCastFn_x3f_3425_ = lean_ctor_get(v_a_3421_, 12);
if (lean_obj_tag(v_natCastFn_x3f_3425_) == 1)
{
lean_object* v_val_3426_; lean_object* v___x_3428_; 
lean_inc_ref(v_natCastFn_x3f_3425_);
lean_dec(v_a_3421_);
v_val_3426_ = lean_ctor_get(v_natCastFn_x3f_3425_, 0);
lean_inc(v_val_3426_);
lean_dec_ref_known(v_natCastFn_x3f_3425_, 1);
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 0, v_val_3426_);
v___x_3428_ = v___x_3423_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v_val_3426_);
v___x_3428_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
return v___x_3428_;
}
}
else
{
lean_object* v_type_3430_; lean_object* v_u_3431_; lean_object* v_semiringInst_3432_; lean_object* v___x_3433_; 
lean_del_object(v___x_3423_);
v_type_3430_ = lean_ctor_get(v_a_3421_, 1);
lean_inc_ref(v_type_3430_);
v_u_3431_ = lean_ctor_get(v_a_3421_, 2);
lean_inc(v_u_3431_);
v_semiringInst_3432_ = lean_ctor_get(v_a_3421_, 4);
lean_inc_ref(v_semiringInst_3432_);
lean_dec(v_a_3421_);
v___x_3433_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_3431_, v_type_3430_, v_semiringInst_3432_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
if (lean_obj_tag(v___x_3433_) == 0)
{
lean_object* v_a_3434_; lean_object* v___f_3435_; lean_object* v___x_3436_; 
v_a_3434_ = lean_ctor_get(v___x_3433_, 0);
lean_inc_n(v_a_3434_, 2);
lean_dec_ref_known(v___x_3433_, 1);
v___f_3435_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___lam__0), 2, 1);
lean_closure_set(v___f_3435_, 0, v_a_3434_);
v___x_3436_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___redArg(v___f_3435_, v___y_3408_, v___y_3414_);
if (lean_obj_tag(v___x_3436_) == 0)
{
lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3443_; 
v_isSharedCheck_3443_ = !lean_is_exclusive(v___x_3436_);
if (v_isSharedCheck_3443_ == 0)
{
lean_object* v_unused_3444_; 
v_unused_3444_ = lean_ctor_get(v___x_3436_, 0);
lean_dec(v_unused_3444_);
v___x_3438_ = v___x_3436_;
v_isShared_3439_ = v_isSharedCheck_3443_;
goto v_resetjp_3437_;
}
else
{
lean_dec(v___x_3436_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3443_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3441_; 
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 0, v_a_3434_);
v___x_3441_ = v___x_3438_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v_a_3434_);
v___x_3441_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
return v___x_3441_;
}
}
}
else
{
lean_object* v_a_3445_; lean_object* v___x_3447_; uint8_t v_isShared_3448_; uint8_t v_isSharedCheck_3452_; 
lean_dec(v_a_3434_);
v_a_3445_ = lean_ctor_get(v___x_3436_, 0);
v_isSharedCheck_3452_ = !lean_is_exclusive(v___x_3436_);
if (v_isSharedCheck_3452_ == 0)
{
v___x_3447_ = v___x_3436_;
v_isShared_3448_ = v_isSharedCheck_3452_;
goto v_resetjp_3446_;
}
else
{
lean_inc(v_a_3445_);
lean_dec(v___x_3436_);
v___x_3447_ = lean_box(0);
v_isShared_3448_ = v_isSharedCheck_3452_;
goto v_resetjp_3446_;
}
v_resetjp_3446_:
{
lean_object* v___x_3450_; 
if (v_isShared_3448_ == 0)
{
v___x_3450_ = v___x_3447_;
goto v_reusejp_3449_;
}
else
{
lean_object* v_reuseFailAlloc_3451_; 
v_reuseFailAlloc_3451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3451_, 0, v_a_3445_);
v___x_3450_ = v_reuseFailAlloc_3451_;
goto v_reusejp_3449_;
}
v_reusejp_3449_:
{
return v___x_3450_;
}
}
}
}
else
{
return v___x_3433_;
}
}
}
}
else
{
lean_object* v_a_3454_; lean_object* v___x_3456_; uint8_t v_isShared_3457_; uint8_t v_isSharedCheck_3461_; 
v_a_3454_ = lean_ctor_get(v___x_3420_, 0);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3420_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3456_ = v___x_3420_;
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
else
{
lean_inc(v_a_3454_);
lean_dec(v___x_3420_);
v___x_3456_ = lean_box(0);
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
v_resetjp_3455_:
{
lean_object* v___x_3459_; 
if (v_isShared_3457_ == 0)
{
v___x_3459_ = v___x_3456_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_a_3454_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
return v___x_3459_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6___boxed(lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_){
_start:
{
lean_object* v_res_3474_; 
v_res_3474_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
lean_dec(v___y_3468_);
lean_dec_ref(v___y_3467_);
lean_dec(v___y_3466_);
lean_dec_ref(v___y_3465_);
lean_dec(v___y_3464_);
lean_dec(v___y_3463_);
lean_dec(v___y_3462_);
return v_res_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(lean_object* v_x_3475_, lean_object* v_x_3476_, lean_object* v_x_3477_, lean_object* v_x_3478_){
_start:
{
lean_object* v_ks_3479_; lean_object* v_vs_3480_; lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3506_; 
v_ks_3479_ = lean_ctor_get(v_x_3475_, 0);
v_vs_3480_ = lean_ctor_get(v_x_3475_, 1);
v_isSharedCheck_3506_ = !lean_is_exclusive(v_x_3475_);
if (v_isSharedCheck_3506_ == 0)
{
v___x_3482_ = v_x_3475_;
v_isShared_3483_ = v_isSharedCheck_3506_;
goto v_resetjp_3481_;
}
else
{
lean_inc(v_vs_3480_);
lean_inc(v_ks_3479_);
lean_dec(v_x_3475_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3506_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
lean_object* v___x_3484_; uint8_t v___x_3485_; 
v___x_3484_ = lean_array_get_size(v_ks_3479_);
v___x_3485_ = lean_nat_dec_lt(v_x_3476_, v___x_3484_);
if (v___x_3485_ == 0)
{
lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3489_; 
lean_dec(v_x_3476_);
v___x_3486_ = lean_array_push(v_ks_3479_, v_x_3477_);
v___x_3487_ = lean_array_push(v_vs_3480_, v_x_3478_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set(v___x_3482_, 1, v___x_3487_);
lean_ctor_set(v___x_3482_, 0, v___x_3486_);
v___x_3489_ = v___x_3482_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v___x_3486_);
lean_ctor_set(v_reuseFailAlloc_3490_, 1, v___x_3487_);
v___x_3489_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
return v___x_3489_;
}
}
else
{
lean_object* v_k_x27_3491_; size_t v___x_3492_; size_t v___x_3493_; uint8_t v___x_3494_; 
v_k_x27_3491_ = lean_array_fget_borrowed(v_ks_3479_, v_x_3476_);
v___x_3492_ = lean_ptr_addr(v_x_3477_);
v___x_3493_ = lean_ptr_addr(v_k_x27_3491_);
v___x_3494_ = lean_usize_dec_eq(v___x_3492_, v___x_3493_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3496_; 
if (v_isShared_3483_ == 0)
{
v___x_3496_ = v___x_3482_;
goto v_reusejp_3495_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v_ks_3479_);
lean_ctor_set(v_reuseFailAlloc_3500_, 1, v_vs_3480_);
v___x_3496_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3495_;
}
v_reusejp_3495_:
{
lean_object* v___x_3497_; lean_object* v___x_3498_; 
v___x_3497_ = lean_unsigned_to_nat(1u);
v___x_3498_ = lean_nat_add(v_x_3476_, v___x_3497_);
lean_dec(v_x_3476_);
v_x_3475_ = v___x_3496_;
v_x_3476_ = v___x_3498_;
goto _start;
}
}
else
{
lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3504_; 
v___x_3501_ = lean_array_fset(v_ks_3479_, v_x_3476_, v_x_3477_);
v___x_3502_ = lean_array_fset(v_vs_3480_, v_x_3476_, v_x_3478_);
lean_dec(v_x_3476_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set(v___x_3482_, 1, v___x_3502_);
lean_ctor_set(v___x_3482_, 0, v___x_3501_);
v___x_3504_ = v___x_3482_;
goto v_reusejp_3503_;
}
else
{
lean_object* v_reuseFailAlloc_3505_; 
v_reuseFailAlloc_3505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3505_, 0, v___x_3501_);
lean_ctor_set(v_reuseFailAlloc_3505_, 1, v___x_3502_);
v___x_3504_ = v_reuseFailAlloc_3505_;
goto v_reusejp_3503_;
}
v_reusejp_3503_:
{
return v___x_3504_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(lean_object* v_n_3507_, lean_object* v_k_3508_, lean_object* v_v_3509_){
_start:
{
lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3510_ = lean_unsigned_to_nat(0u);
v___x_3511_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(v_n_3507_, v___x_3510_, v_k_3508_, v_v_3509_);
return v___x_3511_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(lean_object* v_x_3512_, size_t v_x_3513_, size_t v_x_3514_, lean_object* v_x_3515_, lean_object* v_x_3516_){
_start:
{
if (lean_obj_tag(v_x_3512_) == 0)
{
lean_object* v_es_3517_; size_t v___x_3518_; size_t v___x_3519_; lean_object* v_j_3520_; lean_object* v___x_3521_; uint8_t v___x_3522_; 
v_es_3517_ = lean_ctor_get(v_x_3512_, 0);
v___x_3518_ = ((size_t)31ULL);
v___x_3519_ = lean_usize_land(v_x_3513_, v___x_3518_);
v_j_3520_ = lean_usize_to_nat(v___x_3519_);
v___x_3521_ = lean_array_get_size(v_es_3517_);
v___x_3522_ = lean_nat_dec_lt(v_j_3520_, v___x_3521_);
if (v___x_3522_ == 0)
{
lean_dec(v_j_3520_);
lean_dec(v_x_3516_);
lean_dec_ref(v_x_3515_);
return v_x_3512_;
}
else
{
lean_object* v___x_3524_; uint8_t v_isShared_3525_; uint8_t v_isSharedCheck_3563_; 
lean_inc_ref(v_es_3517_);
v_isSharedCheck_3563_ = !lean_is_exclusive(v_x_3512_);
if (v_isSharedCheck_3563_ == 0)
{
lean_object* v_unused_3564_; 
v_unused_3564_ = lean_ctor_get(v_x_3512_, 0);
lean_dec(v_unused_3564_);
v___x_3524_ = v_x_3512_;
v_isShared_3525_ = v_isSharedCheck_3563_;
goto v_resetjp_3523_;
}
else
{
lean_dec(v_x_3512_);
v___x_3524_ = lean_box(0);
v_isShared_3525_ = v_isSharedCheck_3563_;
goto v_resetjp_3523_;
}
v_resetjp_3523_:
{
lean_object* v_v_3526_; lean_object* v___x_3527_; lean_object* v_xs_x27_3528_; lean_object* v___y_3530_; 
v_v_3526_ = lean_array_fget(v_es_3517_, v_j_3520_);
v___x_3527_ = lean_box(0);
v_xs_x27_3528_ = lean_array_fset(v_es_3517_, v_j_3520_, v___x_3527_);
switch(lean_obj_tag(v_v_3526_))
{
case 0:
{
lean_object* v_key_3535_; lean_object* v_val_3536_; lean_object* v___x_3538_; uint8_t v_isShared_3539_; uint8_t v_isSharedCheck_3548_; 
v_key_3535_ = lean_ctor_get(v_v_3526_, 0);
v_val_3536_ = lean_ctor_get(v_v_3526_, 1);
v_isSharedCheck_3548_ = !lean_is_exclusive(v_v_3526_);
if (v_isSharedCheck_3548_ == 0)
{
v___x_3538_ = v_v_3526_;
v_isShared_3539_ = v_isSharedCheck_3548_;
goto v_resetjp_3537_;
}
else
{
lean_inc(v_val_3536_);
lean_inc(v_key_3535_);
lean_dec(v_v_3526_);
v___x_3538_ = lean_box(0);
v_isShared_3539_ = v_isSharedCheck_3548_;
goto v_resetjp_3537_;
}
v_resetjp_3537_:
{
size_t v___x_3540_; size_t v___x_3541_; uint8_t v___x_3542_; 
v___x_3540_ = lean_ptr_addr(v_x_3515_);
v___x_3541_ = lean_ptr_addr(v_key_3535_);
v___x_3542_ = lean_usize_dec_eq(v___x_3540_, v___x_3541_);
if (v___x_3542_ == 0)
{
lean_object* v___x_3543_; lean_object* v___x_3544_; 
lean_del_object(v___x_3538_);
v___x_3543_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3535_, v_val_3536_, v_x_3515_, v_x_3516_);
v___x_3544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3543_);
v___y_3530_ = v___x_3544_;
goto v___jp_3529_;
}
else
{
lean_object* v___x_3546_; 
lean_dec(v_val_3536_);
lean_dec(v_key_3535_);
if (v_isShared_3539_ == 0)
{
lean_ctor_set(v___x_3538_, 1, v_x_3516_);
lean_ctor_set(v___x_3538_, 0, v_x_3515_);
v___x_3546_ = v___x_3538_;
goto v_reusejp_3545_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v_x_3515_);
lean_ctor_set(v_reuseFailAlloc_3547_, 1, v_x_3516_);
v___x_3546_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3545_;
}
v_reusejp_3545_:
{
v___y_3530_ = v___x_3546_;
goto v___jp_3529_;
}
}
}
}
case 1:
{
lean_object* v_node_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3561_; 
v_node_3549_ = lean_ctor_get(v_v_3526_, 0);
v_isSharedCheck_3561_ = !lean_is_exclusive(v_v_3526_);
if (v_isSharedCheck_3561_ == 0)
{
v___x_3551_ = v_v_3526_;
v_isShared_3552_ = v_isSharedCheck_3561_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_node_3549_);
lean_dec(v_v_3526_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3561_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
size_t v___x_3553_; size_t v___x_3554_; size_t v___x_3555_; size_t v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3559_; 
v___x_3553_ = ((size_t)5ULL);
v___x_3554_ = lean_usize_shift_right(v_x_3513_, v___x_3553_);
v___x_3555_ = ((size_t)1ULL);
v___x_3556_ = lean_usize_add(v_x_3514_, v___x_3555_);
v___x_3557_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_node_3549_, v___x_3554_, v___x_3556_, v_x_3515_, v_x_3516_);
if (v_isShared_3552_ == 0)
{
lean_ctor_set(v___x_3551_, 0, v___x_3557_);
v___x_3559_ = v___x_3551_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v___x_3557_);
v___x_3559_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
v___y_3530_ = v___x_3559_;
goto v___jp_3529_;
}
}
}
default: 
{
lean_object* v___x_3562_; 
v___x_3562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3562_, 0, v_x_3515_);
lean_ctor_set(v___x_3562_, 1, v_x_3516_);
v___y_3530_ = v___x_3562_;
goto v___jp_3529_;
}
}
v___jp_3529_:
{
lean_object* v___x_3531_; lean_object* v___x_3533_; 
v___x_3531_ = lean_array_fset(v_xs_x27_3528_, v_j_3520_, v___y_3530_);
lean_dec(v_j_3520_);
if (v_isShared_3525_ == 0)
{
lean_ctor_set(v___x_3524_, 0, v___x_3531_);
v___x_3533_ = v___x_3524_;
goto v_reusejp_3532_;
}
else
{
lean_object* v_reuseFailAlloc_3534_; 
v_reuseFailAlloc_3534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3534_, 0, v___x_3531_);
v___x_3533_ = v_reuseFailAlloc_3534_;
goto v_reusejp_3532_;
}
v_reusejp_3532_:
{
return v___x_3533_;
}
}
}
}
}
else
{
lean_object* v_ks_3565_; lean_object* v_vs_3566_; lean_object* v___x_3568_; uint8_t v_isShared_3569_; uint8_t v_isSharedCheck_3584_; 
v_ks_3565_ = lean_ctor_get(v_x_3512_, 0);
v_vs_3566_ = lean_ctor_get(v_x_3512_, 1);
v_isSharedCheck_3584_ = !lean_is_exclusive(v_x_3512_);
if (v_isSharedCheck_3584_ == 0)
{
v___x_3568_ = v_x_3512_;
v_isShared_3569_ = v_isSharedCheck_3584_;
goto v_resetjp_3567_;
}
else
{
lean_inc(v_vs_3566_);
lean_inc(v_ks_3565_);
lean_dec(v_x_3512_);
v___x_3568_ = lean_box(0);
v_isShared_3569_ = v_isSharedCheck_3584_;
goto v_resetjp_3567_;
}
v_resetjp_3567_:
{
lean_object* v___x_3571_; 
if (v_isShared_3569_ == 0)
{
v___x_3571_ = v___x_3568_;
goto v_reusejp_3570_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v_ks_3565_);
lean_ctor_set(v_reuseFailAlloc_3583_, 1, v_vs_3566_);
v___x_3571_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3570_;
}
v_reusejp_3570_:
{
lean_object* v_newNode_3572_; size_t v___x_3573_; uint8_t v___x_3574_; 
v_newNode_3572_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(v___x_3571_, v_x_3515_, v_x_3516_);
v___x_3573_ = ((size_t)7ULL);
v___x_3574_ = lean_usize_dec_le(v___x_3573_, v_x_3514_);
if (v___x_3574_ == 0)
{
lean_object* v___x_3575_; lean_object* v___x_3576_; uint8_t v___x_3577_; 
v___x_3575_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3572_);
v___x_3576_ = lean_unsigned_to_nat(4u);
v___x_3577_ = lean_nat_dec_lt(v___x_3575_, v___x_3576_);
lean_dec(v___x_3575_);
if (v___x_3577_ == 0)
{
lean_object* v_ks_3578_; lean_object* v_vs_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; 
v_ks_3578_ = lean_ctor_get(v_newNode_3572_, 0);
lean_inc_ref(v_ks_3578_);
v_vs_3579_ = lean_ctor_get(v_newNode_3572_, 1);
lean_inc_ref(v_vs_3579_);
lean_dec_ref(v_newNode_3572_);
v___x_3580_ = lean_unsigned_to_nat(0u);
v___x_3581_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv_spec__0_spec__0___redArg___closed__0);
v___x_3582_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_x_3514_, v_ks_3578_, v_vs_3579_, v___x_3580_, v___x_3581_);
lean_dec_ref(v_vs_3579_);
lean_dec_ref(v_ks_3578_);
return v___x_3582_;
}
else
{
return v_newNode_3572_;
}
}
else
{
return v_newNode_3572_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(size_t v_depth_3585_, lean_object* v_keys_3586_, lean_object* v_vals_3587_, lean_object* v_i_3588_, lean_object* v_entries_3589_){
_start:
{
lean_object* v___x_3590_; uint8_t v___x_3591_; 
v___x_3590_ = lean_array_get_size(v_keys_3586_);
v___x_3591_ = lean_nat_dec_lt(v_i_3588_, v___x_3590_);
if (v___x_3591_ == 0)
{
lean_dec(v_i_3588_);
return v_entries_3589_;
}
else
{
lean_object* v_k_3592_; lean_object* v_v_3593_; size_t v___x_3594_; size_t v___x_3595_; size_t v___x_3596_; uint64_t v___x_3597_; size_t v_h_3598_; size_t v___x_3599_; lean_object* v___x_3600_; size_t v___x_3601_; size_t v___x_3602_; size_t v___x_3603_; size_t v_h_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; 
v_k_3592_ = lean_array_fget_borrowed(v_keys_3586_, v_i_3588_);
v_v_3593_ = lean_array_fget_borrowed(v_vals_3587_, v_i_3588_);
v___x_3594_ = lean_ptr_addr(v_k_3592_);
v___x_3595_ = ((size_t)3ULL);
v___x_3596_ = lean_usize_shift_right(v___x_3594_, v___x_3595_);
v___x_3597_ = lean_usize_to_uint64(v___x_3596_);
v_h_3598_ = lean_uint64_to_usize(v___x_3597_);
v___x_3599_ = ((size_t)5ULL);
v___x_3600_ = lean_unsigned_to_nat(1u);
v___x_3601_ = ((size_t)1ULL);
v___x_3602_ = lean_usize_sub(v_depth_3585_, v___x_3601_);
v___x_3603_ = lean_usize_mul(v___x_3599_, v___x_3602_);
v_h_3604_ = lean_usize_shift_right(v_h_3598_, v___x_3603_);
v___x_3605_ = lean_nat_add(v_i_3588_, v___x_3600_);
lean_dec(v_i_3588_);
lean_inc(v_v_3593_);
lean_inc(v_k_3592_);
v___x_3606_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_entries_3589_, v_h_3604_, v_depth_3585_, v_k_3592_, v_v_3593_);
v_i_3588_ = v___x_3605_;
v_entries_3589_ = v___x_3606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg___boxed(lean_object* v_depth_3608_, lean_object* v_keys_3609_, lean_object* v_vals_3610_, lean_object* v_i_3611_, lean_object* v_entries_3612_){
_start:
{
size_t v_depth_boxed_3613_; lean_object* v_res_3614_; 
v_depth_boxed_3613_ = lean_unbox_usize(v_depth_3608_);
lean_dec(v_depth_3608_);
v_res_3614_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_depth_boxed_3613_, v_keys_3609_, v_vals_3610_, v_i_3611_, v_entries_3612_);
lean_dec_ref(v_vals_3610_);
lean_dec_ref(v_keys_3609_);
return v_res_3614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_x_3615_, lean_object* v_x_3616_, lean_object* v_x_3617_, lean_object* v_x_3618_, lean_object* v_x_3619_){
_start:
{
size_t v_x_131788__boxed_3620_; size_t v_x_131789__boxed_3621_; lean_object* v_res_3622_; 
v_x_131788__boxed_3620_ = lean_unbox_usize(v_x_3616_);
lean_dec(v_x_3616_);
v_x_131789__boxed_3621_ = lean_unbox_usize(v_x_3617_);
lean_dec(v_x_3617_);
v_res_3622_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_3615_, v_x_131788__boxed_3620_, v_x_131789__boxed_3621_, v_x_3618_, v_x_3619_);
return v_res_3622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(lean_object* v_x_3623_, lean_object* v_x_3624_, lean_object* v_x_3625_){
_start:
{
size_t v___x_3626_; size_t v___x_3627_; size_t v___x_3628_; uint64_t v___x_3629_; size_t v___x_3630_; size_t v___x_3631_; lean_object* v___x_3632_; 
v___x_3626_ = lean_ptr_addr(v_x_3624_);
v___x_3627_ = ((size_t)3ULL);
v___x_3628_ = lean_usize_shift_right(v___x_3626_, v___x_3627_);
v___x_3629_ = lean_usize_to_uint64(v___x_3628_);
v___x_3630_ = lean_uint64_to_usize(v___x_3629_);
v___x_3631_ = ((size_t)1ULL);
v___x_3632_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_3623_, v___x_3630_, v___x_3631_, v_x_3624_, v_x_3625_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1(lean_object* v_e_3633_, lean_object* v_s_3634_){
_start:
{
lean_object* v_vars_3635_; lean_object* v_varMap_3636_; lean_object* v_denote_3637_; lean_object* v_natCastSet_3638_; lean_object* v_natCasts_3639_; uint8_t v_hasIntCast_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3649_; 
v_vars_3635_ = lean_ctor_get(v_s_3634_, 0);
v_varMap_3636_ = lean_ctor_get(v_s_3634_, 1);
v_denote_3637_ = lean_ctor_get(v_s_3634_, 2);
v_natCastSet_3638_ = lean_ctor_get(v_s_3634_, 3);
v_natCasts_3639_ = lean_ctor_get(v_s_3634_, 4);
v_hasIntCast_3640_ = lean_ctor_get_uint8(v_s_3634_, sizeof(void*)*5);
v_isSharedCheck_3649_ = !lean_is_exclusive(v_s_3634_);
if (v_isSharedCheck_3649_ == 0)
{
v___x_3642_ = v_s_3634_;
v_isShared_3643_ = v_isSharedCheck_3649_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_natCasts_3639_);
lean_inc(v_natCastSet_3638_);
lean_inc(v_denote_3637_);
lean_inc(v_varMap_3636_);
lean_inc(v_vars_3635_);
lean_dec(v_s_3634_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3649_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3647_; 
v___x_3644_ = lean_box(0);
v___x_3645_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_natCastSet_3638_, v_e_3633_, v___x_3644_);
if (v_isShared_3643_ == 0)
{
lean_ctor_set(v___x_3642_, 3, v___x_3645_);
v___x_3647_ = v___x_3642_;
goto v_reusejp_3646_;
}
else
{
lean_object* v_reuseFailAlloc_3648_; 
v_reuseFailAlloc_3648_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3648_, 0, v_vars_3635_);
lean_ctor_set(v_reuseFailAlloc_3648_, 1, v_varMap_3636_);
lean_ctor_set(v_reuseFailAlloc_3648_, 2, v_denote_3637_);
lean_ctor_set(v_reuseFailAlloc_3648_, 3, v___x_3645_);
lean_ctor_set(v_reuseFailAlloc_3648_, 4, v_natCasts_3639_);
lean_ctor_set_uint8(v_reuseFailAlloc_3648_, sizeof(void*)*5, v_hasIntCast_3640_);
v___x_3647_ = v_reuseFailAlloc_3648_;
goto v_reusejp_3646_;
}
v_reusejp_3646_:
{
return v___x_3647_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(lean_object* v_e_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_){
_start:
{
lean_object* v___f_3663_; lean_object* v___f_3664_; lean_object* v___x_3665_; 
lean_inc_ref_n(v_e_3650_, 3);
v___f_3663_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3663_, 0, v_e_3650_);
v___f_3664_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___lam__1), 2, 1);
lean_closure_set(v___f_3664_, 0, v_e_3650_);
v___x_3665_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3650_, v___y_3659_);
if (lean_obj_tag(v___x_3665_) == 0)
{
lean_object* v_a_3666_; lean_object* v___x_3668_; uint8_t v_isShared_3669_; uint8_t v_isSharedCheck_3849_; 
v_a_3666_ = lean_ctor_get(v___x_3665_, 0);
v_isSharedCheck_3849_ = !lean_is_exclusive(v___x_3665_);
if (v_isSharedCheck_3849_ == 0)
{
v___x_3668_ = v___x_3665_;
v_isShared_3669_ = v_isSharedCheck_3849_;
goto v_resetjp_3667_;
}
else
{
lean_inc(v_a_3666_);
lean_dec(v___x_3665_);
v___x_3668_ = lean_box(0);
v_isShared_3669_ = v_isSharedCheck_3849_;
goto v_resetjp_3667_;
}
v_resetjp_3667_:
{
lean_object* v___x_3675_; uint8_t v___x_3676_; 
v___x_3675_ = l_Lean_Expr_cleanupAnnotations(v_a_3666_);
lean_dec(v_a_3666_);
v___x_3676_ = l_Lean_Expr_isApp(v___x_3675_);
if (v___x_3676_ == 0)
{
lean_dec_ref(v___x_3675_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
goto v___jp_3670_;
}
else
{
lean_object* v___x_3677_; uint8_t v___x_3678_; 
v___x_3677_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3675_);
v___x_3678_ = l_Lean_Expr_isApp(v___x_3677_);
if (v___x_3678_ == 0)
{
lean_dec_ref(v___x_3677_);
lean_dec_ref(v___x_3675_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
goto v___jp_3670_;
}
else
{
lean_object* v___x_3679_; uint8_t v___x_3680_; 
v___x_3679_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3677_);
v___x_3680_ = l_Lean_Expr_isApp(v___x_3679_);
if (v___x_3680_ == 0)
{
lean_dec_ref(v___x_3679_);
lean_dec_ref(v___x_3677_);
lean_dec_ref(v___x_3675_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
goto v___jp_3670_;
}
else
{
lean_object* v_arg_3681_; lean_object* v_arg_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; uint8_t v___x_3685_; 
v_arg_3681_ = lean_ctor_get(v___x_3675_, 1);
lean_inc_ref(v_arg_3681_);
lean_dec_ref(v___x_3675_);
v_arg_3682_ = lean_ctor_get(v___x_3677_, 1);
lean_inc_ref(v_arg_3682_);
lean_dec_ref(v___x_3677_);
v___x_3683_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3679_);
lean_dec_ref(v___x_3679_);
v___x_3684_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3685_ = l_Lean_Expr_isConstOf(v___x_3683_, v___x_3684_);
if (v___x_3685_ == 0)
{
lean_object* v___x_3686_; uint8_t v___x_3687_; 
v___x_3686_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_3687_ = l_Lean_Expr_isConstOf(v___x_3683_, v___x_3686_);
lean_dec_ref(v___x_3683_);
if (v___x_3687_ == 0)
{
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v_arg_3681_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
goto v___jp_3670_;
}
else
{
uint8_t v___x_3688_; 
lean_del_object(v___x_3668_);
v___x_3688_ = l_Lean_Meta_Sym_isNatValue(v_arg_3681_);
lean_dec_ref(v_arg_3681_);
if (v___x_3688_ == 0)
{
lean_object* v___x_3689_; 
v___x_3689_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3651_, v___y_3652_, v___y_3660_);
if (lean_obj_tag(v___x_3689_) == 0)
{
lean_object* v_a_3690_; lean_object* v___x_3692_; uint8_t v_isShared_3693_; uint8_t v_isSharedCheck_3756_; 
v_a_3690_ = lean_ctor_get(v___x_3689_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3692_ = v___x_3689_;
v_isShared_3693_ = v_isSharedCheck_3756_;
goto v_resetjp_3691_;
}
else
{
lean_inc(v_a_3690_);
lean_dec(v___x_3689_);
v___x_3692_ = lean_box(0);
v_isShared_3693_ = v_isSharedCheck_3756_;
goto v_resetjp_3691_;
}
v_resetjp_3691_:
{
lean_object* v_natCastSet_3694_; uint8_t v___x_3695_; 
v_natCastSet_3694_ = lean_ctor_get(v_a_3690_, 3);
lean_inc_ref(v_natCastSet_3694_);
lean_dec(v_a_3690_);
v___x_3695_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_natCastSet_3694_, v_e_3650_);
lean_dec_ref(v_natCastSet_3694_);
if (v___x_3695_ == 0)
{
lean_object* v___x_3696_; 
lean_del_object(v___x_3692_);
v___x_3696_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6(v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3696_) == 0)
{
lean_object* v_a_3697_; lean_object* v___x_3699_; uint8_t v_isShared_3700_; uint8_t v_isSharedCheck_3743_; 
v_a_3697_ = lean_ctor_get(v___x_3696_, 0);
v_isSharedCheck_3743_ = !lean_is_exclusive(v___x_3696_);
if (v_isSharedCheck_3743_ == 0)
{
v___x_3699_ = v___x_3696_;
v_isShared_3700_ = v_isSharedCheck_3743_;
goto v_resetjp_3698_;
}
else
{
lean_inc(v_a_3697_);
lean_dec(v___x_3696_);
v___x_3699_ = lean_box(0);
v_isShared_3700_ = v_isSharedCheck_3743_;
goto v_resetjp_3698_;
}
v_resetjp_3698_:
{
lean_object* v___x_3701_; size_t v___x_3702_; size_t v___x_3703_; uint8_t v___x_3704_; 
v___x_3701_ = l_Lean_Expr_appArg_x21(v_a_3697_);
lean_dec(v_a_3697_);
v___x_3702_ = lean_ptr_addr(v___x_3701_);
lean_dec_ref(v___x_3701_);
v___x_3703_ = lean_ptr_addr(v_arg_3682_);
lean_dec_ref(v_arg_3682_);
v___x_3704_ = lean_usize_dec_eq(v___x_3702_, v___x_3703_);
if (v___x_3704_ == 0)
{
lean_object* v___x_3705_; lean_object* v___x_3707_; 
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v___x_3705_ = lean_box(0);
if (v_isShared_3700_ == 0)
{
lean_ctor_set(v___x_3699_, 0, v___x_3705_);
v___x_3707_ = v___x_3699_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v___x_3705_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return v___x_3707_;
}
}
else
{
lean_object* v___x_3709_; 
lean_del_object(v___x_3699_);
v___x_3709_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3664_, v___y_3651_, v___y_3652_);
if (lean_obj_tag(v___x_3709_) == 0)
{
lean_object* v___x_3710_; 
lean_dec_ref_known(v___x_3709_, 1);
v___x_3710_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3651_, v___y_3652_, v___y_3660_);
if (lean_obj_tag(v___x_3710_) == 0)
{
lean_object* v_a_3711_; uint8_t v_hasIntCast_3712_; 
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
lean_inc(v_a_3711_);
lean_dec_ref_known(v___x_3710_, 1);
v_hasIntCast_3712_ = lean_ctor_get_uint8(v_a_3711_, sizeof(void*)*5);
lean_dec(v_a_3711_);
if (v_hasIntCast_3712_ == 0)
{
lean_object* v___x_3713_; 
lean_dec_ref(v_e_3650_);
v___x_3713_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3663_, v___y_3651_, v___y_3652_);
return v___x_3713_;
}
else
{
lean_object* v___x_3714_; 
lean_dec_ref(v___f_3663_);
v___x_3714_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3714_) == 0)
{
lean_object* v_a_3715_; lean_object* v___x_3716_; 
v_a_3715_ = lean_ctor_get(v___x_3714_, 0);
lean_inc(v_a_3715_);
lean_dec_ref_known(v___x_3714_, 1);
v___x_3716_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3716_) == 0)
{
lean_object* v_a_3717_; lean_object* v___x_3718_; 
v_a_3717_ = lean_ctor_get(v___x_3716_, 0);
lean_inc(v_a_3717_);
lean_dec_ref_known(v___x_3716_, 1);
v___x_3718_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_a_3715_, v_a_3717_, v_e_3650_, v___y_3652_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
return v___x_3718_;
}
else
{
lean_object* v_a_3719_; lean_object* v___x_3721_; uint8_t v_isShared_3722_; uint8_t v_isSharedCheck_3726_; 
lean_dec(v_a_3715_);
lean_dec_ref(v_e_3650_);
v_a_3719_ = lean_ctor_get(v___x_3716_, 0);
v_isSharedCheck_3726_ = !lean_is_exclusive(v___x_3716_);
if (v_isSharedCheck_3726_ == 0)
{
v___x_3721_ = v___x_3716_;
v_isShared_3722_ = v_isSharedCheck_3726_;
goto v_resetjp_3720_;
}
else
{
lean_inc(v_a_3719_);
lean_dec(v___x_3716_);
v___x_3721_ = lean_box(0);
v_isShared_3722_ = v_isSharedCheck_3726_;
goto v_resetjp_3720_;
}
v_resetjp_3720_:
{
lean_object* v___x_3724_; 
if (v_isShared_3722_ == 0)
{
v___x_3724_ = v___x_3721_;
goto v_reusejp_3723_;
}
else
{
lean_object* v_reuseFailAlloc_3725_; 
v_reuseFailAlloc_3725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3725_, 0, v_a_3719_);
v___x_3724_ = v_reuseFailAlloc_3725_;
goto v_reusejp_3723_;
}
v_reusejp_3723_:
{
return v___x_3724_;
}
}
}
}
else
{
lean_object* v_a_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3734_; 
lean_dec_ref(v_e_3650_);
v_a_3727_ = lean_ctor_get(v___x_3714_, 0);
v_isSharedCheck_3734_ = !lean_is_exclusive(v___x_3714_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3729_ = v___x_3714_;
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
else
{
lean_inc(v_a_3727_);
lean_dec(v___x_3714_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v___x_3732_; 
if (v_isShared_3730_ == 0)
{
v___x_3732_ = v___x_3729_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_a_3727_);
v___x_3732_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
return v___x_3732_;
}
}
}
}
}
else
{
lean_object* v_a_3735_; lean_object* v___x_3737_; uint8_t v_isShared_3738_; uint8_t v_isSharedCheck_3742_; 
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v_a_3735_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3742_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3742_ == 0)
{
v___x_3737_ = v___x_3710_;
v_isShared_3738_ = v_isSharedCheck_3742_;
goto v_resetjp_3736_;
}
else
{
lean_inc(v_a_3735_);
lean_dec(v___x_3710_);
v___x_3737_ = lean_box(0);
v_isShared_3738_ = v_isSharedCheck_3742_;
goto v_resetjp_3736_;
}
v_resetjp_3736_:
{
lean_object* v___x_3740_; 
if (v_isShared_3738_ == 0)
{
v___x_3740_ = v___x_3737_;
goto v_reusejp_3739_;
}
else
{
lean_object* v_reuseFailAlloc_3741_; 
v_reuseFailAlloc_3741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3741_, 0, v_a_3735_);
v___x_3740_ = v_reuseFailAlloc_3741_;
goto v_reusejp_3739_;
}
v_reusejp_3739_:
{
return v___x_3740_;
}
}
}
}
else
{
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
return v___x_3709_;
}
}
}
}
else
{
lean_object* v_a_3744_; lean_object* v___x_3746_; uint8_t v_isShared_3747_; uint8_t v_isSharedCheck_3751_; 
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v_a_3744_ = lean_ctor_get(v___x_3696_, 0);
v_isSharedCheck_3751_ = !lean_is_exclusive(v___x_3696_);
if (v_isSharedCheck_3751_ == 0)
{
v___x_3746_ = v___x_3696_;
v_isShared_3747_ = v_isSharedCheck_3751_;
goto v_resetjp_3745_;
}
else
{
lean_inc(v_a_3744_);
lean_dec(v___x_3696_);
v___x_3746_ = lean_box(0);
v_isShared_3747_ = v_isSharedCheck_3751_;
goto v_resetjp_3745_;
}
v_resetjp_3745_:
{
lean_object* v___x_3749_; 
if (v_isShared_3747_ == 0)
{
v___x_3749_ = v___x_3746_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v_a_3744_);
v___x_3749_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
return v___x_3749_;
}
}
}
}
else
{
lean_object* v___x_3752_; lean_object* v___x_3754_; 
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v___x_3752_ = lean_box(0);
if (v_isShared_3693_ == 0)
{
lean_ctor_set(v___x_3692_, 0, v___x_3752_);
v___x_3754_ = v___x_3692_;
goto v_reusejp_3753_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v___x_3752_);
v___x_3754_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3753_;
}
v_reusejp_3753_:
{
return v___x_3754_;
}
}
}
}
else
{
lean_object* v_a_3757_; lean_object* v___x_3759_; uint8_t v_isShared_3760_; uint8_t v_isSharedCheck_3764_; 
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v_a_3757_ = lean_ctor_get(v___x_3689_, 0);
v_isSharedCheck_3764_ = !lean_is_exclusive(v___x_3689_);
if (v_isSharedCheck_3764_ == 0)
{
v___x_3759_ = v___x_3689_;
v_isShared_3760_ = v_isSharedCheck_3764_;
goto v_resetjp_3758_;
}
else
{
lean_inc(v_a_3757_);
lean_dec(v___x_3689_);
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
lean_object* v___x_3765_; lean_object* v___x_3766_; 
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v___x_3765_ = lean_box(0);
v___x_3766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3765_);
return v___x_3766_;
}
}
}
else
{
lean_object* v___x_3767_; lean_object* v___f_3768_; lean_object* v___x_3769_; 
lean_dec_ref(v___x_3683_);
lean_del_object(v___x_3668_);
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v___x_3767_ = lean_box(v___x_3685_);
v___f_3768_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_3768_, 0, v___x_3767_);
v___x_3769_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3651_, v___y_3652_, v___y_3660_);
if (lean_obj_tag(v___x_3769_) == 0)
{
lean_object* v_a_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3840_; 
v_a_3770_ = lean_ctor_get(v___x_3769_, 0);
v_isSharedCheck_3840_ = !lean_is_exclusive(v___x_3769_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3772_ = v___x_3769_;
v_isShared_3773_ = v_isSharedCheck_3840_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_a_3770_);
lean_dec(v___x_3769_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3840_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
uint8_t v_hasIntCast_3774_; 
v_hasIntCast_3774_ = lean_ctor_get_uint8(v_a_3770_, sizeof(void*)*5);
lean_dec(v_a_3770_);
if (v_hasIntCast_3774_ == 0)
{
lean_object* v___x_3775_; 
v___x_3775_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_3681_);
lean_dec_ref(v_arg_3681_);
if (lean_obj_tag(v___x_3775_) == 0)
{
lean_object* v___x_3776_; 
lean_del_object(v___x_3772_);
v___x_3776_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3776_) == 0)
{
lean_object* v_a_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3823_; 
v_a_3777_ = lean_ctor_get(v___x_3776_, 0);
v_isSharedCheck_3823_ = !lean_is_exclusive(v___x_3776_);
if (v_isSharedCheck_3823_ == 0)
{
v___x_3779_ = v___x_3776_;
v_isShared_3780_ = v_isSharedCheck_3823_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_a_3777_);
lean_dec(v___x_3776_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3823_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v___x_3781_; size_t v___x_3782_; size_t v___x_3783_; uint8_t v___x_3784_; 
v___x_3781_ = l_Lean_Expr_appArg_x21(v_a_3777_);
lean_dec(v_a_3777_);
v___x_3782_ = lean_ptr_addr(v___x_3781_);
lean_dec_ref(v___x_3781_);
v___x_3783_ = lean_ptr_addr(v_arg_3682_);
lean_dec_ref(v_arg_3682_);
v___x_3784_ = lean_usize_dec_eq(v___x_3782_, v___x_3783_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; lean_object* v___x_3787_; 
lean_dec_ref(v___f_3768_);
v___x_3785_ = lean_box(0);
if (v_isShared_3780_ == 0)
{
lean_ctor_set(v___x_3779_, 0, v___x_3785_);
v___x_3787_ = v___x_3779_;
goto v_reusejp_3786_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v___x_3785_);
v___x_3787_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3786_;
}
v_reusejp_3786_:
{
return v___x_3787_;
}
}
else
{
lean_object* v___x_3789_; 
lean_del_object(v___x_3779_);
v___x_3789_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___redArg(v___y_3651_, v___y_3652_, v___y_3660_);
if (lean_obj_tag(v___x_3789_) == 0)
{
lean_object* v_a_3790_; lean_object* v_natCasts_3791_; lean_object* v___x_3792_; 
v_a_3790_ = lean_ctor_get(v___x_3789_, 0);
lean_inc(v_a_3790_);
lean_dec_ref_known(v___x_3789_, 1);
v_natCasts_3791_ = lean_ctor_get(v_a_3790_, 4);
lean_inc_ref(v_natCasts_3791_);
lean_dec(v_a_3790_);
v___x_3792_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___f_3768_, v___y_3651_, v___y_3652_);
if (lean_obj_tag(v___x_3792_) == 0)
{
lean_object* v___x_3793_; 
lean_dec_ref_known(v___x_3792_, 1);
v___x_3793_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing(v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3793_) == 0)
{
lean_object* v_a_3794_; lean_object* v___x_3795_; 
v_a_3794_ = lean_ctor_get(v___x_3793_, 0);
lean_inc(v_a_3794_);
lean_dec_ref_known(v___x_3793_, 1);
v___x_3795_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7(v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3795_) == 0)
{
lean_object* v_a_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; 
v_a_3796_ = lean_ctor_get(v___x_3795_, 0);
lean_inc(v_a_3796_);
lean_dec_ref_known(v___x_3795_, 1);
v___x_3797_ = lean_unsigned_to_nat(0u);
v___x_3798_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8(v_a_3794_, v_a_3796_, v_natCasts_3791_, v___x_3797_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
return v___x_3798_;
}
else
{
lean_object* v_a_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3806_; 
lean_dec(v_a_3794_);
lean_dec_ref(v_natCasts_3791_);
v_a_3799_ = lean_ctor_get(v___x_3795_, 0);
v_isSharedCheck_3806_ = !lean_is_exclusive(v___x_3795_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3801_ = v___x_3795_;
v_isShared_3802_ = v_isSharedCheck_3806_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_a_3799_);
lean_dec(v___x_3795_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3806_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3804_; 
if (v_isShared_3802_ == 0)
{
v___x_3804_ = v___x_3801_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v_a_3799_);
v___x_3804_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
return v___x_3804_;
}
}
}
}
else
{
lean_object* v_a_3807_; lean_object* v___x_3809_; uint8_t v_isShared_3810_; uint8_t v_isSharedCheck_3814_; 
lean_dec_ref(v_natCasts_3791_);
v_a_3807_ = lean_ctor_get(v___x_3793_, 0);
v_isSharedCheck_3814_ = !lean_is_exclusive(v___x_3793_);
if (v_isSharedCheck_3814_ == 0)
{
v___x_3809_ = v___x_3793_;
v_isShared_3810_ = v_isSharedCheck_3814_;
goto v_resetjp_3808_;
}
else
{
lean_inc(v_a_3807_);
lean_dec(v___x_3793_);
v___x_3809_ = lean_box(0);
v_isShared_3810_ = v_isSharedCheck_3814_;
goto v_resetjp_3808_;
}
v_resetjp_3808_:
{
lean_object* v___x_3812_; 
if (v_isShared_3810_ == 0)
{
v___x_3812_ = v___x_3809_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v_a_3807_);
v___x_3812_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
return v___x_3812_;
}
}
}
}
else
{
lean_dec_ref(v_natCasts_3791_);
return v___x_3792_;
}
}
else
{
lean_object* v_a_3815_; lean_object* v___x_3817_; uint8_t v_isShared_3818_; uint8_t v_isSharedCheck_3822_; 
lean_dec_ref(v___f_3768_);
v_a_3815_ = lean_ctor_get(v___x_3789_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v___x_3789_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3817_ = v___x_3789_;
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
else
{
lean_inc(v_a_3815_);
lean_dec(v___x_3789_);
v___x_3817_ = lean_box(0);
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
v_resetjp_3816_:
{
lean_object* v___x_3820_; 
if (v_isShared_3818_ == 0)
{
v___x_3820_ = v___x_3817_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v_a_3815_);
v___x_3820_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
return v___x_3820_;
}
}
}
}
}
}
else
{
lean_object* v_a_3824_; lean_object* v___x_3826_; uint8_t v_isShared_3827_; uint8_t v_isSharedCheck_3831_; 
lean_dec_ref(v___f_3768_);
lean_dec_ref(v_arg_3682_);
v_a_3824_ = lean_ctor_get(v___x_3776_, 0);
v_isSharedCheck_3831_ = !lean_is_exclusive(v___x_3776_);
if (v_isSharedCheck_3831_ == 0)
{
v___x_3826_ = v___x_3776_;
v_isShared_3827_ = v_isSharedCheck_3831_;
goto v_resetjp_3825_;
}
else
{
lean_inc(v_a_3824_);
lean_dec(v___x_3776_);
v___x_3826_ = lean_box(0);
v_isShared_3827_ = v_isSharedCheck_3831_;
goto v_resetjp_3825_;
}
v_resetjp_3825_:
{
lean_object* v___x_3829_; 
if (v_isShared_3827_ == 0)
{
v___x_3829_ = v___x_3826_;
goto v_reusejp_3828_;
}
else
{
lean_object* v_reuseFailAlloc_3830_; 
v_reuseFailAlloc_3830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3830_, 0, v_a_3824_);
v___x_3829_ = v_reuseFailAlloc_3830_;
goto v_reusejp_3828_;
}
v_reusejp_3828_:
{
return v___x_3829_;
}
}
}
}
else
{
lean_object* v___x_3832_; lean_object* v___x_3834_; 
lean_dec_ref_known(v___x_3775_, 1);
lean_dec_ref(v___f_3768_);
lean_dec_ref(v_arg_3682_);
v___x_3832_ = lean_box(0);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 0, v___x_3832_);
v___x_3834_ = v___x_3772_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v___x_3832_);
v___x_3834_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
return v___x_3834_;
}
}
}
else
{
lean_object* v___x_3836_; lean_object* v___x_3838_; 
lean_dec_ref(v___f_3768_);
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v_arg_3681_);
v___x_3836_ = lean_box(0);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 0, v___x_3836_);
v___x_3838_ = v___x_3772_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v___x_3836_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
return v___x_3838_;
}
}
}
}
else
{
lean_object* v_a_3841_; lean_object* v___x_3843_; uint8_t v_isShared_3844_; uint8_t v_isSharedCheck_3848_; 
lean_dec_ref(v___f_3768_);
lean_dec_ref(v_arg_3682_);
lean_dec_ref(v_arg_3681_);
v_a_3841_ = lean_ctor_get(v___x_3769_, 0);
v_isSharedCheck_3848_ = !lean_is_exclusive(v___x_3769_);
if (v_isSharedCheck_3848_ == 0)
{
v___x_3843_ = v___x_3769_;
v_isShared_3844_ = v_isSharedCheck_3848_;
goto v_resetjp_3842_;
}
else
{
lean_inc(v_a_3841_);
lean_dec(v___x_3769_);
v___x_3843_ = lean_box(0);
v_isShared_3844_ = v_isSharedCheck_3848_;
goto v_resetjp_3842_;
}
v_resetjp_3842_:
{
lean_object* v___x_3846_; 
if (v_isShared_3844_ == 0)
{
v___x_3846_ = v___x_3843_;
goto v_reusejp_3845_;
}
else
{
lean_object* v_reuseFailAlloc_3847_; 
v_reuseFailAlloc_3847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3847_, 0, v_a_3841_);
v___x_3846_ = v_reuseFailAlloc_3847_;
goto v_reusejp_3845_;
}
v_reusejp_3845_:
{
return v___x_3846_;
}
}
}
}
}
}
}
v___jp_3670_:
{
lean_object* v___x_3671_; lean_object* v___x_3673_; 
v___x_3671_ = lean_box(0);
if (v_isShared_3669_ == 0)
{
lean_ctor_set(v___x_3668_, 0, v___x_3671_);
v___x_3673_ = v___x_3668_;
goto v_reusejp_3672_;
}
else
{
lean_object* v_reuseFailAlloc_3674_; 
v_reuseFailAlloc_3674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3674_, 0, v___x_3671_);
v___x_3673_ = v_reuseFailAlloc_3674_;
goto v_reusejp_3672_;
}
v_reusejp_3672_:
{
return v___x_3673_;
}
}
}
}
else
{
lean_object* v_a_3850_; lean_object* v___x_3852_; uint8_t v_isShared_3853_; uint8_t v_isSharedCheck_3857_; 
lean_dec_ref(v___f_3664_);
lean_dec_ref(v___f_3663_);
lean_dec_ref(v_e_3650_);
v_a_3850_ = lean_ctor_get(v___x_3665_, 0);
v_isSharedCheck_3857_ = !lean_is_exclusive(v___x_3665_);
if (v_isSharedCheck_3857_ == 0)
{
v___x_3852_ = v___x_3665_;
v_isShared_3853_ = v_isSharedCheck_3857_;
goto v_resetjp_3851_;
}
else
{
lean_inc(v_a_3850_);
lean_dec(v___x_3665_);
v___x_3852_ = lean_box(0);
v_isShared_3853_ = v_isSharedCheck_3857_;
goto v_resetjp_3851_;
}
v_resetjp_3851_:
{
lean_object* v___x_3855_; 
if (v_isShared_3853_ == 0)
{
v___x_3855_ = v___x_3852_;
goto v_reusejp_3854_;
}
else
{
lean_object* v_reuseFailAlloc_3856_; 
v_reuseFailAlloc_3856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3856_, 0, v_a_3850_);
v___x_3855_ = v_reuseFailAlloc_3856_;
goto v_reusejp_3854_;
}
v_reusejp_3854_:
{
return v___x_3855_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1___boxed(lean_object* v_e_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_){
_start:
{
lean_object* v_res_3871_; 
v_res_3871_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(v_e_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_);
lean_dec(v___y_3869_);
lean_dec_ref(v___y_3868_);
lean_dec(v___y_3867_);
lean_dec_ref(v___y_3866_);
lean_dec(v___y_3865_);
lean_dec_ref(v___y_3864_);
lean_dec(v___y_3863_);
lean_dec_ref(v___y_3862_);
lean_dec(v___y_3861_);
lean_dec(v___y_3860_);
lean_dec(v___y_3859_);
return v_res_3871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0(lean_object* v_a_3872_, lean_object* v_s_3873_){
_start:
{
lean_object* v_toRing_3874_; lean_object* v_invFn_x3f_3875_; lean_object* v_divFn_x3f_3876_; lean_object* v_zpowFn_x3f_3877_; lean_object* v_semiringId_x3f_3878_; lean_object* v_commSemiringInst_3879_; lean_object* v_commRingInst_3880_; lean_object* v_noZeroDivInst_x3f_3881_; lean_object* v_fieldInst_x3f_3882_; lean_object* v_powIdentityInst_x3f_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3915_; 
v_toRing_3874_ = lean_ctor_get(v_s_3873_, 0);
v_invFn_x3f_3875_ = lean_ctor_get(v_s_3873_, 1);
v_divFn_x3f_3876_ = lean_ctor_get(v_s_3873_, 2);
v_zpowFn_x3f_3877_ = lean_ctor_get(v_s_3873_, 3);
v_semiringId_x3f_3878_ = lean_ctor_get(v_s_3873_, 4);
v_commSemiringInst_3879_ = lean_ctor_get(v_s_3873_, 5);
v_commRingInst_3880_ = lean_ctor_get(v_s_3873_, 6);
v_noZeroDivInst_x3f_3881_ = lean_ctor_get(v_s_3873_, 7);
v_fieldInst_x3f_3882_ = lean_ctor_get(v_s_3873_, 8);
v_powIdentityInst_x3f_3883_ = lean_ctor_get(v_s_3873_, 9);
v_isSharedCheck_3915_ = !lean_is_exclusive(v_s_3873_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3885_ = v_s_3873_;
v_isShared_3886_ = v_isSharedCheck_3915_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_powIdentityInst_x3f_3883_);
lean_inc(v_fieldInst_x3f_3882_);
lean_inc(v_noZeroDivInst_x3f_3881_);
lean_inc(v_commRingInst_3880_);
lean_inc(v_commSemiringInst_3879_);
lean_inc(v_semiringId_x3f_3878_);
lean_inc(v_zpowFn_x3f_3877_);
lean_inc(v_divFn_x3f_3876_);
lean_inc(v_invFn_x3f_3875_);
lean_inc(v_toRing_3874_);
lean_dec(v_s_3873_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3915_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v_id_3887_; lean_object* v_type_3888_; lean_object* v_u_3889_; lean_object* v_ringInst_3890_; lean_object* v_semiringInst_3891_; lean_object* v_charInst_x3f_3892_; uint8_t v_symbolicChar_3893_; lean_object* v_addFn_x3f_3894_; lean_object* v_mulFn_x3f_3895_; lean_object* v_subFn_x3f_3896_; lean_object* v_negFn_x3f_3897_; lean_object* v_powFn_x3f_3898_; lean_object* v_natCastFn_x3f_3899_; lean_object* v_natSMulFn_x3f_3900_; lean_object* v_intSMulFn_x3f_3901_; lean_object* v_one_x3f_3902_; lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3913_; 
v_id_3887_ = lean_ctor_get(v_toRing_3874_, 0);
v_type_3888_ = lean_ctor_get(v_toRing_3874_, 1);
v_u_3889_ = lean_ctor_get(v_toRing_3874_, 2);
v_ringInst_3890_ = lean_ctor_get(v_toRing_3874_, 3);
v_semiringInst_3891_ = lean_ctor_get(v_toRing_3874_, 4);
v_charInst_x3f_3892_ = lean_ctor_get(v_toRing_3874_, 5);
v_symbolicChar_3893_ = lean_ctor_get_uint8(v_toRing_3874_, sizeof(void*)*16);
v_addFn_x3f_3894_ = lean_ctor_get(v_toRing_3874_, 6);
v_mulFn_x3f_3895_ = lean_ctor_get(v_toRing_3874_, 7);
v_subFn_x3f_3896_ = lean_ctor_get(v_toRing_3874_, 8);
v_negFn_x3f_3897_ = lean_ctor_get(v_toRing_3874_, 9);
v_powFn_x3f_3898_ = lean_ctor_get(v_toRing_3874_, 10);
v_natCastFn_x3f_3899_ = lean_ctor_get(v_toRing_3874_, 12);
v_natSMulFn_x3f_3900_ = lean_ctor_get(v_toRing_3874_, 13);
v_intSMulFn_x3f_3901_ = lean_ctor_get(v_toRing_3874_, 14);
v_one_x3f_3902_ = lean_ctor_get(v_toRing_3874_, 15);
v_isSharedCheck_3913_ = !lean_is_exclusive(v_toRing_3874_);
if (v_isSharedCheck_3913_ == 0)
{
lean_object* v_unused_3914_; 
v_unused_3914_ = lean_ctor_get(v_toRing_3874_, 11);
lean_dec(v_unused_3914_);
v___x_3904_ = v_toRing_3874_;
v_isShared_3905_ = v_isSharedCheck_3913_;
goto v_resetjp_3903_;
}
else
{
lean_inc(v_one_x3f_3902_);
lean_inc(v_intSMulFn_x3f_3901_);
lean_inc(v_natSMulFn_x3f_3900_);
lean_inc(v_natCastFn_x3f_3899_);
lean_inc(v_powFn_x3f_3898_);
lean_inc(v_negFn_x3f_3897_);
lean_inc(v_subFn_x3f_3896_);
lean_inc(v_mulFn_x3f_3895_);
lean_inc(v_addFn_x3f_3894_);
lean_inc(v_charInst_x3f_3892_);
lean_inc(v_semiringInst_3891_);
lean_inc(v_ringInst_3890_);
lean_inc(v_u_3889_);
lean_inc(v_type_3888_);
lean_inc(v_id_3887_);
lean_dec(v_toRing_3874_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3913_;
goto v_resetjp_3903_;
}
v_resetjp_3903_:
{
lean_object* v___x_3906_; lean_object* v___x_3908_; 
v___x_3906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3906_, 0, v_a_3872_);
if (v_isShared_3905_ == 0)
{
lean_ctor_set(v___x_3904_, 11, v___x_3906_);
v___x_3908_ = v___x_3904_;
goto v_reusejp_3907_;
}
else
{
lean_object* v_reuseFailAlloc_3912_; 
v_reuseFailAlloc_3912_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_3912_, 0, v_id_3887_);
lean_ctor_set(v_reuseFailAlloc_3912_, 1, v_type_3888_);
lean_ctor_set(v_reuseFailAlloc_3912_, 2, v_u_3889_);
lean_ctor_set(v_reuseFailAlloc_3912_, 3, v_ringInst_3890_);
lean_ctor_set(v_reuseFailAlloc_3912_, 4, v_semiringInst_3891_);
lean_ctor_set(v_reuseFailAlloc_3912_, 5, v_charInst_x3f_3892_);
lean_ctor_set(v_reuseFailAlloc_3912_, 6, v_addFn_x3f_3894_);
lean_ctor_set(v_reuseFailAlloc_3912_, 7, v_mulFn_x3f_3895_);
lean_ctor_set(v_reuseFailAlloc_3912_, 8, v_subFn_x3f_3896_);
lean_ctor_set(v_reuseFailAlloc_3912_, 9, v_negFn_x3f_3897_);
lean_ctor_set(v_reuseFailAlloc_3912_, 10, v_powFn_x3f_3898_);
lean_ctor_set(v_reuseFailAlloc_3912_, 11, v___x_3906_);
lean_ctor_set(v_reuseFailAlloc_3912_, 12, v_natCastFn_x3f_3899_);
lean_ctor_set(v_reuseFailAlloc_3912_, 13, v_natSMulFn_x3f_3900_);
lean_ctor_set(v_reuseFailAlloc_3912_, 14, v_intSMulFn_x3f_3901_);
lean_ctor_set(v_reuseFailAlloc_3912_, 15, v_one_x3f_3902_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*16, v_symbolicChar_3893_);
v___x_3908_ = v_reuseFailAlloc_3912_;
goto v_reusejp_3907_;
}
v_reusejp_3907_:
{
lean_object* v___x_3910_; 
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 0, v___x_3908_);
v___x_3910_ = v___x_3885_;
goto v_reusejp_3909_;
}
else
{
lean_object* v_reuseFailAlloc_3911_; 
v_reuseFailAlloc_3911_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3911_, 0, v___x_3908_);
lean_ctor_set(v_reuseFailAlloc_3911_, 1, v_invFn_x3f_3875_);
lean_ctor_set(v_reuseFailAlloc_3911_, 2, v_divFn_x3f_3876_);
lean_ctor_set(v_reuseFailAlloc_3911_, 3, v_zpowFn_x3f_3877_);
lean_ctor_set(v_reuseFailAlloc_3911_, 4, v_semiringId_x3f_3878_);
lean_ctor_set(v_reuseFailAlloc_3911_, 5, v_commSemiringInst_3879_);
lean_ctor_set(v_reuseFailAlloc_3911_, 6, v_commRingInst_3880_);
lean_ctor_set(v_reuseFailAlloc_3911_, 7, v_noZeroDivInst_x3f_3881_);
lean_ctor_set(v_reuseFailAlloc_3911_, 8, v_fieldInst_x3f_3882_);
lean_ctor_set(v_reuseFailAlloc_3911_, 9, v_powIdentityInst_x3f_3883_);
v___x_3910_ = v_reuseFailAlloc_3911_;
goto v_reusejp_3909_;
}
v_reusejp_3909_:
{
return v___x_3910_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_){
_start:
{
lean_object* v___x_3928_; 
v___x_3928_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_, v___y_3921_, v___y_3922_, v___y_3923_, v___y_3924_, v___y_3925_, v___y_3926_);
if (lean_obj_tag(v___x_3928_) == 0)
{
lean_object* v_a_3929_; lean_object* v___x_3931_; uint8_t v_isShared_3932_; uint8_t v_isSharedCheck_4005_; 
v_a_3929_ = lean_ctor_get(v___x_3928_, 0);
v_isSharedCheck_4005_ = !lean_is_exclusive(v___x_3928_);
if (v_isSharedCheck_4005_ == 0)
{
v___x_3931_ = v___x_3928_;
v_isShared_3932_ = v_isSharedCheck_4005_;
goto v_resetjp_3930_;
}
else
{
lean_inc(v_a_3929_);
lean_dec(v___x_3928_);
v___x_3931_ = lean_box(0);
v_isShared_3932_ = v_isSharedCheck_4005_;
goto v_resetjp_3930_;
}
v_resetjp_3930_:
{
lean_object* v_toRing_3933_; lean_object* v_intCastFn_x3f_3934_; 
v_toRing_3933_ = lean_ctor_get(v_a_3929_, 0);
lean_inc_ref(v_toRing_3933_);
lean_dec(v_a_3929_);
v_intCastFn_x3f_3934_ = lean_ctor_get(v_toRing_3933_, 11);
if (lean_obj_tag(v_intCastFn_x3f_3934_) == 1)
{
lean_object* v_val_3935_; lean_object* v___x_3937_; 
lean_inc_ref(v_intCastFn_x3f_3934_);
lean_dec_ref(v_toRing_3933_);
v_val_3935_ = lean_ctor_get(v_intCastFn_x3f_3934_, 0);
lean_inc(v_val_3935_);
lean_dec_ref_known(v_intCastFn_x3f_3934_, 1);
if (v_isShared_3932_ == 0)
{
lean_ctor_set(v___x_3931_, 0, v_val_3935_);
v___x_3937_ = v___x_3931_;
goto v_reusejp_3936_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v_val_3935_);
v___x_3937_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3936_;
}
v_reusejp_3936_:
{
return v___x_3937_;
}
}
else
{
lean_object* v_type_3939_; lean_object* v_u_3940_; lean_object* v_ringInst_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v_inst_x27_3946_; lean_object* v_inst_3948_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___y_3951_; lean_object* v___y_3952_; lean_object* v___y_3953_; lean_object* v___y_3954_; lean_object* v___y_3955_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v_instType_3983_; lean_object* v___x_3984_; 
lean_del_object(v___x_3931_);
v_type_3939_ = lean_ctor_get(v_toRing_3933_, 1);
lean_inc_ref_n(v_type_3939_, 3);
v_u_3940_ = lean_ctor_get(v_toRing_3933_, 2);
lean_inc(v_u_3940_);
v_ringInst_3941_ = lean_ctor_get(v_toRing_3933_, 3);
lean_inc_ref(v_ringInst_3941_);
lean_dec_ref(v_toRing_3933_);
v___x_3942_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__0));
v___x_3943_ = lean_box(0);
v___x_3944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3944_, 0, v_u_3940_);
lean_ctor_set(v___x_3944_, 1, v___x_3943_);
lean_inc_ref_n(v___x_3944_, 2);
v___x_3945_ = l_Lean_mkConst(v___x_3942_, v___x_3944_);
v_inst_x27_3946_ = l_Lean_mkAppB(v___x_3945_, v_type_3939_, v_ringInst_3941_);
v___x_3981_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__1));
v___x_3982_ = l_Lean_mkConst(v___x_3981_, v___x_3944_);
v_instType_3983_ = l_Lean_Expr_app___override(v___x_3982_, v_type_3939_);
v___x_3984_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_3983_, v___y_3922_, v___y_3923_, v___y_3924_, v___y_3925_, v___y_3926_);
if (lean_obj_tag(v___x_3984_) == 0)
{
lean_object* v_a_3985_; 
v_a_3985_ = lean_ctor_get(v___x_3984_, 0);
lean_inc(v_a_3985_);
lean_dec_ref_known(v___x_3984_, 1);
if (lean_obj_tag(v_a_3985_) == 0)
{
v_inst_3948_ = v_inst_x27_3946_;
v___y_3949_ = v___y_3916_;
v___y_3950_ = v___y_3921_;
v___y_3951_ = v___y_3922_;
v___y_3952_ = v___y_3923_;
v___y_3953_ = v___y_3924_;
v___y_3954_ = v___y_3925_;
v___y_3955_ = v___y_3926_;
goto v___jp_3947_;
}
else
{
lean_object* v_val_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; 
v_val_3986_ = lean_ctor_get(v_a_3985_, 0);
lean_inc_n(v_val_3986_, 2);
lean_dec_ref_known(v_a_3985_, 1);
v___x_3987_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__7___closed__3));
v___x_3988_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_3987_, v_val_3986_, v_inst_x27_3946_, v___y_3923_, v___y_3924_, v___y_3925_, v___y_3926_);
if (lean_obj_tag(v___x_3988_) == 0)
{
lean_dec_ref_known(v___x_3988_, 1);
v_inst_3948_ = v_val_3986_;
v___y_3949_ = v___y_3916_;
v___y_3950_ = v___y_3921_;
v___y_3951_ = v___y_3922_;
v___y_3952_ = v___y_3923_;
v___y_3953_ = v___y_3924_;
v___y_3954_ = v___y_3925_;
v___y_3955_ = v___y_3926_;
goto v___jp_3947_;
}
else
{
lean_object* v_a_3989_; lean_object* v___x_3991_; uint8_t v_isShared_3992_; uint8_t v_isSharedCheck_3996_; 
lean_dec(v_val_3986_);
lean_dec_ref_known(v___x_3944_, 2);
lean_dec_ref(v_type_3939_);
v_a_3989_ = lean_ctor_get(v___x_3988_, 0);
v_isSharedCheck_3996_ = !lean_is_exclusive(v___x_3988_);
if (v_isSharedCheck_3996_ == 0)
{
v___x_3991_ = v___x_3988_;
v_isShared_3992_ = v_isSharedCheck_3996_;
goto v_resetjp_3990_;
}
else
{
lean_inc(v_a_3989_);
lean_dec(v___x_3988_);
v___x_3991_ = lean_box(0);
v_isShared_3992_ = v_isSharedCheck_3996_;
goto v_resetjp_3990_;
}
v_resetjp_3990_:
{
lean_object* v___x_3994_; 
if (v_isShared_3992_ == 0)
{
v___x_3994_ = v___x_3991_;
goto v_reusejp_3993_;
}
else
{
lean_object* v_reuseFailAlloc_3995_; 
v_reuseFailAlloc_3995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3995_, 0, v_a_3989_);
v___x_3994_ = v_reuseFailAlloc_3995_;
goto v_reusejp_3993_;
}
v_reusejp_3993_:
{
return v___x_3994_;
}
}
}
}
}
else
{
lean_object* v_a_3997_; lean_object* v___x_3999_; uint8_t v_isShared_4000_; uint8_t v_isSharedCheck_4004_; 
lean_dec_ref(v_inst_x27_3946_);
lean_dec_ref_known(v___x_3944_, 2);
lean_dec_ref(v_type_3939_);
v_a_3997_ = lean_ctor_get(v___x_3984_, 0);
v_isSharedCheck_4004_ = !lean_is_exclusive(v___x_3984_);
if (v_isSharedCheck_4004_ == 0)
{
v___x_3999_ = v___x_3984_;
v_isShared_4000_ = v_isSharedCheck_4004_;
goto v_resetjp_3998_;
}
else
{
lean_inc(v_a_3997_);
lean_dec(v___x_3984_);
v___x_3999_ = lean_box(0);
v_isShared_4000_ = v_isSharedCheck_4004_;
goto v_resetjp_3998_;
}
v_resetjp_3998_:
{
lean_object* v___x_4002_; 
if (v_isShared_4000_ == 0)
{
v___x_4002_ = v___x_3999_;
goto v_reusejp_4001_;
}
else
{
lean_object* v_reuseFailAlloc_4003_; 
v_reuseFailAlloc_4003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4003_, 0, v_a_3997_);
v___x_4002_ = v_reuseFailAlloc_4003_;
goto v_reusejp_4001_;
}
v_reusejp_4001_:
{
return v___x_4002_;
}
}
}
v___jp_3947_:
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v___x_3959_; 
v___x_3956_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_3957_ = l_Lean_mkConst(v___x_3956_, v___x_3944_);
v___x_3958_ = l_Lean_mkAppB(v___x_3957_, v_type_3939_, v_inst_3948_);
v___x_3959_ = l_Lean_Meta_Sym_canon(v___x_3958_, v___y_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_);
if (lean_obj_tag(v___x_3959_) == 0)
{
lean_object* v_a_3960_; lean_object* v___x_3961_; 
v_a_3960_ = lean_ctor_get(v___x_3959_, 0);
lean_inc(v_a_3960_);
lean_dec_ref_known(v___x_3959_, 1);
v___x_3961_ = l_Lean_Meta_Sym_shareCommon(v_a_3960_, v___y_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_);
if (lean_obj_tag(v___x_3961_) == 0)
{
lean_object* v_a_3962_; lean_object* v___f_3963_; lean_object* v___x_3964_; 
v_a_3962_ = lean_ctor_get(v___x_3961_, 0);
lean_inc_n(v_a_3962_, 2);
lean_dec_ref_known(v___x_3961_, 1);
v___f_3963_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_3963_, 0, v_a_3962_);
v___x_3964_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_3963_, v___y_3949_, v___y_3951_);
if (lean_obj_tag(v___x_3964_) == 0)
{
lean_object* v___x_3966_; uint8_t v_isShared_3967_; uint8_t v_isSharedCheck_3971_; 
v_isSharedCheck_3971_ = !lean_is_exclusive(v___x_3964_);
if (v_isSharedCheck_3971_ == 0)
{
lean_object* v_unused_3972_; 
v_unused_3972_ = lean_ctor_get(v___x_3964_, 0);
lean_dec(v_unused_3972_);
v___x_3966_ = v___x_3964_;
v_isShared_3967_ = v_isSharedCheck_3971_;
goto v_resetjp_3965_;
}
else
{
lean_dec(v___x_3964_);
v___x_3966_ = lean_box(0);
v_isShared_3967_ = v_isSharedCheck_3971_;
goto v_resetjp_3965_;
}
v_resetjp_3965_:
{
lean_object* v___x_3969_; 
if (v_isShared_3967_ == 0)
{
lean_ctor_set(v___x_3966_, 0, v_a_3962_);
v___x_3969_ = v___x_3966_;
goto v_reusejp_3968_;
}
else
{
lean_object* v_reuseFailAlloc_3970_; 
v_reuseFailAlloc_3970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3970_, 0, v_a_3962_);
v___x_3969_ = v_reuseFailAlloc_3970_;
goto v_reusejp_3968_;
}
v_reusejp_3968_:
{
return v___x_3969_;
}
}
}
else
{
lean_object* v_a_3973_; lean_object* v___x_3975_; uint8_t v_isShared_3976_; uint8_t v_isSharedCheck_3980_; 
lean_dec(v_a_3962_);
v_a_3973_ = lean_ctor_get(v___x_3964_, 0);
v_isSharedCheck_3980_ = !lean_is_exclusive(v___x_3964_);
if (v_isSharedCheck_3980_ == 0)
{
v___x_3975_ = v___x_3964_;
v_isShared_3976_ = v_isSharedCheck_3980_;
goto v_resetjp_3974_;
}
else
{
lean_inc(v_a_3973_);
lean_dec(v___x_3964_);
v___x_3975_ = lean_box(0);
v_isShared_3976_ = v_isSharedCheck_3980_;
goto v_resetjp_3974_;
}
v_resetjp_3974_:
{
lean_object* v___x_3978_; 
if (v_isShared_3976_ == 0)
{
v___x_3978_ = v___x_3975_;
goto v_reusejp_3977_;
}
else
{
lean_object* v_reuseFailAlloc_3979_; 
v_reuseFailAlloc_3979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3979_, 0, v_a_3973_);
v___x_3978_ = v_reuseFailAlloc_3979_;
goto v_reusejp_3977_;
}
v_reusejp_3977_:
{
return v___x_3978_;
}
}
}
}
else
{
return v___x_3961_;
}
}
else
{
return v___x_3959_;
}
}
}
}
}
else
{
lean_object* v_a_4006_; lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4013_; 
v_a_4006_ = lean_ctor_get(v___x_3928_, 0);
v_isSharedCheck_4013_ = !lean_is_exclusive(v___x_3928_);
if (v_isSharedCheck_4013_ == 0)
{
v___x_4008_ = v___x_3928_;
v_isShared_4009_ = v_isSharedCheck_4013_;
goto v_resetjp_4007_;
}
else
{
lean_inc(v_a_4006_);
lean_dec(v___x_3928_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4013_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
lean_object* v___x_4011_; 
if (v_isShared_4009_ == 0)
{
v___x_4011_ = v___x_4008_;
goto v_reusejp_4010_;
}
else
{
lean_object* v_reuseFailAlloc_4012_; 
v_reuseFailAlloc_4012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4012_, 0, v_a_4006_);
v___x_4011_ = v_reuseFailAlloc_4012_;
goto v_reusejp_4010_;
}
v_reusejp_4010_:
{
return v___x_4011_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3___boxed(lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_){
_start:
{
lean_object* v_res_4026_; 
v_res_4026_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_, v___y_4024_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4023_);
lean_dec(v___y_4022_);
lean_dec_ref(v___y_4021_);
lean_dec(v___y_4020_);
lean_dec_ref(v___y_4019_);
lean_dec(v___y_4018_);
lean_dec_ref(v___y_4017_);
lean_dec(v___y_4016_);
lean_dec(v___y_4015_);
lean_dec_ref(v___y_4014_);
return v_res_4026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(uint8_t v___x_4027_, lean_object* v_s_4028_){
_start:
{
lean_object* v_toRingState_4029_; lean_object* v_denoteEntries_4030_; lean_object* v_nextId_4031_; lean_object* v_steps_4032_; lean_object* v_queue_4033_; lean_object* v_basis_4034_; lean_object* v_diseqs_4035_; uint8_t v_recheck_4036_; lean_object* v_invSet_4037_; lean_object* v_powIdentityVarCount_4038_; lean_object* v_numEq0_x3f_4039_; uint8_t v_numEq0Updated_4040_; lean_object* v___x_4042_; uint8_t v_isShared_4043_; uint8_t v_isSharedCheck_4062_; 
v_toRingState_4029_ = lean_ctor_get(v_s_4028_, 0);
v_denoteEntries_4030_ = lean_ctor_get(v_s_4028_, 1);
v_nextId_4031_ = lean_ctor_get(v_s_4028_, 2);
v_steps_4032_ = lean_ctor_get(v_s_4028_, 3);
v_queue_4033_ = lean_ctor_get(v_s_4028_, 4);
v_basis_4034_ = lean_ctor_get(v_s_4028_, 5);
v_diseqs_4035_ = lean_ctor_get(v_s_4028_, 6);
v_recheck_4036_ = lean_ctor_get_uint8(v_s_4028_, sizeof(void*)*10);
v_invSet_4037_ = lean_ctor_get(v_s_4028_, 7);
v_powIdentityVarCount_4038_ = lean_ctor_get(v_s_4028_, 8);
v_numEq0_x3f_4039_ = lean_ctor_get(v_s_4028_, 9);
v_numEq0Updated_4040_ = lean_ctor_get_uint8(v_s_4028_, sizeof(void*)*10 + 1);
v_isSharedCheck_4062_ = !lean_is_exclusive(v_s_4028_);
if (v_isSharedCheck_4062_ == 0)
{
v___x_4042_ = v_s_4028_;
v_isShared_4043_ = v_isSharedCheck_4062_;
goto v_resetjp_4041_;
}
else
{
lean_inc(v_numEq0_x3f_4039_);
lean_inc(v_powIdentityVarCount_4038_);
lean_inc(v_invSet_4037_);
lean_inc(v_diseqs_4035_);
lean_inc(v_basis_4034_);
lean_inc(v_queue_4033_);
lean_inc(v_steps_4032_);
lean_inc(v_nextId_4031_);
lean_inc(v_denoteEntries_4030_);
lean_inc(v_toRingState_4029_);
lean_dec(v_s_4028_);
v___x_4042_ = lean_box(0);
v_isShared_4043_ = v_isSharedCheck_4062_;
goto v_resetjp_4041_;
}
v_resetjp_4041_:
{
lean_object* v_vars_4044_; lean_object* v_varMap_4045_; lean_object* v_denote_4046_; lean_object* v_natCastSet_4047_; lean_object* v___x_4049_; uint8_t v_isShared_4050_; uint8_t v_isSharedCheck_4060_; 
v_vars_4044_ = lean_ctor_get(v_toRingState_4029_, 0);
v_varMap_4045_ = lean_ctor_get(v_toRingState_4029_, 1);
v_denote_4046_ = lean_ctor_get(v_toRingState_4029_, 2);
v_natCastSet_4047_ = lean_ctor_get(v_toRingState_4029_, 3);
v_isSharedCheck_4060_ = !lean_is_exclusive(v_toRingState_4029_);
if (v_isSharedCheck_4060_ == 0)
{
lean_object* v_unused_4061_; 
v_unused_4061_ = lean_ctor_get(v_toRingState_4029_, 4);
lean_dec(v_unused_4061_);
v___x_4049_ = v_toRingState_4029_;
v_isShared_4050_ = v_isSharedCheck_4060_;
goto v_resetjp_4048_;
}
else
{
lean_inc(v_natCastSet_4047_);
lean_inc(v_denote_4046_);
lean_inc(v_varMap_4045_);
lean_inc(v_vars_4044_);
lean_dec(v_toRingState_4029_);
v___x_4049_ = lean_box(0);
v_isShared_4050_ = v_isSharedCheck_4060_;
goto v_resetjp_4048_;
}
v_resetjp_4048_:
{
lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4055_; 
v___x_4051_ = lean_unsigned_to_nat(32u);
v___x_4052_ = lean_mk_empty_array_with_capacity(v___x_4051_);
lean_dec_ref(v___x_4052_);
v___x_4053_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___redArg___lam__8___closed__1);
if (v_isShared_4050_ == 0)
{
lean_ctor_set(v___x_4049_, 4, v___x_4053_);
v___x_4055_ = v___x_4049_;
goto v_reusejp_4054_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_vars_4044_);
lean_ctor_set(v_reuseFailAlloc_4059_, 1, v_varMap_4045_);
lean_ctor_set(v_reuseFailAlloc_4059_, 2, v_denote_4046_);
lean_ctor_set(v_reuseFailAlloc_4059_, 3, v_natCastSet_4047_);
lean_ctor_set(v_reuseFailAlloc_4059_, 4, v___x_4053_);
v___x_4055_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4054_;
}
v_reusejp_4054_:
{
lean_object* v___x_4057_; 
lean_ctor_set_uint8(v___x_4055_, sizeof(void*)*5, v___x_4027_);
if (v_isShared_4043_ == 0)
{
lean_ctor_set(v___x_4042_, 0, v___x_4055_);
v___x_4057_ = v___x_4042_;
goto v_reusejp_4056_;
}
else
{
lean_object* v_reuseFailAlloc_4058_; 
v_reuseFailAlloc_4058_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4058_, 0, v___x_4055_);
lean_ctor_set(v_reuseFailAlloc_4058_, 1, v_denoteEntries_4030_);
lean_ctor_set(v_reuseFailAlloc_4058_, 2, v_nextId_4031_);
lean_ctor_set(v_reuseFailAlloc_4058_, 3, v_steps_4032_);
lean_ctor_set(v_reuseFailAlloc_4058_, 4, v_queue_4033_);
lean_ctor_set(v_reuseFailAlloc_4058_, 5, v_basis_4034_);
lean_ctor_set(v_reuseFailAlloc_4058_, 6, v_diseqs_4035_);
lean_ctor_set(v_reuseFailAlloc_4058_, 7, v_invSet_4037_);
lean_ctor_set(v_reuseFailAlloc_4058_, 8, v_powIdentityVarCount_4038_);
lean_ctor_set(v_reuseFailAlloc_4058_, 9, v_numEq0_x3f_4039_);
lean_ctor_set_uint8(v_reuseFailAlloc_4058_, sizeof(void*)*10, v_recheck_4036_);
lean_ctor_set_uint8(v_reuseFailAlloc_4058_, sizeof(void*)*10 + 1, v_numEq0Updated_4040_);
v___x_4057_ = v_reuseFailAlloc_4058_;
goto v_reusejp_4056_;
}
v_reusejp_4056_:
{
return v___x_4057_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed(lean_object* v___x_4063_, lean_object* v_s_4064_){
_start:
{
uint8_t v___x_132688__boxed_4065_; lean_object* v_res_4066_; 
v___x_132688__boxed_4065_ = lean_unbox(v___x_4063_);
v_res_4066_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4(v___x_132688__boxed_4065_, v_s_4064_);
return v_res_4066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(lean_object* v_u_4067_, lean_object* v_type_4068_, lean_object* v_semiringInst_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_){
_start:
{
lean_object* v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v_inst_x27_4081_; lean_object* v_inst_4083_; lean_object* v___y_4084_; lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4089_; lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v_instType_4098_; lean_object* v___x_4099_; 
v___x_4077_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__0));
v___x_4078_ = lean_box(0);
v___x_4079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4079_, 0, v_u_4067_);
lean_ctor_set(v___x_4079_, 1, v___x_4078_);
lean_inc_ref_n(v___x_4079_, 2);
v___x_4080_ = l_Lean_mkConst(v___x_4077_, v___x_4079_);
lean_inc_ref_n(v_type_4068_, 2);
v_inst_x27_4081_ = l_Lean_mkAppB(v___x_4080_, v_type_4068_, v_semiringInst_4069_);
v___x_4096_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg___closed__1));
v___x_4097_ = l_Lean_mkConst(v___x_4096_, v___x_4079_);
v_instType_4098_ = l_Lean_Expr_app___override(v___x_4097_, v_type_4068_);
v___x_4099_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_instType_4098_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_);
if (lean_obj_tag(v___x_4099_) == 0)
{
lean_object* v_a_4100_; 
v_a_4100_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4100_);
lean_dec_ref_known(v___x_4099_, 1);
if (lean_obj_tag(v_a_4100_) == 0)
{
v_inst_4083_ = v_inst_x27_4081_;
v___y_4084_ = v___y_4070_;
v___y_4085_ = v___y_4071_;
v___y_4086_ = v___y_4072_;
v___y_4087_ = v___y_4073_;
v___y_4088_ = v___y_4074_;
v___y_4089_ = v___y_4075_;
goto v___jp_4082_;
}
else
{
lean_object* v_val_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; 
v_val_4101_ = lean_ctor_get(v_a_4100_, 0);
lean_inc_n(v_val_4101_, 2);
lean_dec_ref_known(v_a_4100_, 1);
v___x_4102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4103_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_4102_, v_val_4101_, v_inst_x27_4081_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_);
if (lean_obj_tag(v___x_4103_) == 0)
{
lean_dec_ref_known(v___x_4103_, 1);
v_inst_4083_ = v_val_4101_;
v___y_4084_ = v___y_4070_;
v___y_4085_ = v___y_4071_;
v___y_4086_ = v___y_4072_;
v___y_4087_ = v___y_4073_;
v___y_4088_ = v___y_4074_;
v___y_4089_ = v___y_4075_;
goto v___jp_4082_;
}
else
{
lean_object* v_a_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4111_; 
lean_dec(v_val_4101_);
lean_dec_ref_known(v___x_4079_, 2);
lean_dec_ref(v_type_4068_);
v_a_4104_ = lean_ctor_get(v___x_4103_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4103_);
if (v_isSharedCheck_4111_ == 0)
{
v___x_4106_ = v___x_4103_;
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
else
{
lean_inc(v_a_4104_);
lean_dec(v___x_4103_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4109_; 
if (v_isShared_4107_ == 0)
{
v___x_4109_ = v___x_4106_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v_a_4104_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
}
}
}
else
{
lean_object* v_a_4112_; lean_object* v___x_4114_; uint8_t v_isShared_4115_; uint8_t v_isSharedCheck_4119_; 
lean_dec_ref(v_inst_x27_4081_);
lean_dec_ref_known(v___x_4079_, 2);
lean_dec_ref(v_type_4068_);
v_a_4112_ = lean_ctor_get(v___x_4099_, 0);
v_isSharedCheck_4119_ = !lean_is_exclusive(v___x_4099_);
if (v_isSharedCheck_4119_ == 0)
{
v___x_4114_ = v___x_4099_;
v_isShared_4115_ = v_isSharedCheck_4119_;
goto v_resetjp_4113_;
}
else
{
lean_inc(v_a_4112_);
lean_dec(v___x_4099_);
v___x_4114_ = lean_box(0);
v_isShared_4115_ = v_isSharedCheck_4119_;
goto v_resetjp_4113_;
}
v_resetjp_4113_:
{
lean_object* v___x_4117_; 
if (v_isShared_4115_ == 0)
{
v___x_4117_ = v___x_4114_;
goto v_reusejp_4116_;
}
else
{
lean_object* v_reuseFailAlloc_4118_; 
v_reuseFailAlloc_4118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4118_, 0, v_a_4112_);
v___x_4117_ = v_reuseFailAlloc_4118_;
goto v_reusejp_4116_;
}
v_reusejp_4116_:
{
return v___x_4117_;
}
}
}
v___jp_4082_:
{
lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; 
v___x_4090_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4091_ = l_Lean_mkConst(v___x_4090_, v___x_4079_);
v___x_4092_ = l_Lean_mkAppB(v___x_4091_, v_type_4068_, v_inst_4083_);
v___x_4093_ = l_Lean_Meta_Sym_canon(v___x_4092_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_);
if (lean_obj_tag(v___x_4093_) == 0)
{
lean_object* v_a_4094_; lean_object* v___x_4095_; 
v_a_4094_ = lean_ctor_get(v___x_4093_, 0);
lean_inc(v_a_4094_);
lean_dec_ref_known(v___x_4093_, 1);
v___x_4095_ = l_Lean_Meta_Sym_shareCommon(v_a_4094_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_);
return v___x_4095_;
}
else
{
return v___x_4093_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_u_4120_, lean_object* v_type_4121_, lean_object* v_semiringInst_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_){
_start:
{
lean_object* v_res_4130_; 
v_res_4130_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_4120_, v_type_4121_, v_semiringInst_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_);
lean_dec(v___y_4128_);
lean_dec_ref(v___y_4127_);
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4125_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0(lean_object* v_a_4131_, lean_object* v_s_4132_){
_start:
{
lean_object* v_toRing_4133_; lean_object* v_invFn_x3f_4134_; lean_object* v_divFn_x3f_4135_; lean_object* v_zpowFn_x3f_4136_; lean_object* v_semiringId_x3f_4137_; lean_object* v_commSemiringInst_4138_; lean_object* v_commRingInst_4139_; lean_object* v_noZeroDivInst_x3f_4140_; lean_object* v_fieldInst_x3f_4141_; lean_object* v_powIdentityInst_x3f_4142_; lean_object* v___x_4144_; uint8_t v_isShared_4145_; uint8_t v_isSharedCheck_4174_; 
v_toRing_4133_ = lean_ctor_get(v_s_4132_, 0);
v_invFn_x3f_4134_ = lean_ctor_get(v_s_4132_, 1);
v_divFn_x3f_4135_ = lean_ctor_get(v_s_4132_, 2);
v_zpowFn_x3f_4136_ = lean_ctor_get(v_s_4132_, 3);
v_semiringId_x3f_4137_ = lean_ctor_get(v_s_4132_, 4);
v_commSemiringInst_4138_ = lean_ctor_get(v_s_4132_, 5);
v_commRingInst_4139_ = lean_ctor_get(v_s_4132_, 6);
v_noZeroDivInst_x3f_4140_ = lean_ctor_get(v_s_4132_, 7);
v_fieldInst_x3f_4141_ = lean_ctor_get(v_s_4132_, 8);
v_powIdentityInst_x3f_4142_ = lean_ctor_get(v_s_4132_, 9);
v_isSharedCheck_4174_ = !lean_is_exclusive(v_s_4132_);
if (v_isSharedCheck_4174_ == 0)
{
v___x_4144_ = v_s_4132_;
v_isShared_4145_ = v_isSharedCheck_4174_;
goto v_resetjp_4143_;
}
else
{
lean_inc(v_powIdentityInst_x3f_4142_);
lean_inc(v_fieldInst_x3f_4141_);
lean_inc(v_noZeroDivInst_x3f_4140_);
lean_inc(v_commRingInst_4139_);
lean_inc(v_commSemiringInst_4138_);
lean_inc(v_semiringId_x3f_4137_);
lean_inc(v_zpowFn_x3f_4136_);
lean_inc(v_divFn_x3f_4135_);
lean_inc(v_invFn_x3f_4134_);
lean_inc(v_toRing_4133_);
lean_dec(v_s_4132_);
v___x_4144_ = lean_box(0);
v_isShared_4145_ = v_isSharedCheck_4174_;
goto v_resetjp_4143_;
}
v_resetjp_4143_:
{
lean_object* v_id_4146_; lean_object* v_type_4147_; lean_object* v_u_4148_; lean_object* v_ringInst_4149_; lean_object* v_semiringInst_4150_; lean_object* v_charInst_x3f_4151_; uint8_t v_symbolicChar_4152_; lean_object* v_addFn_x3f_4153_; lean_object* v_mulFn_x3f_4154_; lean_object* v_subFn_x3f_4155_; lean_object* v_negFn_x3f_4156_; lean_object* v_powFn_x3f_4157_; lean_object* v_intCastFn_x3f_4158_; lean_object* v_natSMulFn_x3f_4159_; lean_object* v_intSMulFn_x3f_4160_; lean_object* v_one_x3f_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4172_; 
v_id_4146_ = lean_ctor_get(v_toRing_4133_, 0);
v_type_4147_ = lean_ctor_get(v_toRing_4133_, 1);
v_u_4148_ = lean_ctor_get(v_toRing_4133_, 2);
v_ringInst_4149_ = lean_ctor_get(v_toRing_4133_, 3);
v_semiringInst_4150_ = lean_ctor_get(v_toRing_4133_, 4);
v_charInst_x3f_4151_ = lean_ctor_get(v_toRing_4133_, 5);
v_symbolicChar_4152_ = lean_ctor_get_uint8(v_toRing_4133_, sizeof(void*)*16);
v_addFn_x3f_4153_ = lean_ctor_get(v_toRing_4133_, 6);
v_mulFn_x3f_4154_ = lean_ctor_get(v_toRing_4133_, 7);
v_subFn_x3f_4155_ = lean_ctor_get(v_toRing_4133_, 8);
v_negFn_x3f_4156_ = lean_ctor_get(v_toRing_4133_, 9);
v_powFn_x3f_4157_ = lean_ctor_get(v_toRing_4133_, 10);
v_intCastFn_x3f_4158_ = lean_ctor_get(v_toRing_4133_, 11);
v_natSMulFn_x3f_4159_ = lean_ctor_get(v_toRing_4133_, 13);
v_intSMulFn_x3f_4160_ = lean_ctor_get(v_toRing_4133_, 14);
v_one_x3f_4161_ = lean_ctor_get(v_toRing_4133_, 15);
v_isSharedCheck_4172_ = !lean_is_exclusive(v_toRing_4133_);
if (v_isSharedCheck_4172_ == 0)
{
lean_object* v_unused_4173_; 
v_unused_4173_ = lean_ctor_get(v_toRing_4133_, 12);
lean_dec(v_unused_4173_);
v___x_4163_ = v_toRing_4133_;
v_isShared_4164_ = v_isSharedCheck_4172_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_one_x3f_4161_);
lean_inc(v_intSMulFn_x3f_4160_);
lean_inc(v_natSMulFn_x3f_4159_);
lean_inc(v_intCastFn_x3f_4158_);
lean_inc(v_powFn_x3f_4157_);
lean_inc(v_negFn_x3f_4156_);
lean_inc(v_subFn_x3f_4155_);
lean_inc(v_mulFn_x3f_4154_);
lean_inc(v_addFn_x3f_4153_);
lean_inc(v_charInst_x3f_4151_);
lean_inc(v_semiringInst_4150_);
lean_inc(v_ringInst_4149_);
lean_inc(v_u_4148_);
lean_inc(v_type_4147_);
lean_inc(v_id_4146_);
lean_dec(v_toRing_4133_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4172_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v___x_4165_; lean_object* v___x_4167_; 
v___x_4165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4165_, 0, v_a_4131_);
if (v_isShared_4164_ == 0)
{
lean_ctor_set(v___x_4163_, 12, v___x_4165_);
v___x_4167_ = v___x_4163_;
goto v_reusejp_4166_;
}
else
{
lean_object* v_reuseFailAlloc_4171_; 
v_reuseFailAlloc_4171_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_4171_, 0, v_id_4146_);
lean_ctor_set(v_reuseFailAlloc_4171_, 1, v_type_4147_);
lean_ctor_set(v_reuseFailAlloc_4171_, 2, v_u_4148_);
lean_ctor_set(v_reuseFailAlloc_4171_, 3, v_ringInst_4149_);
lean_ctor_set(v_reuseFailAlloc_4171_, 4, v_semiringInst_4150_);
lean_ctor_set(v_reuseFailAlloc_4171_, 5, v_charInst_x3f_4151_);
lean_ctor_set(v_reuseFailAlloc_4171_, 6, v_addFn_x3f_4153_);
lean_ctor_set(v_reuseFailAlloc_4171_, 7, v_mulFn_x3f_4154_);
lean_ctor_set(v_reuseFailAlloc_4171_, 8, v_subFn_x3f_4155_);
lean_ctor_set(v_reuseFailAlloc_4171_, 9, v_negFn_x3f_4156_);
lean_ctor_set(v_reuseFailAlloc_4171_, 10, v_powFn_x3f_4157_);
lean_ctor_set(v_reuseFailAlloc_4171_, 11, v_intCastFn_x3f_4158_);
lean_ctor_set(v_reuseFailAlloc_4171_, 12, v___x_4165_);
lean_ctor_set(v_reuseFailAlloc_4171_, 13, v_natSMulFn_x3f_4159_);
lean_ctor_set(v_reuseFailAlloc_4171_, 14, v_intSMulFn_x3f_4160_);
lean_ctor_set(v_reuseFailAlloc_4171_, 15, v_one_x3f_4161_);
lean_ctor_set_uint8(v_reuseFailAlloc_4171_, sizeof(void*)*16, v_symbolicChar_4152_);
v___x_4167_ = v_reuseFailAlloc_4171_;
goto v_reusejp_4166_;
}
v_reusejp_4166_:
{
lean_object* v___x_4169_; 
if (v_isShared_4145_ == 0)
{
lean_ctor_set(v___x_4144_, 0, v___x_4167_);
v___x_4169_ = v___x_4144_;
goto v_reusejp_4168_;
}
else
{
lean_object* v_reuseFailAlloc_4170_; 
v_reuseFailAlloc_4170_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4170_, 0, v___x_4167_);
lean_ctor_set(v_reuseFailAlloc_4170_, 1, v_invFn_x3f_4134_);
lean_ctor_set(v_reuseFailAlloc_4170_, 2, v_divFn_x3f_4135_);
lean_ctor_set(v_reuseFailAlloc_4170_, 3, v_zpowFn_x3f_4136_);
lean_ctor_set(v_reuseFailAlloc_4170_, 4, v_semiringId_x3f_4137_);
lean_ctor_set(v_reuseFailAlloc_4170_, 5, v_commSemiringInst_4138_);
lean_ctor_set(v_reuseFailAlloc_4170_, 6, v_commRingInst_4139_);
lean_ctor_set(v_reuseFailAlloc_4170_, 7, v_noZeroDivInst_x3f_4140_);
lean_ctor_set(v_reuseFailAlloc_4170_, 8, v_fieldInst_x3f_4141_);
lean_ctor_set(v_reuseFailAlloc_4170_, 9, v_powIdentityInst_x3f_4142_);
v___x_4169_ = v_reuseFailAlloc_4170_;
goto v_reusejp_4168_;
}
v_reusejp_4168_:
{
return v___x_4169_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_){
_start:
{
lean_object* v___x_4187_; 
v___x_4187_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_);
if (lean_obj_tag(v___x_4187_) == 0)
{
lean_object* v_a_4188_; lean_object* v___x_4190_; uint8_t v_isShared_4191_; uint8_t v_isSharedCheck_4221_; 
v_a_4188_ = lean_ctor_get(v___x_4187_, 0);
v_isSharedCheck_4221_ = !lean_is_exclusive(v___x_4187_);
if (v_isSharedCheck_4221_ == 0)
{
v___x_4190_ = v___x_4187_;
v_isShared_4191_ = v_isSharedCheck_4221_;
goto v_resetjp_4189_;
}
else
{
lean_inc(v_a_4188_);
lean_dec(v___x_4187_);
v___x_4190_ = lean_box(0);
v_isShared_4191_ = v_isSharedCheck_4221_;
goto v_resetjp_4189_;
}
v_resetjp_4189_:
{
lean_object* v_toRing_4192_; lean_object* v_natCastFn_x3f_4193_; 
v_toRing_4192_ = lean_ctor_get(v_a_4188_, 0);
lean_inc_ref(v_toRing_4192_);
lean_dec(v_a_4188_);
v_natCastFn_x3f_4193_ = lean_ctor_get(v_toRing_4192_, 12);
if (lean_obj_tag(v_natCastFn_x3f_4193_) == 1)
{
lean_object* v_val_4194_; lean_object* v___x_4196_; 
lean_inc_ref(v_natCastFn_x3f_4193_);
lean_dec_ref(v_toRing_4192_);
v_val_4194_ = lean_ctor_get(v_natCastFn_x3f_4193_, 0);
lean_inc(v_val_4194_);
lean_dec_ref_known(v_natCastFn_x3f_4193_, 1);
if (v_isShared_4191_ == 0)
{
lean_ctor_set(v___x_4190_, 0, v_val_4194_);
v___x_4196_ = v___x_4190_;
goto v_reusejp_4195_;
}
else
{
lean_object* v_reuseFailAlloc_4197_; 
v_reuseFailAlloc_4197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4197_, 0, v_val_4194_);
v___x_4196_ = v_reuseFailAlloc_4197_;
goto v_reusejp_4195_;
}
v_reusejp_4195_:
{
return v___x_4196_;
}
}
else
{
lean_object* v_type_4198_; lean_object* v_u_4199_; lean_object* v_semiringInst_4200_; lean_object* v___x_4201_; 
lean_del_object(v___x_4190_);
v_type_4198_ = lean_ctor_get(v_toRing_4192_, 1);
lean_inc_ref(v_type_4198_);
v_u_4199_ = lean_ctor_get(v_toRing_4192_, 2);
lean_inc(v_u_4199_);
v_semiringInst_4200_ = lean_ctor_get(v_toRing_4192_, 4);
lean_inc_ref(v_semiringInst_4200_);
lean_dec_ref(v_toRing_4192_);
v___x_4201_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_4199_, v_type_4198_, v_semiringInst_4200_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_);
if (lean_obj_tag(v___x_4201_) == 0)
{
lean_object* v_a_4202_; lean_object* v___f_4203_; lean_object* v___x_4204_; 
v_a_4202_ = lean_ctor_get(v___x_4201_, 0);
lean_inc_n(v_a_4202_, 2);
lean_dec_ref_known(v___x_4201_, 1);
v___f_4203_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___lam__0), 2, 1);
lean_closure_set(v___f_4203_, 0, v_a_4202_);
v___x_4204_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_4203_, v___y_4175_, v___y_4181_);
if (lean_obj_tag(v___x_4204_) == 0)
{
lean_object* v___x_4206_; uint8_t v_isShared_4207_; uint8_t v_isSharedCheck_4211_; 
v_isSharedCheck_4211_ = !lean_is_exclusive(v___x_4204_);
if (v_isSharedCheck_4211_ == 0)
{
lean_object* v_unused_4212_; 
v_unused_4212_ = lean_ctor_get(v___x_4204_, 0);
lean_dec(v_unused_4212_);
v___x_4206_ = v___x_4204_;
v_isShared_4207_ = v_isSharedCheck_4211_;
goto v_resetjp_4205_;
}
else
{
lean_dec(v___x_4204_);
v___x_4206_ = lean_box(0);
v_isShared_4207_ = v_isSharedCheck_4211_;
goto v_resetjp_4205_;
}
v_resetjp_4205_:
{
lean_object* v___x_4209_; 
if (v_isShared_4207_ == 0)
{
lean_ctor_set(v___x_4206_, 0, v_a_4202_);
v___x_4209_ = v___x_4206_;
goto v_reusejp_4208_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v_a_4202_);
v___x_4209_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4208_;
}
v_reusejp_4208_:
{
return v___x_4209_;
}
}
}
else
{
lean_object* v_a_4213_; lean_object* v___x_4215_; uint8_t v_isShared_4216_; uint8_t v_isSharedCheck_4220_; 
lean_dec(v_a_4202_);
v_a_4213_ = lean_ctor_get(v___x_4204_, 0);
v_isSharedCheck_4220_ = !lean_is_exclusive(v___x_4204_);
if (v_isSharedCheck_4220_ == 0)
{
v___x_4215_ = v___x_4204_;
v_isShared_4216_ = v_isSharedCheck_4220_;
goto v_resetjp_4214_;
}
else
{
lean_inc(v_a_4213_);
lean_dec(v___x_4204_);
v___x_4215_ = lean_box(0);
v_isShared_4216_ = v_isSharedCheck_4220_;
goto v_resetjp_4214_;
}
v_resetjp_4214_:
{
lean_object* v___x_4218_; 
if (v_isShared_4216_ == 0)
{
v___x_4218_ = v___x_4215_;
goto v_reusejp_4217_;
}
else
{
lean_object* v_reuseFailAlloc_4219_; 
v_reuseFailAlloc_4219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4219_, 0, v_a_4213_);
v___x_4218_ = v_reuseFailAlloc_4219_;
goto v_reusejp_4217_;
}
v_reusejp_4217_:
{
return v___x_4218_;
}
}
}
}
else
{
return v___x_4201_;
}
}
}
}
else
{
lean_object* v_a_4222_; lean_object* v___x_4224_; uint8_t v_isShared_4225_; uint8_t v_isSharedCheck_4229_; 
v_a_4222_ = lean_ctor_get(v___x_4187_, 0);
v_isSharedCheck_4229_ = !lean_is_exclusive(v___x_4187_);
if (v_isSharedCheck_4229_ == 0)
{
v___x_4224_ = v___x_4187_;
v_isShared_4225_ = v_isSharedCheck_4229_;
goto v_resetjp_4223_;
}
else
{
lean_inc(v_a_4222_);
lean_dec(v___x_4187_);
v___x_4224_ = lean_box(0);
v_isShared_4225_ = v_isSharedCheck_4229_;
goto v_resetjp_4223_;
}
v_resetjp_4223_:
{
lean_object* v___x_4227_; 
if (v_isShared_4225_ == 0)
{
v___x_4227_ = v___x_4224_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v_a_4222_);
v___x_4227_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
return v___x_4227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1___boxed(lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_){
_start:
{
lean_object* v_res_4242_; 
v_res_4242_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(v___y_4230_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_, v___y_4235_, v___y_4236_, v___y_4237_, v___y_4238_, v___y_4239_, v___y_4240_);
lean_dec(v___y_4240_);
lean_dec_ref(v___y_4239_);
lean_dec(v___y_4238_);
lean_dec_ref(v___y_4237_);
lean_dec(v___y_4236_);
lean_dec_ref(v___y_4235_);
lean_dec(v___y_4234_);
lean_dec_ref(v___y_4233_);
lean_dec(v___y_4232_);
lean_dec(v___y_4231_);
lean_dec_ref(v___y_4230_);
return v_res_4242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2(lean_object* v_e_4243_, lean_object* v_s_4244_){
_start:
{
lean_object* v_toRingState_4245_; lean_object* v_denoteEntries_4246_; lean_object* v_nextId_4247_; lean_object* v_steps_4248_; lean_object* v_queue_4249_; lean_object* v_basis_4250_; lean_object* v_diseqs_4251_; uint8_t v_recheck_4252_; lean_object* v_invSet_4253_; lean_object* v_powIdentityVarCount_4254_; lean_object* v_numEq0_x3f_4255_; uint8_t v_numEq0Updated_4256_; lean_object* v___x_4258_; uint8_t v_isShared_4259_; uint8_t v_isSharedCheck_4277_; 
v_toRingState_4245_ = lean_ctor_get(v_s_4244_, 0);
v_denoteEntries_4246_ = lean_ctor_get(v_s_4244_, 1);
v_nextId_4247_ = lean_ctor_get(v_s_4244_, 2);
v_steps_4248_ = lean_ctor_get(v_s_4244_, 3);
v_queue_4249_ = lean_ctor_get(v_s_4244_, 4);
v_basis_4250_ = lean_ctor_get(v_s_4244_, 5);
v_diseqs_4251_ = lean_ctor_get(v_s_4244_, 6);
v_recheck_4252_ = lean_ctor_get_uint8(v_s_4244_, sizeof(void*)*10);
v_invSet_4253_ = lean_ctor_get(v_s_4244_, 7);
v_powIdentityVarCount_4254_ = lean_ctor_get(v_s_4244_, 8);
v_numEq0_x3f_4255_ = lean_ctor_get(v_s_4244_, 9);
v_numEq0Updated_4256_ = lean_ctor_get_uint8(v_s_4244_, sizeof(void*)*10 + 1);
v_isSharedCheck_4277_ = !lean_is_exclusive(v_s_4244_);
if (v_isSharedCheck_4277_ == 0)
{
v___x_4258_ = v_s_4244_;
v_isShared_4259_ = v_isSharedCheck_4277_;
goto v_resetjp_4257_;
}
else
{
lean_inc(v_numEq0_x3f_4255_);
lean_inc(v_powIdentityVarCount_4254_);
lean_inc(v_invSet_4253_);
lean_inc(v_diseqs_4251_);
lean_inc(v_basis_4250_);
lean_inc(v_queue_4249_);
lean_inc(v_steps_4248_);
lean_inc(v_nextId_4247_);
lean_inc(v_denoteEntries_4246_);
lean_inc(v_toRingState_4245_);
lean_dec(v_s_4244_);
v___x_4258_ = lean_box(0);
v_isShared_4259_ = v_isSharedCheck_4277_;
goto v_resetjp_4257_;
}
v_resetjp_4257_:
{
lean_object* v_vars_4260_; lean_object* v_varMap_4261_; lean_object* v_denote_4262_; lean_object* v_natCastSet_4263_; lean_object* v_natCasts_4264_; uint8_t v_hasIntCast_4265_; lean_object* v___x_4267_; uint8_t v_isShared_4268_; uint8_t v_isSharedCheck_4276_; 
v_vars_4260_ = lean_ctor_get(v_toRingState_4245_, 0);
v_varMap_4261_ = lean_ctor_get(v_toRingState_4245_, 1);
v_denote_4262_ = lean_ctor_get(v_toRingState_4245_, 2);
v_natCastSet_4263_ = lean_ctor_get(v_toRingState_4245_, 3);
v_natCasts_4264_ = lean_ctor_get(v_toRingState_4245_, 4);
v_hasIntCast_4265_ = lean_ctor_get_uint8(v_toRingState_4245_, sizeof(void*)*5);
v_isSharedCheck_4276_ = !lean_is_exclusive(v_toRingState_4245_);
if (v_isSharedCheck_4276_ == 0)
{
v___x_4267_ = v_toRingState_4245_;
v_isShared_4268_ = v_isSharedCheck_4276_;
goto v_resetjp_4266_;
}
else
{
lean_inc(v_natCasts_4264_);
lean_inc(v_natCastSet_4263_);
lean_inc(v_denote_4262_);
lean_inc(v_varMap_4261_);
lean_inc(v_vars_4260_);
lean_dec(v_toRingState_4245_);
v___x_4267_ = lean_box(0);
v_isShared_4268_ = v_isSharedCheck_4276_;
goto v_resetjp_4266_;
}
v_resetjp_4266_:
{
lean_object* v___x_4269_; lean_object* v___x_4271_; 
v___x_4269_ = l_Lean_PersistentArray_push___redArg(v_natCasts_4264_, v_e_4243_);
if (v_isShared_4268_ == 0)
{
lean_ctor_set(v___x_4267_, 4, v___x_4269_);
v___x_4271_ = v___x_4267_;
goto v_reusejp_4270_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v_vars_4260_);
lean_ctor_set(v_reuseFailAlloc_4275_, 1, v_varMap_4261_);
lean_ctor_set(v_reuseFailAlloc_4275_, 2, v_denote_4262_);
lean_ctor_set(v_reuseFailAlloc_4275_, 3, v_natCastSet_4263_);
lean_ctor_set(v_reuseFailAlloc_4275_, 4, v___x_4269_);
lean_ctor_set_uint8(v_reuseFailAlloc_4275_, sizeof(void*)*5, v_hasIntCast_4265_);
v___x_4271_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4270_;
}
v_reusejp_4270_:
{
lean_object* v___x_4273_; 
if (v_isShared_4259_ == 0)
{
lean_ctor_set(v___x_4258_, 0, v___x_4271_);
v___x_4273_ = v___x_4258_;
goto v_reusejp_4272_;
}
else
{
lean_object* v_reuseFailAlloc_4274_; 
v_reuseFailAlloc_4274_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4274_, 0, v___x_4271_);
lean_ctor_set(v_reuseFailAlloc_4274_, 1, v_denoteEntries_4246_);
lean_ctor_set(v_reuseFailAlloc_4274_, 2, v_nextId_4247_);
lean_ctor_set(v_reuseFailAlloc_4274_, 3, v_steps_4248_);
lean_ctor_set(v_reuseFailAlloc_4274_, 4, v_queue_4249_);
lean_ctor_set(v_reuseFailAlloc_4274_, 5, v_basis_4250_);
lean_ctor_set(v_reuseFailAlloc_4274_, 6, v_diseqs_4251_);
lean_ctor_set(v_reuseFailAlloc_4274_, 7, v_invSet_4253_);
lean_ctor_set(v_reuseFailAlloc_4274_, 8, v_powIdentityVarCount_4254_);
lean_ctor_set(v_reuseFailAlloc_4274_, 9, v_numEq0_x3f_4255_);
lean_ctor_set_uint8(v_reuseFailAlloc_4274_, sizeof(void*)*10, v_recheck_4252_);
lean_ctor_set_uint8(v_reuseFailAlloc_4274_, sizeof(void*)*10 + 1, v_numEq0Updated_4256_);
v___x_4273_ = v_reuseFailAlloc_4274_;
goto v_reusejp_4272_;
}
v_reusejp_4272_:
{
return v___x_4273_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(lean_object* v_____do__lift_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_, lean_object* v___y_4288_, lean_object* v___y_4289_){
_start:
{
lean_object* v_toRingState_4291_; lean_object* v___x_4292_; 
v_toRingState_4291_ = lean_ctor_get(v_____do__lift_4278_, 0);
lean_inc_ref(v_toRingState_4291_);
v___x_4292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4292_, 0, v_toRingState_4291_);
return v___x_4292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0___boxed(lean_object* v_____do__lift_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_){
_start:
{
lean_object* v_res_4306_; 
v_res_4306_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_____do__lift_4293_, v___y_4294_, v___y_4295_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_);
lean_dec(v___y_4304_);
lean_dec_ref(v___y_4303_);
lean_dec(v___y_4302_);
lean_dec_ref(v___y_4301_);
lean_dec(v___y_4300_);
lean_dec_ref(v___y_4299_);
lean_dec(v___y_4298_);
lean_dec_ref(v___y_4297_);
lean_dec(v___y_4296_);
lean_dec(v___y_4295_);
lean_dec_ref(v___y_4294_);
lean_dec_ref(v_____do__lift_4293_);
return v_res_4306_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(lean_object* v___x_4307_, lean_object* v_a_4308_, lean_object* v_as_4309_, size_t v_i_4310_, size_t v_stop_4311_, lean_object* v_b_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_){
_start:
{
uint8_t v___x_4321_; 
v___x_4321_ = lean_usize_dec_eq(v_i_4310_, v_stop_4311_);
if (v___x_4321_ == 0)
{
lean_object* v___x_4322_; lean_object* v___x_4323_; 
v___x_4322_ = lean_array_uget_borrowed(v_as_4309_, v_i_4310_);
lean_inc(v___x_4322_);
lean_inc_ref(v_a_4308_);
lean_inc_ref(v___x_4307_);
v___x_4323_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v___x_4307_, v_a_4308_, v___x_4322_, v___y_4313_, v___y_4314_, v___y_4315_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_);
if (lean_obj_tag(v___x_4323_) == 0)
{
lean_object* v_a_4324_; size_t v___x_4325_; size_t v___x_4326_; 
v_a_4324_ = lean_ctor_get(v___x_4323_, 0);
lean_inc(v_a_4324_);
lean_dec_ref_known(v___x_4323_, 1);
v___x_4325_ = ((size_t)1ULL);
v___x_4326_ = lean_usize_add(v_i_4310_, v___x_4325_);
v_i_4310_ = v___x_4326_;
v_b_4312_ = v_a_4324_;
goto _start;
}
else
{
lean_dec_ref(v_a_4308_);
lean_dec_ref(v___x_4307_);
return v___x_4323_;
}
}
else
{
lean_object* v___x_4328_; 
lean_dec_ref(v_a_4308_);
lean_dec_ref(v___x_4307_);
v___x_4328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4328_, 0, v_b_4312_);
return v___x_4328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg___boxed(lean_object* v___x_4329_, lean_object* v_a_4330_, lean_object* v_as_4331_, lean_object* v_i_4332_, lean_object* v_stop_4333_, lean_object* v_b_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_){
_start:
{
size_t v_i_boxed_4343_; size_t v_stop_boxed_4344_; lean_object* v_res_4345_; 
v_i_boxed_4343_ = lean_unbox_usize(v_i_4332_);
lean_dec(v_i_4332_);
v_stop_boxed_4344_ = lean_unbox_usize(v_stop_4333_);
lean_dec(v_stop_4333_);
v_res_4345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4329_, v_a_4330_, v_as_4331_, v_i_boxed_4343_, v_stop_boxed_4344_, v_b_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_, v___y_4341_);
lean_dec(v___y_4341_);
lean_dec_ref(v___y_4340_);
lean_dec(v___y_4339_);
lean_dec_ref(v___y_4338_);
lean_dec(v___y_4337_);
lean_dec_ref(v___y_4336_);
lean_dec(v___y_4335_);
lean_dec_ref(v_as_4331_);
return v_res_4345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(lean_object* v___x_4346_, lean_object* v_a_4347_, lean_object* v_x_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_){
_start:
{
if (lean_obj_tag(v_x_4348_) == 0)
{
lean_object* v_cs_4361_; lean_object* v___x_4363_; uint8_t v_isShared_4364_; uint8_t v_isSharedCheck_4375_; 
v_cs_4361_ = lean_ctor_get(v_x_4348_, 0);
v_isSharedCheck_4375_ = !lean_is_exclusive(v_x_4348_);
if (v_isSharedCheck_4375_ == 0)
{
v___x_4363_ = v_x_4348_;
v_isShared_4364_ = v_isSharedCheck_4375_;
goto v_resetjp_4362_;
}
else
{
lean_inc(v_cs_4361_);
lean_dec(v_x_4348_);
v___x_4363_ = lean_box(0);
v_isShared_4364_ = v_isSharedCheck_4375_;
goto v_resetjp_4362_;
}
v_resetjp_4362_:
{
lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; uint8_t v___x_4368_; 
v___x_4365_ = lean_unsigned_to_nat(0u);
v___x_4366_ = lean_array_get_size(v_cs_4361_);
v___x_4367_ = lean_box(0);
v___x_4368_ = lean_nat_dec_lt(v___x_4365_, v___x_4366_);
if (v___x_4368_ == 0)
{
lean_object* v___x_4370_; 
lean_dec_ref(v_cs_4361_);
lean_dec_ref(v_a_4347_);
lean_dec_ref(v___x_4346_);
if (v_isShared_4364_ == 0)
{
lean_ctor_set(v___x_4363_, 0, v___x_4367_);
v___x_4370_ = v___x_4363_;
goto v_reusejp_4369_;
}
else
{
lean_object* v_reuseFailAlloc_4371_; 
v_reuseFailAlloc_4371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4371_, 0, v___x_4367_);
v___x_4370_ = v_reuseFailAlloc_4371_;
goto v_reusejp_4369_;
}
v_reusejp_4369_:
{
return v___x_4370_;
}
}
else
{
size_t v___x_4372_; size_t v___x_4373_; lean_object* v___x_4374_; 
lean_del_object(v___x_4363_);
v___x_4372_ = ((size_t)0ULL);
v___x_4373_ = lean_usize_of_nat(v___x_4366_);
v___x_4374_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_4346_, v_a_4347_, v_cs_4361_, v___x_4372_, v___x_4373_, v___x_4367_, v___y_4349_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_, v___y_4359_);
lean_dec_ref(v_cs_4361_);
return v___x_4374_;
}
}
}
else
{
lean_object* v_vs_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4390_; 
v_vs_4376_ = lean_ctor_get(v_x_4348_, 0);
v_isSharedCheck_4390_ = !lean_is_exclusive(v_x_4348_);
if (v_isSharedCheck_4390_ == 0)
{
v___x_4378_ = v_x_4348_;
v_isShared_4379_ = v_isSharedCheck_4390_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_vs_4376_);
lean_dec(v_x_4348_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4390_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; uint8_t v___x_4383_; 
v___x_4380_ = lean_unsigned_to_nat(0u);
v___x_4381_ = lean_array_get_size(v_vs_4376_);
v___x_4382_ = lean_box(0);
v___x_4383_ = lean_nat_dec_lt(v___x_4380_, v___x_4381_);
if (v___x_4383_ == 0)
{
lean_object* v___x_4385_; 
lean_dec_ref(v_vs_4376_);
lean_dec_ref(v_a_4347_);
lean_dec_ref(v___x_4346_);
if (v_isShared_4379_ == 0)
{
lean_ctor_set_tag(v___x_4378_, 0);
lean_ctor_set(v___x_4378_, 0, v___x_4382_);
v___x_4385_ = v___x_4378_;
goto v_reusejp_4384_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v___x_4382_);
v___x_4385_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4384_;
}
v_reusejp_4384_:
{
return v___x_4385_;
}
}
else
{
size_t v___x_4387_; size_t v___x_4388_; lean_object* v___x_4389_; 
lean_del_object(v___x_4378_);
v___x_4387_ = ((size_t)0ULL);
v___x_4388_ = lean_usize_of_nat(v___x_4381_);
v___x_4389_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4346_, v_a_4347_, v_vs_4376_, v___x_4387_, v___x_4388_, v___x_4382_, v___y_4350_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_, v___y_4359_);
lean_dec_ref(v_vs_4376_);
return v___x_4389_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(lean_object* v___x_4391_, lean_object* v_a_4392_, lean_object* v_as_4393_, size_t v_i_4394_, size_t v_stop_4395_, lean_object* v_b_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_){
_start:
{
uint8_t v___x_4409_; 
v___x_4409_ = lean_usize_dec_eq(v_i_4394_, v_stop_4395_);
if (v___x_4409_ == 0)
{
lean_object* v___x_4410_; lean_object* v___x_4411_; 
v___x_4410_ = lean_array_uget_borrowed(v_as_4393_, v_i_4394_);
lean_inc(v___x_4410_);
lean_inc_ref(v_a_4392_);
lean_inc_ref(v___x_4391_);
v___x_4411_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_4391_, v_a_4392_, v___x_4410_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_);
if (lean_obj_tag(v___x_4411_) == 0)
{
lean_object* v_a_4412_; size_t v___x_4413_; size_t v___x_4414_; 
v_a_4412_ = lean_ctor_get(v___x_4411_, 0);
lean_inc(v_a_4412_);
lean_dec_ref_known(v___x_4411_, 1);
v___x_4413_ = ((size_t)1ULL);
v___x_4414_ = lean_usize_add(v_i_4394_, v___x_4413_);
v_i_4394_ = v___x_4414_;
v_b_4396_ = v_a_4412_;
goto _start;
}
else
{
lean_dec_ref(v_a_4392_);
lean_dec_ref(v___x_4391_);
return v___x_4411_;
}
}
else
{
lean_object* v___x_4416_; 
lean_dec_ref(v_a_4392_);
lean_dec_ref(v___x_4391_);
v___x_4416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4416_, 0, v_b_4396_);
return v___x_4416_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15___boxed(lean_object** _args){
lean_object* v___x_4417_ = _args[0];
lean_object* v_a_4418_ = _args[1];
lean_object* v_as_4419_ = _args[2];
lean_object* v_i_4420_ = _args[3];
lean_object* v_stop_4421_ = _args[4];
lean_object* v_b_4422_ = _args[5];
lean_object* v___y_4423_ = _args[6];
lean_object* v___y_4424_ = _args[7];
lean_object* v___y_4425_ = _args[8];
lean_object* v___y_4426_ = _args[9];
lean_object* v___y_4427_ = _args[10];
lean_object* v___y_4428_ = _args[11];
lean_object* v___y_4429_ = _args[12];
lean_object* v___y_4430_ = _args[13];
lean_object* v___y_4431_ = _args[14];
lean_object* v___y_4432_ = _args[15];
lean_object* v___y_4433_ = _args[16];
lean_object* v___y_4434_ = _args[17];
_start:
{
size_t v_i_boxed_4435_; size_t v_stop_boxed_4436_; lean_object* v_res_4437_; 
v_i_boxed_4435_ = lean_unbox_usize(v_i_4420_);
lean_dec(v_i_4420_);
v_stop_boxed_4436_ = lean_unbox_usize(v_stop_4421_);
lean_dec(v_stop_4421_);
v_res_4437_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_4417_, v_a_4418_, v_as_4419_, v_i_boxed_4435_, v_stop_boxed_4436_, v_b_4422_, v___y_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_, v___y_4429_, v___y_4430_, v___y_4431_, v___y_4432_, v___y_4433_);
lean_dec(v___y_4433_);
lean_dec_ref(v___y_4432_);
lean_dec(v___y_4431_);
lean_dec_ref(v___y_4430_);
lean_dec(v___y_4429_);
lean_dec_ref(v___y_4428_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec(v___y_4425_);
lean_dec(v___y_4424_);
lean_dec_ref(v___y_4423_);
lean_dec_ref(v_as_4419_);
return v_res_4437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14___boxed(lean_object* v___x_4438_, lean_object* v_a_4439_, lean_object* v_x_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_){
_start:
{
lean_object* v_res_4453_; 
v_res_4453_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_4438_, v_a_4439_, v_x_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_);
lean_dec(v___y_4451_);
lean_dec_ref(v___y_4450_);
lean_dec(v___y_4449_);
lean_dec_ref(v___y_4448_);
lean_dec(v___y_4447_);
lean_dec_ref(v___y_4446_);
lean_dec(v___y_4445_);
lean_dec_ref(v___y_4444_);
lean_dec(v___y_4443_);
lean_dec(v___y_4442_);
lean_dec_ref(v___y_4441_);
return v_res_4453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(lean_object* v___x_4454_, lean_object* v_a_4455_, lean_object* v_x_4456_, size_t v_x_4457_, size_t v_x_4458_, lean_object* v___y_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_){
_start:
{
if (lean_obj_tag(v_x_4456_) == 0)
{
lean_object* v_cs_4471_; lean_object* v___x_4472_; size_t v___x_4473_; lean_object* v_j_4474_; lean_object* v___x_4475_; size_t v___x_4476_; size_t v___x_4477_; size_t v___x_4478_; size_t v___x_4479_; size_t v___x_4480_; size_t v___x_4481_; lean_object* v___x_4482_; 
v_cs_4471_ = lean_ctor_get(v_x_4456_, 0);
lean_inc_ref(v_cs_4471_);
lean_dec_ref_known(v_x_4456_, 1);
v___x_4472_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__16___closed__0);
v___x_4473_ = lean_usize_shift_right(v_x_4457_, v_x_4458_);
v_j_4474_ = lean_usize_to_nat(v___x_4473_);
v___x_4475_ = lean_array_get_borrowed(v___x_4472_, v_cs_4471_, v_j_4474_);
v___x_4476_ = ((size_t)1ULL);
v___x_4477_ = lean_usize_shift_left(v___x_4476_, v_x_4458_);
v___x_4478_ = lean_usize_sub(v___x_4477_, v___x_4476_);
v___x_4479_ = lean_usize_land(v_x_4457_, v___x_4478_);
v___x_4480_ = ((size_t)5ULL);
v___x_4481_ = lean_usize_sub(v_x_4458_, v___x_4480_);
lean_inc(v___x_4475_);
lean_inc_ref(v_a_4455_);
lean_inc_ref(v___x_4454_);
v___x_4482_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_4454_, v_a_4455_, v___x_4475_, v___x_4479_, v___x_4481_, v___y_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
if (lean_obj_tag(v___x_4482_) == 0)
{
lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4497_; 
v_isSharedCheck_4497_ = !lean_is_exclusive(v___x_4482_);
if (v_isSharedCheck_4497_ == 0)
{
lean_object* v_unused_4498_; 
v_unused_4498_ = lean_ctor_get(v___x_4482_, 0);
lean_dec(v_unused_4498_);
v___x_4484_ = v___x_4482_;
v_isShared_4485_ = v_isSharedCheck_4497_;
goto v_resetjp_4483_;
}
else
{
lean_dec(v___x_4482_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4497_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4489_; uint8_t v___x_4490_; 
v___x_4486_ = lean_unsigned_to_nat(1u);
v___x_4487_ = lean_nat_add(v_j_4474_, v___x_4486_);
lean_dec(v_j_4474_);
v___x_4488_ = lean_array_get_size(v_cs_4471_);
v___x_4489_ = lean_box(0);
v___x_4490_ = lean_nat_dec_lt(v___x_4487_, v___x_4488_);
if (v___x_4490_ == 0)
{
lean_object* v___x_4492_; 
lean_dec(v___x_4487_);
lean_dec_ref(v_cs_4471_);
lean_dec_ref(v_a_4455_);
lean_dec_ref(v___x_4454_);
if (v_isShared_4485_ == 0)
{
lean_ctor_set(v___x_4484_, 0, v___x_4489_);
v___x_4492_ = v___x_4484_;
goto v_reusejp_4491_;
}
else
{
lean_object* v_reuseFailAlloc_4493_; 
v_reuseFailAlloc_4493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4493_, 0, v___x_4489_);
v___x_4492_ = v_reuseFailAlloc_4493_;
goto v_reusejp_4491_;
}
v_reusejp_4491_:
{
return v___x_4492_;
}
}
else
{
size_t v___x_4494_; size_t v___x_4495_; lean_object* v___x_4496_; 
lean_del_object(v___x_4484_);
v___x_4494_ = lean_usize_of_nat(v___x_4487_);
lean_dec(v___x_4487_);
v___x_4495_ = lean_usize_of_nat(v___x_4488_);
v___x_4496_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__15(v___x_4454_, v_a_4455_, v_cs_4471_, v___x_4494_, v___x_4495_, v___x_4489_, v___y_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
lean_dec_ref(v_cs_4471_);
return v___x_4496_;
}
}
}
else
{
lean_dec(v_j_4474_);
lean_dec_ref(v_cs_4471_);
lean_dec_ref(v_a_4455_);
lean_dec_ref(v___x_4454_);
return v___x_4482_;
}
}
else
{
lean_object* v_vs_4499_; lean_object* v___x_4501_; uint8_t v_isShared_4502_; uint8_t v_isSharedCheck_4513_; 
v_vs_4499_ = lean_ctor_get(v_x_4456_, 0);
v_isSharedCheck_4513_ = !lean_is_exclusive(v_x_4456_);
if (v_isSharedCheck_4513_ == 0)
{
v___x_4501_ = v_x_4456_;
v_isShared_4502_ = v_isSharedCheck_4513_;
goto v_resetjp_4500_;
}
else
{
lean_inc(v_vs_4499_);
lean_dec(v_x_4456_);
v___x_4501_ = lean_box(0);
v_isShared_4502_ = v_isSharedCheck_4513_;
goto v_resetjp_4500_;
}
v_resetjp_4500_:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; uint8_t v___x_4506_; 
v___x_4503_ = lean_usize_to_nat(v_x_4457_);
v___x_4504_ = lean_array_get_size(v_vs_4499_);
v___x_4505_ = lean_box(0);
v___x_4506_ = lean_nat_dec_lt(v___x_4503_, v___x_4504_);
if (v___x_4506_ == 0)
{
lean_object* v___x_4508_; 
lean_dec(v___x_4503_);
lean_dec_ref(v_vs_4499_);
lean_dec_ref(v_a_4455_);
lean_dec_ref(v___x_4454_);
if (v_isShared_4502_ == 0)
{
lean_ctor_set_tag(v___x_4501_, 0);
lean_ctor_set(v___x_4501_, 0, v___x_4505_);
v___x_4508_ = v___x_4501_;
goto v_reusejp_4507_;
}
else
{
lean_object* v_reuseFailAlloc_4509_; 
v_reuseFailAlloc_4509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4509_, 0, v___x_4505_);
v___x_4508_ = v_reuseFailAlloc_4509_;
goto v_reusejp_4507_;
}
v_reusejp_4507_:
{
return v___x_4508_;
}
}
else
{
size_t v___x_4510_; size_t v___x_4511_; lean_object* v___x_4512_; 
lean_del_object(v___x_4501_);
v___x_4510_ = lean_usize_of_nat(v___x_4503_);
lean_dec(v___x_4503_);
v___x_4511_ = lean_usize_of_nat(v___x_4504_);
v___x_4512_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4454_, v_a_4455_, v_vs_4499_, v___x_4510_, v___x_4511_, v___x_4505_, v___y_4460_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
lean_dec_ref(v_vs_4499_);
return v___x_4512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8___boxed(lean_object** _args){
lean_object* v___x_4514_ = _args[0];
lean_object* v_a_4515_ = _args[1];
lean_object* v_x_4516_ = _args[2];
lean_object* v_x_4517_ = _args[3];
lean_object* v_x_4518_ = _args[4];
lean_object* v___y_4519_ = _args[5];
lean_object* v___y_4520_ = _args[6];
lean_object* v___y_4521_ = _args[7];
lean_object* v___y_4522_ = _args[8];
lean_object* v___y_4523_ = _args[9];
lean_object* v___y_4524_ = _args[10];
lean_object* v___y_4525_ = _args[11];
lean_object* v___y_4526_ = _args[12];
lean_object* v___y_4527_ = _args[13];
lean_object* v___y_4528_ = _args[14];
lean_object* v___y_4529_ = _args[15];
lean_object* v___y_4530_ = _args[16];
_start:
{
size_t v_x_133290__boxed_4531_; size_t v_x_133291__boxed_4532_; lean_object* v_res_4533_; 
v_x_133290__boxed_4531_ = lean_unbox_usize(v_x_4517_);
lean_dec(v_x_4517_);
v_x_133291__boxed_4532_ = lean_unbox_usize(v_x_4518_);
lean_dec(v_x_4518_);
v_res_4533_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_4514_, v_a_4515_, v_x_4516_, v_x_133290__boxed_4531_, v_x_133291__boxed_4532_, v___y_4519_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_);
lean_dec(v___y_4529_);
lean_dec_ref(v___y_4528_);
lean_dec(v___y_4527_);
lean_dec_ref(v___y_4526_);
lean_dec(v___y_4525_);
lean_dec_ref(v___y_4524_);
lean_dec(v___y_4523_);
lean_dec_ref(v___y_4522_);
lean_dec(v___y_4521_);
lean_dec(v___y_4520_);
lean_dec_ref(v___y_4519_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(lean_object* v___x_4534_, lean_object* v_a_4535_, lean_object* v_t_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_){
_start:
{
lean_object* v_root_4549_; lean_object* v_tail_4550_; lean_object* v___x_4551_; 
v_root_4549_ = lean_ctor_get(v_t_4536_, 0);
lean_inc_ref(v_root_4549_);
v_tail_4550_ = lean_ctor_get(v_t_4536_, 1);
lean_inc_ref(v_tail_4550_);
lean_dec_ref(v_t_4536_);
lean_inc_ref(v_a_4535_);
lean_inc_ref(v___x_4534_);
v___x_4551_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8_spec__14(v___x_4534_, v_a_4535_, v_root_4549_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_);
if (lean_obj_tag(v___x_4551_) == 0)
{
lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4565_; 
v_isSharedCheck_4565_ = !lean_is_exclusive(v___x_4551_);
if (v_isSharedCheck_4565_ == 0)
{
lean_object* v_unused_4566_; 
v_unused_4566_ = lean_ctor_get(v___x_4551_, 0);
lean_dec(v_unused_4566_);
v___x_4553_ = v___x_4551_;
v_isShared_4554_ = v_isSharedCheck_4565_;
goto v_resetjp_4552_;
}
else
{
lean_dec(v___x_4551_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4565_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; uint8_t v___x_4558_; 
v___x_4555_ = lean_unsigned_to_nat(0u);
v___x_4556_ = lean_array_get_size(v_tail_4550_);
v___x_4557_ = lean_box(0);
v___x_4558_ = lean_nat_dec_lt(v___x_4555_, v___x_4556_);
if (v___x_4558_ == 0)
{
lean_object* v___x_4560_; 
lean_dec_ref(v_tail_4550_);
lean_dec_ref(v_a_4535_);
lean_dec_ref(v___x_4534_);
if (v_isShared_4554_ == 0)
{
lean_ctor_set(v___x_4553_, 0, v___x_4557_);
v___x_4560_ = v___x_4553_;
goto v_reusejp_4559_;
}
else
{
lean_object* v_reuseFailAlloc_4561_; 
v_reuseFailAlloc_4561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4561_, 0, v___x_4557_);
v___x_4560_ = v_reuseFailAlloc_4561_;
goto v_reusejp_4559_;
}
v_reusejp_4559_:
{
return v___x_4560_;
}
}
else
{
size_t v___x_4562_; size_t v___x_4563_; lean_object* v___x_4564_; 
lean_del_object(v___x_4553_);
v___x_4562_ = ((size_t)0ULL);
v___x_4563_ = lean_usize_of_nat(v___x_4556_);
v___x_4564_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4534_, v_a_4535_, v_tail_4550_, v___x_4562_, v___x_4563_, v___x_4557_, v___y_4538_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_);
lean_dec_ref(v_tail_4550_);
return v___x_4564_;
}
}
}
else
{
lean_dec_ref(v_tail_4550_);
lean_dec_ref(v_a_4535_);
lean_dec_ref(v___x_4534_);
return v___x_4551_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10___boxed(lean_object* v___x_4567_, lean_object* v_a_4568_, lean_object* v_t_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_){
_start:
{
lean_object* v_res_4582_; 
v_res_4582_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(v___x_4567_, v_a_4568_, v_t_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_, v___y_4579_, v___y_4580_);
lean_dec(v___y_4580_);
lean_dec_ref(v___y_4579_);
lean_dec(v___y_4578_);
lean_dec_ref(v___y_4577_);
lean_dec(v___y_4576_);
lean_dec_ref(v___y_4575_);
lean_dec(v___y_4574_);
lean_dec_ref(v___y_4573_);
lean_dec(v___y_4572_);
lean_dec(v___y_4571_);
lean_dec_ref(v___y_4570_);
return v_res_4582_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(lean_object* v___x_4583_, lean_object* v_a_4584_, lean_object* v_t_4585_, lean_object* v_start_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_, lean_object* v___y_4597_){
_start:
{
lean_object* v___x_4599_; uint8_t v___x_4600_; 
v___x_4599_ = lean_unsigned_to_nat(0u);
v___x_4600_ = lean_nat_dec_eq(v_start_4586_, v___x_4599_);
if (v___x_4600_ == 0)
{
lean_object* v_root_4601_; lean_object* v_tail_4602_; size_t v_shift_4603_; lean_object* v_tailOff_4604_; uint8_t v___x_4605_; 
v_root_4601_ = lean_ctor_get(v_t_4585_, 0);
lean_inc_ref(v_root_4601_);
v_tail_4602_ = lean_ctor_get(v_t_4585_, 1);
lean_inc_ref(v_tail_4602_);
v_shift_4603_ = lean_ctor_get_usize(v_t_4585_, 4);
v_tailOff_4604_ = lean_ctor_get(v_t_4585_, 3);
lean_inc(v_tailOff_4604_);
lean_dec_ref(v_t_4585_);
v___x_4605_ = lean_nat_dec_le(v_tailOff_4604_, v_start_4586_);
if (v___x_4605_ == 0)
{
size_t v___x_4606_; lean_object* v___x_4607_; 
lean_dec(v_tailOff_4604_);
v___x_4606_ = lean_usize_of_nat(v_start_4586_);
lean_inc_ref(v_a_4584_);
lean_inc_ref(v___x_4583_);
v___x_4607_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__8(v___x_4583_, v_a_4584_, v_root_4601_, v___x_4606_, v_shift_4603_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_);
if (lean_obj_tag(v___x_4607_) == 0)
{
lean_object* v___x_4609_; uint8_t v_isShared_4610_; uint8_t v_isSharedCheck_4620_; 
v_isSharedCheck_4620_ = !lean_is_exclusive(v___x_4607_);
if (v_isSharedCheck_4620_ == 0)
{
lean_object* v_unused_4621_; 
v_unused_4621_ = lean_ctor_get(v___x_4607_, 0);
lean_dec(v_unused_4621_);
v___x_4609_ = v___x_4607_;
v_isShared_4610_ = v_isSharedCheck_4620_;
goto v_resetjp_4608_;
}
else
{
lean_dec(v___x_4607_);
v___x_4609_ = lean_box(0);
v_isShared_4610_ = v_isSharedCheck_4620_;
goto v_resetjp_4608_;
}
v_resetjp_4608_:
{
lean_object* v___x_4611_; lean_object* v___x_4612_; uint8_t v___x_4613_; 
v___x_4611_ = lean_array_get_size(v_tail_4602_);
v___x_4612_ = lean_box(0);
v___x_4613_ = lean_nat_dec_lt(v___x_4599_, v___x_4611_);
if (v___x_4613_ == 0)
{
lean_object* v___x_4615_; 
lean_dec_ref(v_tail_4602_);
lean_dec_ref(v_a_4584_);
lean_dec_ref(v___x_4583_);
if (v_isShared_4610_ == 0)
{
lean_ctor_set(v___x_4609_, 0, v___x_4612_);
v___x_4615_ = v___x_4609_;
goto v_reusejp_4614_;
}
else
{
lean_object* v_reuseFailAlloc_4616_; 
v_reuseFailAlloc_4616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4616_, 0, v___x_4612_);
v___x_4615_ = v_reuseFailAlloc_4616_;
goto v_reusejp_4614_;
}
v_reusejp_4614_:
{
return v___x_4615_;
}
}
else
{
size_t v___x_4617_; size_t v___x_4618_; lean_object* v___x_4619_; 
lean_del_object(v___x_4609_);
v___x_4617_ = ((size_t)0ULL);
v___x_4618_ = lean_usize_of_nat(v___x_4611_);
v___x_4619_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4583_, v_a_4584_, v_tail_4602_, v___x_4617_, v___x_4618_, v___x_4612_, v___y_4588_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_);
lean_dec_ref(v_tail_4602_);
return v___x_4619_;
}
}
}
else
{
lean_dec_ref(v_tail_4602_);
lean_dec_ref(v_a_4584_);
lean_dec_ref(v___x_4583_);
return v___x_4607_;
}
}
else
{
lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___x_4624_; uint8_t v___x_4625_; 
lean_dec_ref(v_root_4601_);
v___x_4622_ = lean_nat_sub(v_start_4586_, v_tailOff_4604_);
lean_dec(v_tailOff_4604_);
v___x_4623_ = lean_array_get_size(v_tail_4602_);
v___x_4624_ = lean_box(0);
v___x_4625_ = lean_nat_dec_lt(v___x_4622_, v___x_4623_);
if (v___x_4625_ == 0)
{
lean_object* v___x_4626_; 
lean_dec(v___x_4622_);
lean_dec_ref(v_tail_4602_);
lean_dec_ref(v_a_4584_);
lean_dec_ref(v___x_4583_);
v___x_4626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4626_, 0, v___x_4624_);
return v___x_4626_;
}
else
{
size_t v___x_4627_; size_t v___x_4628_; lean_object* v___x_4629_; 
v___x_4627_ = lean_usize_of_nat(v___x_4622_);
lean_dec(v___x_4622_);
v___x_4628_ = lean_usize_of_nat(v___x_4623_);
v___x_4629_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_4583_, v_a_4584_, v_tail_4602_, v___x_4627_, v___x_4628_, v___x_4624_, v___y_4588_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_);
lean_dec_ref(v_tail_4602_);
return v___x_4629_;
}
}
}
else
{
lean_object* v___x_4630_; 
v___x_4630_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__10(v___x_4583_, v_a_4584_, v_t_4585_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_);
return v___x_4630_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4___boxed(lean_object* v___x_4631_, lean_object* v_a_4632_, lean_object* v_t_4633_, lean_object* v_start_4634_, lean_object* v___y_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_, lean_object* v___y_4646_){
_start:
{
lean_object* v_res_4647_; 
v_res_4647_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(v___x_4631_, v_a_4632_, v_t_4633_, v_start_4634_, v___y_4635_, v___y_4636_, v___y_4637_, v___y_4638_, v___y_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_);
lean_dec(v___y_4645_);
lean_dec_ref(v___y_4644_);
lean_dec(v___y_4643_);
lean_dec_ref(v___y_4642_);
lean_dec(v___y_4641_);
lean_dec_ref(v___y_4640_);
lean_dec(v___y_4639_);
lean_dec_ref(v___y_4638_);
lean_dec(v___y_4637_);
lean_dec(v___y_4636_);
lean_dec_ref(v___y_4635_);
lean_dec(v_start_4634_);
return v_res_4647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1(lean_object* v_e_4648_, lean_object* v_s_4649_){
_start:
{
lean_object* v_toRingState_4650_; lean_object* v_denoteEntries_4651_; lean_object* v_nextId_4652_; lean_object* v_steps_4653_; lean_object* v_queue_4654_; lean_object* v_basis_4655_; lean_object* v_diseqs_4656_; uint8_t v_recheck_4657_; lean_object* v_invSet_4658_; lean_object* v_powIdentityVarCount_4659_; lean_object* v_numEq0_x3f_4660_; uint8_t v_numEq0Updated_4661_; lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4683_; 
v_toRingState_4650_ = lean_ctor_get(v_s_4649_, 0);
v_denoteEntries_4651_ = lean_ctor_get(v_s_4649_, 1);
v_nextId_4652_ = lean_ctor_get(v_s_4649_, 2);
v_steps_4653_ = lean_ctor_get(v_s_4649_, 3);
v_queue_4654_ = lean_ctor_get(v_s_4649_, 4);
v_basis_4655_ = lean_ctor_get(v_s_4649_, 5);
v_diseqs_4656_ = lean_ctor_get(v_s_4649_, 6);
v_recheck_4657_ = lean_ctor_get_uint8(v_s_4649_, sizeof(void*)*10);
v_invSet_4658_ = lean_ctor_get(v_s_4649_, 7);
v_powIdentityVarCount_4659_ = lean_ctor_get(v_s_4649_, 8);
v_numEq0_x3f_4660_ = lean_ctor_get(v_s_4649_, 9);
v_numEq0Updated_4661_ = lean_ctor_get_uint8(v_s_4649_, sizeof(void*)*10 + 1);
v_isSharedCheck_4683_ = !lean_is_exclusive(v_s_4649_);
if (v_isSharedCheck_4683_ == 0)
{
v___x_4663_ = v_s_4649_;
v_isShared_4664_ = v_isSharedCheck_4683_;
goto v_resetjp_4662_;
}
else
{
lean_inc(v_numEq0_x3f_4660_);
lean_inc(v_powIdentityVarCount_4659_);
lean_inc(v_invSet_4658_);
lean_inc(v_diseqs_4656_);
lean_inc(v_basis_4655_);
lean_inc(v_queue_4654_);
lean_inc(v_steps_4653_);
lean_inc(v_nextId_4652_);
lean_inc(v_denoteEntries_4651_);
lean_inc(v_toRingState_4650_);
lean_dec(v_s_4649_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4683_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v_vars_4665_; lean_object* v_varMap_4666_; lean_object* v_denote_4667_; lean_object* v_natCastSet_4668_; lean_object* v_natCasts_4669_; uint8_t v_hasIntCast_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4682_; 
v_vars_4665_ = lean_ctor_get(v_toRingState_4650_, 0);
v_varMap_4666_ = lean_ctor_get(v_toRingState_4650_, 1);
v_denote_4667_ = lean_ctor_get(v_toRingState_4650_, 2);
v_natCastSet_4668_ = lean_ctor_get(v_toRingState_4650_, 3);
v_natCasts_4669_ = lean_ctor_get(v_toRingState_4650_, 4);
v_hasIntCast_4670_ = lean_ctor_get_uint8(v_toRingState_4650_, sizeof(void*)*5);
v_isSharedCheck_4682_ = !lean_is_exclusive(v_toRingState_4650_);
if (v_isSharedCheck_4682_ == 0)
{
v___x_4672_ = v_toRingState_4650_;
v_isShared_4673_ = v_isSharedCheck_4682_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_natCasts_4669_);
lean_inc(v_natCastSet_4668_);
lean_inc(v_denote_4667_);
lean_inc(v_varMap_4666_);
lean_inc(v_vars_4665_);
lean_dec(v_toRingState_4650_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4682_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4677_; 
v___x_4674_ = lean_box(0);
v___x_4675_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_natCastSet_4668_, v_e_4648_, v___x_4674_);
if (v_isShared_4673_ == 0)
{
lean_ctor_set(v___x_4672_, 3, v___x_4675_);
v___x_4677_ = v___x_4672_;
goto v_reusejp_4676_;
}
else
{
lean_object* v_reuseFailAlloc_4681_; 
v_reuseFailAlloc_4681_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4681_, 0, v_vars_4665_);
lean_ctor_set(v_reuseFailAlloc_4681_, 1, v_varMap_4666_);
lean_ctor_set(v_reuseFailAlloc_4681_, 2, v_denote_4667_);
lean_ctor_set(v_reuseFailAlloc_4681_, 3, v___x_4675_);
lean_ctor_set(v_reuseFailAlloc_4681_, 4, v_natCasts_4669_);
lean_ctor_set_uint8(v_reuseFailAlloc_4681_, sizeof(void*)*5, v_hasIntCast_4670_);
v___x_4677_ = v_reuseFailAlloc_4681_;
goto v_reusejp_4676_;
}
v_reusejp_4676_:
{
lean_object* v___x_4679_; 
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 0, v___x_4677_);
v___x_4679_ = v___x_4663_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v___x_4677_);
lean_ctor_set(v_reuseFailAlloc_4680_, 1, v_denoteEntries_4651_);
lean_ctor_set(v_reuseFailAlloc_4680_, 2, v_nextId_4652_);
lean_ctor_set(v_reuseFailAlloc_4680_, 3, v_steps_4653_);
lean_ctor_set(v_reuseFailAlloc_4680_, 4, v_queue_4654_);
lean_ctor_set(v_reuseFailAlloc_4680_, 5, v_basis_4655_);
lean_ctor_set(v_reuseFailAlloc_4680_, 6, v_diseqs_4656_);
lean_ctor_set(v_reuseFailAlloc_4680_, 7, v_invSet_4658_);
lean_ctor_set(v_reuseFailAlloc_4680_, 8, v_powIdentityVarCount_4659_);
lean_ctor_set(v_reuseFailAlloc_4680_, 9, v_numEq0_x3f_4660_);
lean_ctor_set_uint8(v_reuseFailAlloc_4680_, sizeof(void*)*10, v_recheck_4657_);
lean_ctor_set_uint8(v_reuseFailAlloc_4680_, sizeof(void*)*10 + 1, v_numEq0Updated_4661_);
v___x_4679_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
return v___x_4679_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(lean_object* v_e_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_){
_start:
{
lean_object* v___f_4697_; lean_object* v___f_4698_; lean_object* v___x_4699_; 
lean_inc_ref_n(v_e_4684_, 3);
v___f_4697_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__1), 2, 1);
lean_closure_set(v___f_4697_, 0, v_e_4684_);
v___f_4698_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__2), 2, 1);
lean_closure_set(v___f_4698_, 0, v_e_4684_);
v___x_4699_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4684_, v___y_4693_);
if (lean_obj_tag(v___x_4699_) == 0)
{
lean_object* v_a_4700_; lean_object* v___x_4702_; uint8_t v_isShared_4703_; uint8_t v_isSharedCheck_4893_; 
v_a_4700_ = lean_ctor_get(v___x_4699_, 0);
v_isSharedCheck_4893_ = !lean_is_exclusive(v___x_4699_);
if (v_isSharedCheck_4893_ == 0)
{
v___x_4702_ = v___x_4699_;
v_isShared_4703_ = v_isSharedCheck_4893_;
goto v_resetjp_4701_;
}
else
{
lean_inc(v_a_4700_);
lean_dec(v___x_4699_);
v___x_4702_ = lean_box(0);
v_isShared_4703_ = v_isSharedCheck_4893_;
goto v_resetjp_4701_;
}
v_resetjp_4701_:
{
lean_object* v___x_4709_; uint8_t v___x_4710_; 
v___x_4709_ = l_Lean_Expr_cleanupAnnotations(v_a_4700_);
lean_dec(v_a_4700_);
v___x_4710_ = l_Lean_Expr_isApp(v___x_4709_);
if (v___x_4710_ == 0)
{
lean_dec_ref(v___x_4709_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
goto v___jp_4704_;
}
else
{
lean_object* v___x_4711_; uint8_t v___x_4712_; 
v___x_4711_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4709_);
v___x_4712_ = l_Lean_Expr_isApp(v___x_4711_);
if (v___x_4712_ == 0)
{
lean_dec_ref(v___x_4711_);
lean_dec_ref(v___x_4709_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
goto v___jp_4704_;
}
else
{
lean_object* v___x_4713_; uint8_t v___x_4714_; 
v___x_4713_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4711_);
v___x_4714_ = l_Lean_Expr_isApp(v___x_4713_);
if (v___x_4714_ == 0)
{
lean_dec_ref(v___x_4713_);
lean_dec_ref(v___x_4711_);
lean_dec_ref(v___x_4709_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
goto v___jp_4704_;
}
else
{
lean_object* v_arg_4715_; lean_object* v_arg_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; uint8_t v___x_4719_; 
v_arg_4715_ = lean_ctor_get(v___x_4709_, 1);
lean_inc_ref(v_arg_4715_);
lean_dec_ref(v___x_4709_);
v_arg_4716_ = lean_ctor_get(v___x_4711_, 1);
lean_inc_ref(v_arg_4716_);
lean_dec_ref(v___x_4711_);
v___x_4717_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4713_);
lean_dec_ref(v___x_4713_);
v___x_4718_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_4719_ = l_Lean_Expr_isConstOf(v___x_4717_, v___x_4718_);
if (v___x_4719_ == 0)
{
lean_object* v___x_4720_; uint8_t v___x_4721_; 
v___x_4720_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4721_ = l_Lean_Expr_isConstOf(v___x_4717_, v___x_4720_);
lean_dec_ref(v___x_4717_);
if (v___x_4721_ == 0)
{
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v_arg_4715_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
goto v___jp_4704_;
}
else
{
uint8_t v___x_4722_; 
lean_del_object(v___x_4702_);
v___x_4722_ = l_Lean_Meta_Sym_isNatValue(v_arg_4715_);
lean_dec_ref(v_arg_4715_);
if (v___x_4722_ == 0)
{
lean_object* v___x_4723_; 
v___x_4723_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4685_, v___y_4686_, v___y_4694_);
if (lean_obj_tag(v___x_4723_) == 0)
{
lean_object* v_a_4724_; lean_object* v___x_4725_; lean_object* v_a_4726_; lean_object* v___x_4728_; uint8_t v_isShared_4729_; uint8_t v_isSharedCheck_4795_; 
v_a_4724_ = lean_ctor_get(v___x_4723_, 0);
lean_inc(v_a_4724_);
lean_dec_ref_known(v___x_4723_, 1);
v___x_4725_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4724_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
lean_dec(v_a_4724_);
v_a_4726_ = lean_ctor_get(v___x_4725_, 0);
v_isSharedCheck_4795_ = !lean_is_exclusive(v___x_4725_);
if (v_isSharedCheck_4795_ == 0)
{
v___x_4728_ = v___x_4725_;
v_isShared_4729_ = v_isSharedCheck_4795_;
goto v_resetjp_4727_;
}
else
{
lean_inc(v_a_4726_);
lean_dec(v___x_4725_);
v___x_4728_ = lean_box(0);
v_isShared_4729_ = v_isSharedCheck_4795_;
goto v_resetjp_4727_;
}
v_resetjp_4727_:
{
lean_object* v_natCastSet_4730_; uint8_t v___x_4731_; 
v_natCastSet_4730_ = lean_ctor_get(v_a_4726_, 3);
lean_inc_ref(v_natCastSet_4730_);
lean_dec(v_a_4726_);
v___x_4731_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_natCastSet_4730_, v_e_4684_);
lean_dec_ref(v_natCastSet_4730_);
if (v___x_4731_ == 0)
{
lean_object* v___x_4732_; 
lean_del_object(v___x_4728_);
v___x_4732_ = l_Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1(v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
if (lean_obj_tag(v___x_4732_) == 0)
{
lean_object* v_a_4733_; lean_object* v___x_4735_; uint8_t v_isShared_4736_; uint8_t v_isSharedCheck_4782_; 
v_a_4733_ = lean_ctor_get(v___x_4732_, 0);
v_isSharedCheck_4782_ = !lean_is_exclusive(v___x_4732_);
if (v_isSharedCheck_4782_ == 0)
{
v___x_4735_ = v___x_4732_;
v_isShared_4736_ = v_isSharedCheck_4782_;
goto v_resetjp_4734_;
}
else
{
lean_inc(v_a_4733_);
lean_dec(v___x_4732_);
v___x_4735_ = lean_box(0);
v_isShared_4736_ = v_isSharedCheck_4782_;
goto v_resetjp_4734_;
}
v_resetjp_4734_:
{
lean_object* v___x_4737_; size_t v___x_4738_; size_t v___x_4739_; uint8_t v___x_4740_; 
v___x_4737_ = l_Lean_Expr_appArg_x21(v_a_4733_);
lean_dec(v_a_4733_);
v___x_4738_ = lean_ptr_addr(v___x_4737_);
lean_dec_ref(v___x_4737_);
v___x_4739_ = lean_ptr_addr(v_arg_4716_);
lean_dec_ref(v_arg_4716_);
v___x_4740_ = lean_usize_dec_eq(v___x_4738_, v___x_4739_);
if (v___x_4740_ == 0)
{
lean_object* v___x_4741_; lean_object* v___x_4743_; 
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v___x_4741_ = lean_box(0);
if (v_isShared_4736_ == 0)
{
lean_ctor_set(v___x_4735_, 0, v___x_4741_);
v___x_4743_ = v___x_4735_;
goto v_reusejp_4742_;
}
else
{
lean_object* v_reuseFailAlloc_4744_; 
v_reuseFailAlloc_4744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4744_, 0, v___x_4741_);
v___x_4743_ = v_reuseFailAlloc_4744_;
goto v_reusejp_4742_;
}
v_reusejp_4742_:
{
return v___x_4743_;
}
}
else
{
lean_object* v___x_4745_; 
lean_del_object(v___x_4735_);
v___x_4745_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4697_, v___y_4685_, v___y_4686_);
if (lean_obj_tag(v___x_4745_) == 0)
{
lean_object* v___x_4746_; 
lean_dec_ref_known(v___x_4745_, 1);
v___x_4746_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4685_, v___y_4686_, v___y_4694_);
if (lean_obj_tag(v___x_4746_) == 0)
{
lean_object* v_a_4747_; lean_object* v___x_4748_; lean_object* v_a_4749_; uint8_t v_hasIntCast_4750_; 
v_a_4747_ = lean_ctor_get(v___x_4746_, 0);
lean_inc(v_a_4747_);
lean_dec_ref_known(v___x_4746_, 1);
v___x_4748_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4747_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
lean_dec(v_a_4747_);
v_a_4749_ = lean_ctor_get(v___x_4748_, 0);
lean_inc(v_a_4749_);
lean_dec_ref(v___x_4748_);
v_hasIntCast_4750_ = lean_ctor_get_uint8(v_a_4749_, sizeof(void*)*5);
lean_dec(v_a_4749_);
if (v_hasIntCast_4750_ == 0)
{
lean_object* v___x_4751_; 
lean_dec_ref(v_e_4684_);
v___x_4751_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4698_, v___y_4685_, v___y_4686_);
return v___x_4751_;
}
else
{
lean_object* v___x_4752_; 
lean_dec_ref(v___f_4698_);
v___x_4752_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
if (lean_obj_tag(v___x_4752_) == 0)
{
lean_object* v_a_4753_; lean_object* v_toRing_4754_; lean_object* v___x_4755_; 
v_a_4753_ = lean_ctor_get(v___x_4752_, 0);
lean_inc(v_a_4753_);
lean_dec_ref_known(v___x_4752_, 1);
v_toRing_4754_ = lean_ctor_get(v_a_4753_, 0);
lean_inc_ref(v_toRing_4754_);
lean_dec(v_a_4753_);
v___x_4755_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
if (lean_obj_tag(v___x_4755_) == 0)
{
lean_object* v_a_4756_; lean_object* v___x_4757_; 
v_a_4756_ = lean_ctor_get(v___x_4755_, 0);
lean_inc(v_a_4756_);
lean_dec_ref_known(v___x_4755_, 1);
v___x_4757_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_pushNatCastFact___redArg(v_toRing_4754_, v_a_4756_, v_e_4684_, v___y_4686_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
return v___x_4757_;
}
else
{
lean_object* v_a_4758_; lean_object* v___x_4760_; uint8_t v_isShared_4761_; uint8_t v_isSharedCheck_4765_; 
lean_dec_ref(v_toRing_4754_);
lean_dec_ref(v_e_4684_);
v_a_4758_ = lean_ctor_get(v___x_4755_, 0);
v_isSharedCheck_4765_ = !lean_is_exclusive(v___x_4755_);
if (v_isSharedCheck_4765_ == 0)
{
v___x_4760_ = v___x_4755_;
v_isShared_4761_ = v_isSharedCheck_4765_;
goto v_resetjp_4759_;
}
else
{
lean_inc(v_a_4758_);
lean_dec(v___x_4755_);
v___x_4760_ = lean_box(0);
v_isShared_4761_ = v_isSharedCheck_4765_;
goto v_resetjp_4759_;
}
v_resetjp_4759_:
{
lean_object* v___x_4763_; 
if (v_isShared_4761_ == 0)
{
v___x_4763_ = v___x_4760_;
goto v_reusejp_4762_;
}
else
{
lean_object* v_reuseFailAlloc_4764_; 
v_reuseFailAlloc_4764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4764_, 0, v_a_4758_);
v___x_4763_ = v_reuseFailAlloc_4764_;
goto v_reusejp_4762_;
}
v_reusejp_4762_:
{
return v___x_4763_;
}
}
}
}
else
{
lean_object* v_a_4766_; lean_object* v___x_4768_; uint8_t v_isShared_4769_; uint8_t v_isSharedCheck_4773_; 
lean_dec_ref(v_e_4684_);
v_a_4766_ = lean_ctor_get(v___x_4752_, 0);
v_isSharedCheck_4773_ = !lean_is_exclusive(v___x_4752_);
if (v_isSharedCheck_4773_ == 0)
{
v___x_4768_ = v___x_4752_;
v_isShared_4769_ = v_isSharedCheck_4773_;
goto v_resetjp_4767_;
}
else
{
lean_inc(v_a_4766_);
lean_dec(v___x_4752_);
v___x_4768_ = lean_box(0);
v_isShared_4769_ = v_isSharedCheck_4773_;
goto v_resetjp_4767_;
}
v_resetjp_4767_:
{
lean_object* v___x_4771_; 
if (v_isShared_4769_ == 0)
{
v___x_4771_ = v___x_4768_;
goto v_reusejp_4770_;
}
else
{
lean_object* v_reuseFailAlloc_4772_; 
v_reuseFailAlloc_4772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4772_, 0, v_a_4766_);
v___x_4771_ = v_reuseFailAlloc_4772_;
goto v_reusejp_4770_;
}
v_reusejp_4770_:
{
return v___x_4771_;
}
}
}
}
}
else
{
lean_object* v_a_4774_; lean_object* v___x_4776_; uint8_t v_isShared_4777_; uint8_t v_isSharedCheck_4781_; 
lean_dec_ref(v___f_4698_);
lean_dec_ref(v_e_4684_);
v_a_4774_ = lean_ctor_get(v___x_4746_, 0);
v_isSharedCheck_4781_ = !lean_is_exclusive(v___x_4746_);
if (v_isSharedCheck_4781_ == 0)
{
v___x_4776_ = v___x_4746_;
v_isShared_4777_ = v_isSharedCheck_4781_;
goto v_resetjp_4775_;
}
else
{
lean_inc(v_a_4774_);
lean_dec(v___x_4746_);
v___x_4776_ = lean_box(0);
v_isShared_4777_ = v_isSharedCheck_4781_;
goto v_resetjp_4775_;
}
v_resetjp_4775_:
{
lean_object* v___x_4779_; 
if (v_isShared_4777_ == 0)
{
v___x_4779_ = v___x_4776_;
goto v_reusejp_4778_;
}
else
{
lean_object* v_reuseFailAlloc_4780_; 
v_reuseFailAlloc_4780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4780_, 0, v_a_4774_);
v___x_4779_ = v_reuseFailAlloc_4780_;
goto v_reusejp_4778_;
}
v_reusejp_4778_:
{
return v___x_4779_;
}
}
}
}
else
{
lean_dec_ref(v___f_4698_);
lean_dec_ref(v_e_4684_);
return v___x_4745_;
}
}
}
}
else
{
lean_object* v_a_4783_; lean_object* v___x_4785_; uint8_t v_isShared_4786_; uint8_t v_isSharedCheck_4790_; 
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v_a_4783_ = lean_ctor_get(v___x_4732_, 0);
v_isSharedCheck_4790_ = !lean_is_exclusive(v___x_4732_);
if (v_isSharedCheck_4790_ == 0)
{
v___x_4785_ = v___x_4732_;
v_isShared_4786_ = v_isSharedCheck_4790_;
goto v_resetjp_4784_;
}
else
{
lean_inc(v_a_4783_);
lean_dec(v___x_4732_);
v___x_4785_ = lean_box(0);
v_isShared_4786_ = v_isSharedCheck_4790_;
goto v_resetjp_4784_;
}
v_resetjp_4784_:
{
lean_object* v___x_4788_; 
if (v_isShared_4786_ == 0)
{
v___x_4788_ = v___x_4785_;
goto v_reusejp_4787_;
}
else
{
lean_object* v_reuseFailAlloc_4789_; 
v_reuseFailAlloc_4789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4789_, 0, v_a_4783_);
v___x_4788_ = v_reuseFailAlloc_4789_;
goto v_reusejp_4787_;
}
v_reusejp_4787_:
{
return v___x_4788_;
}
}
}
}
else
{
lean_object* v___x_4791_; lean_object* v___x_4793_; 
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v___x_4791_ = lean_box(0);
if (v_isShared_4729_ == 0)
{
lean_ctor_set(v___x_4728_, 0, v___x_4791_);
v___x_4793_ = v___x_4728_;
goto v_reusejp_4792_;
}
else
{
lean_object* v_reuseFailAlloc_4794_; 
v_reuseFailAlloc_4794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4794_, 0, v___x_4791_);
v___x_4793_ = v_reuseFailAlloc_4794_;
goto v_reusejp_4792_;
}
v_reusejp_4792_:
{
return v___x_4793_;
}
}
}
}
else
{
lean_object* v_a_4796_; lean_object* v___x_4798_; uint8_t v_isShared_4799_; uint8_t v_isSharedCheck_4803_; 
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v_a_4796_ = lean_ctor_get(v___x_4723_, 0);
v_isSharedCheck_4803_ = !lean_is_exclusive(v___x_4723_);
if (v_isSharedCheck_4803_ == 0)
{
v___x_4798_ = v___x_4723_;
v_isShared_4799_ = v_isSharedCheck_4803_;
goto v_resetjp_4797_;
}
else
{
lean_inc(v_a_4796_);
lean_dec(v___x_4723_);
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
lean_object* v___x_4804_; lean_object* v___x_4805_; 
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v___x_4804_ = lean_box(0);
v___x_4805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4805_, 0, v___x_4804_);
return v___x_4805_;
}
}
}
else
{
lean_object* v___x_4806_; lean_object* v___f_4807_; lean_object* v___x_4808_; 
lean_dec_ref(v___x_4717_);
lean_del_object(v___x_4702_);
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v___x_4806_ = lean_box(v___x_4719_);
v___f_4807_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__4___boxed), 2, 1);
lean_closure_set(v___f_4807_, 0, v___x_4806_);
v___x_4808_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4685_, v___y_4686_, v___y_4694_);
if (lean_obj_tag(v___x_4808_) == 0)
{
lean_object* v_a_4809_; lean_object* v___x_4810_; lean_object* v_a_4811_; lean_object* v___x_4813_; uint8_t v_isShared_4814_; uint8_t v_isSharedCheck_4884_; 
v_a_4809_ = lean_ctor_get(v___x_4808_, 0);
lean_inc(v_a_4809_);
lean_dec_ref_known(v___x_4808_, 1);
v___x_4810_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4809_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
lean_dec(v_a_4809_);
v_a_4811_ = lean_ctor_get(v___x_4810_, 0);
v_isSharedCheck_4884_ = !lean_is_exclusive(v___x_4810_);
if (v_isSharedCheck_4884_ == 0)
{
v___x_4813_ = v___x_4810_;
v_isShared_4814_ = v_isSharedCheck_4884_;
goto v_resetjp_4812_;
}
else
{
lean_inc(v_a_4811_);
lean_dec(v___x_4810_);
v___x_4813_ = lean_box(0);
v_isShared_4814_ = v_isSharedCheck_4884_;
goto v_resetjp_4812_;
}
v_resetjp_4812_:
{
uint8_t v_hasIntCast_4815_; 
v_hasIntCast_4815_ = lean_ctor_get_uint8(v_a_4811_, sizeof(void*)*5);
lean_dec(v_a_4811_);
if (v_hasIntCast_4815_ == 0)
{
lean_object* v___x_4816_; 
v___x_4816_ = l_Lean_Meta_Sym_getIntValue_x3f(v_arg_4715_);
lean_dec_ref(v_arg_4715_);
if (lean_obj_tag(v___x_4816_) == 0)
{
lean_object* v___x_4817_; 
lean_del_object(v___x_4813_);
v___x_4817_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
if (lean_obj_tag(v___x_4817_) == 0)
{
lean_object* v_a_4818_; lean_object* v___x_4820_; uint8_t v_isShared_4821_; uint8_t v_isSharedCheck_4867_; 
v_a_4818_ = lean_ctor_get(v___x_4817_, 0);
v_isSharedCheck_4867_ = !lean_is_exclusive(v___x_4817_);
if (v_isSharedCheck_4867_ == 0)
{
v___x_4820_ = v___x_4817_;
v_isShared_4821_ = v_isSharedCheck_4867_;
goto v_resetjp_4819_;
}
else
{
lean_inc(v_a_4818_);
lean_dec(v___x_4817_);
v___x_4820_ = lean_box(0);
v_isShared_4821_ = v_isSharedCheck_4867_;
goto v_resetjp_4819_;
}
v_resetjp_4819_:
{
lean_object* v___x_4822_; size_t v___x_4823_; size_t v___x_4824_; uint8_t v___x_4825_; 
v___x_4822_ = l_Lean_Expr_appArg_x21(v_a_4818_);
lean_dec(v_a_4818_);
v___x_4823_ = lean_ptr_addr(v___x_4822_);
lean_dec_ref(v___x_4822_);
v___x_4824_ = lean_ptr_addr(v_arg_4716_);
lean_dec_ref(v_arg_4716_);
v___x_4825_ = lean_usize_dec_eq(v___x_4823_, v___x_4824_);
if (v___x_4825_ == 0)
{
lean_object* v___x_4826_; lean_object* v___x_4828_; 
lean_dec_ref(v___f_4807_);
v___x_4826_ = lean_box(0);
if (v_isShared_4821_ == 0)
{
lean_ctor_set(v___x_4820_, 0, v___x_4826_);
v___x_4828_ = v___x_4820_;
goto v_reusejp_4827_;
}
else
{
lean_object* v_reuseFailAlloc_4829_; 
v_reuseFailAlloc_4829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4829_, 0, v___x_4826_);
v___x_4828_ = v_reuseFailAlloc_4829_;
goto v_reusejp_4827_;
}
v_reusejp_4827_:
{
return v___x_4828_;
}
}
else
{
lean_object* v___x_4830_; 
lean_del_object(v___x_4820_);
v___x_4830_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_4685_, v___y_4686_, v___y_4694_);
if (lean_obj_tag(v___x_4830_) == 0)
{
lean_object* v_a_4831_; lean_object* v___x_4832_; lean_object* v_a_4833_; lean_object* v_natCasts_4834_; lean_object* v___x_4835_; 
v_a_4831_ = lean_ctor_get(v___x_4830_, 0);
lean_inc(v_a_4831_);
lean_dec_ref_known(v___x_4830_, 1);
v___x_4832_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___lam__0(v_a_4831_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
lean_dec(v_a_4831_);
v_a_4833_ = lean_ctor_get(v___x_4832_, 0);
lean_inc(v_a_4833_);
lean_dec_ref(v___x_4832_);
v_natCasts_4834_ = lean_ctor_get(v_a_4833_, 4);
lean_inc_ref(v_natCasts_4834_);
lean_dec(v_a_4833_);
v___x_4835_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___f_4807_, v___y_4685_, v___y_4686_);
if (lean_obj_tag(v___x_4835_) == 0)
{
lean_object* v___x_4836_; 
lean_dec_ref_known(v___x_4835_, 1);
v___x_4836_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
if (lean_obj_tag(v___x_4836_) == 0)
{
lean_object* v_a_4837_; lean_object* v_toRing_4838_; lean_object* v___x_4839_; 
v_a_4837_ = lean_ctor_get(v___x_4836_, 0);
lean_inc(v_a_4837_);
lean_dec_ref_known(v___x_4836_, 1);
v_toRing_4838_ = lean_ctor_get(v_a_4837_, 0);
lean_inc_ref(v_toRing_4838_);
lean_dec(v_a_4837_);
v___x_4839_ = l_Lean_Meta_Sym_Arith_getIntCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__3(v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
if (lean_obj_tag(v___x_4839_) == 0)
{
lean_object* v_a_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; 
v_a_4840_ = lean_ctor_get(v___x_4839_, 0);
lean_inc(v_a_4840_);
lean_dec_ref_known(v___x_4839_, 1);
v___x_4841_ = lean_unsigned_to_nat(0u);
v___x_4842_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4(v_toRing_4838_, v_a_4840_, v_natCasts_4834_, v___x_4841_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
return v___x_4842_;
}
else
{
lean_object* v_a_4843_; lean_object* v___x_4845_; uint8_t v_isShared_4846_; uint8_t v_isSharedCheck_4850_; 
lean_dec_ref(v_toRing_4838_);
lean_dec_ref(v_natCasts_4834_);
v_a_4843_ = lean_ctor_get(v___x_4839_, 0);
v_isSharedCheck_4850_ = !lean_is_exclusive(v___x_4839_);
if (v_isSharedCheck_4850_ == 0)
{
v___x_4845_ = v___x_4839_;
v_isShared_4846_ = v_isSharedCheck_4850_;
goto v_resetjp_4844_;
}
else
{
lean_inc(v_a_4843_);
lean_dec(v___x_4839_);
v___x_4845_ = lean_box(0);
v_isShared_4846_ = v_isSharedCheck_4850_;
goto v_resetjp_4844_;
}
v_resetjp_4844_:
{
lean_object* v___x_4848_; 
if (v_isShared_4846_ == 0)
{
v___x_4848_ = v___x_4845_;
goto v_reusejp_4847_;
}
else
{
lean_object* v_reuseFailAlloc_4849_; 
v_reuseFailAlloc_4849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4849_, 0, v_a_4843_);
v___x_4848_ = v_reuseFailAlloc_4849_;
goto v_reusejp_4847_;
}
v_reusejp_4847_:
{
return v___x_4848_;
}
}
}
}
else
{
lean_object* v_a_4851_; lean_object* v___x_4853_; uint8_t v_isShared_4854_; uint8_t v_isSharedCheck_4858_; 
lean_dec_ref(v_natCasts_4834_);
v_a_4851_ = lean_ctor_get(v___x_4836_, 0);
v_isSharedCheck_4858_ = !lean_is_exclusive(v___x_4836_);
if (v_isSharedCheck_4858_ == 0)
{
v___x_4853_ = v___x_4836_;
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
else
{
lean_inc(v_a_4851_);
lean_dec(v___x_4836_);
v___x_4853_ = lean_box(0);
v_isShared_4854_ = v_isSharedCheck_4858_;
goto v_resetjp_4852_;
}
v_resetjp_4852_:
{
lean_object* v___x_4856_; 
if (v_isShared_4854_ == 0)
{
v___x_4856_ = v___x_4853_;
goto v_reusejp_4855_;
}
else
{
lean_object* v_reuseFailAlloc_4857_; 
v_reuseFailAlloc_4857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4857_, 0, v_a_4851_);
v___x_4856_ = v_reuseFailAlloc_4857_;
goto v_reusejp_4855_;
}
v_reusejp_4855_:
{
return v___x_4856_;
}
}
}
}
else
{
lean_dec_ref(v_natCasts_4834_);
return v___x_4835_;
}
}
else
{
lean_object* v_a_4859_; lean_object* v___x_4861_; uint8_t v_isShared_4862_; uint8_t v_isSharedCheck_4866_; 
lean_dec_ref(v___f_4807_);
v_a_4859_ = lean_ctor_get(v___x_4830_, 0);
v_isSharedCheck_4866_ = !lean_is_exclusive(v___x_4830_);
if (v_isSharedCheck_4866_ == 0)
{
v___x_4861_ = v___x_4830_;
v_isShared_4862_ = v_isSharedCheck_4866_;
goto v_resetjp_4860_;
}
else
{
lean_inc(v_a_4859_);
lean_dec(v___x_4830_);
v___x_4861_ = lean_box(0);
v_isShared_4862_ = v_isSharedCheck_4866_;
goto v_resetjp_4860_;
}
v_resetjp_4860_:
{
lean_object* v___x_4864_; 
if (v_isShared_4862_ == 0)
{
v___x_4864_ = v___x_4861_;
goto v_reusejp_4863_;
}
else
{
lean_object* v_reuseFailAlloc_4865_; 
v_reuseFailAlloc_4865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4865_, 0, v_a_4859_);
v___x_4864_ = v_reuseFailAlloc_4865_;
goto v_reusejp_4863_;
}
v_reusejp_4863_:
{
return v___x_4864_;
}
}
}
}
}
}
else
{
lean_object* v_a_4868_; lean_object* v___x_4870_; uint8_t v_isShared_4871_; uint8_t v_isSharedCheck_4875_; 
lean_dec_ref(v___f_4807_);
lean_dec_ref(v_arg_4716_);
v_a_4868_ = lean_ctor_get(v___x_4817_, 0);
v_isSharedCheck_4875_ = !lean_is_exclusive(v___x_4817_);
if (v_isSharedCheck_4875_ == 0)
{
v___x_4870_ = v___x_4817_;
v_isShared_4871_ = v_isSharedCheck_4875_;
goto v_resetjp_4869_;
}
else
{
lean_inc(v_a_4868_);
lean_dec(v___x_4817_);
v___x_4870_ = lean_box(0);
v_isShared_4871_ = v_isSharedCheck_4875_;
goto v_resetjp_4869_;
}
v_resetjp_4869_:
{
lean_object* v___x_4873_; 
if (v_isShared_4871_ == 0)
{
v___x_4873_ = v___x_4870_;
goto v_reusejp_4872_;
}
else
{
lean_object* v_reuseFailAlloc_4874_; 
v_reuseFailAlloc_4874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4874_, 0, v_a_4868_);
v___x_4873_ = v_reuseFailAlloc_4874_;
goto v_reusejp_4872_;
}
v_reusejp_4872_:
{
return v___x_4873_;
}
}
}
}
else
{
lean_object* v___x_4876_; lean_object* v___x_4878_; 
lean_dec_ref_known(v___x_4816_, 1);
lean_dec_ref(v___f_4807_);
lean_dec_ref(v_arg_4716_);
v___x_4876_ = lean_box(0);
if (v_isShared_4814_ == 0)
{
lean_ctor_set(v___x_4813_, 0, v___x_4876_);
v___x_4878_ = v___x_4813_;
goto v_reusejp_4877_;
}
else
{
lean_object* v_reuseFailAlloc_4879_; 
v_reuseFailAlloc_4879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4879_, 0, v___x_4876_);
v___x_4878_ = v_reuseFailAlloc_4879_;
goto v_reusejp_4877_;
}
v_reusejp_4877_:
{
return v___x_4878_;
}
}
}
else
{
lean_object* v___x_4880_; lean_object* v___x_4882_; 
lean_dec_ref(v___f_4807_);
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v_arg_4715_);
v___x_4880_ = lean_box(0);
if (v_isShared_4814_ == 0)
{
lean_ctor_set(v___x_4813_, 0, v___x_4880_);
v___x_4882_ = v___x_4813_;
goto v_reusejp_4881_;
}
else
{
lean_object* v_reuseFailAlloc_4883_; 
v_reuseFailAlloc_4883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4883_, 0, v___x_4880_);
v___x_4882_ = v_reuseFailAlloc_4883_;
goto v_reusejp_4881_;
}
v_reusejp_4881_:
{
return v___x_4882_;
}
}
}
}
else
{
lean_object* v_a_4885_; lean_object* v___x_4887_; uint8_t v_isShared_4888_; uint8_t v_isSharedCheck_4892_; 
lean_dec_ref(v___f_4807_);
lean_dec_ref(v_arg_4716_);
lean_dec_ref(v_arg_4715_);
v_a_4885_ = lean_ctor_get(v___x_4808_, 0);
v_isSharedCheck_4892_ = !lean_is_exclusive(v___x_4808_);
if (v_isSharedCheck_4892_ == 0)
{
v___x_4887_ = v___x_4808_;
v_isShared_4888_ = v_isSharedCheck_4892_;
goto v_resetjp_4886_;
}
else
{
lean_inc(v_a_4885_);
lean_dec(v___x_4808_);
v___x_4887_ = lean_box(0);
v_isShared_4888_ = v_isSharedCheck_4892_;
goto v_resetjp_4886_;
}
v_resetjp_4886_:
{
lean_object* v___x_4890_; 
if (v_isShared_4888_ == 0)
{
v___x_4890_ = v___x_4887_;
goto v_reusejp_4889_;
}
else
{
lean_object* v_reuseFailAlloc_4891_; 
v_reuseFailAlloc_4891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4891_, 0, v_a_4885_);
v___x_4890_ = v_reuseFailAlloc_4891_;
goto v_reusejp_4889_;
}
v_reusejp_4889_:
{
return v___x_4890_;
}
}
}
}
}
}
}
v___jp_4704_:
{
lean_object* v___x_4705_; lean_object* v___x_4707_; 
v___x_4705_ = lean_box(0);
if (v_isShared_4703_ == 0)
{
lean_ctor_set(v___x_4702_, 0, v___x_4705_);
v___x_4707_ = v___x_4702_;
goto v_reusejp_4706_;
}
else
{
lean_object* v_reuseFailAlloc_4708_; 
v_reuseFailAlloc_4708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4708_, 0, v___x_4705_);
v___x_4707_ = v_reuseFailAlloc_4708_;
goto v_reusejp_4706_;
}
v_reusejp_4706_:
{
return v___x_4707_;
}
}
}
}
else
{
lean_object* v_a_4894_; lean_object* v___x_4896_; uint8_t v_isShared_4897_; uint8_t v_isSharedCheck_4901_; 
lean_dec_ref(v___f_4698_);
lean_dec_ref(v___f_4697_);
lean_dec_ref(v_e_4684_);
v_a_4894_ = lean_ctor_get(v___x_4699_, 0);
v_isSharedCheck_4901_ = !lean_is_exclusive(v___x_4699_);
if (v_isSharedCheck_4901_ == 0)
{
v___x_4896_ = v___x_4699_;
v_isShared_4897_ = v_isSharedCheck_4901_;
goto v_resetjp_4895_;
}
else
{
lean_inc(v_a_4894_);
lean_dec(v___x_4699_);
v___x_4896_ = lean_box(0);
v_isShared_4897_ = v_isSharedCheck_4901_;
goto v_resetjp_4895_;
}
v_resetjp_4895_:
{
lean_object* v___x_4899_; 
if (v_isShared_4897_ == 0)
{
v___x_4899_ = v___x_4896_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4900_; 
v_reuseFailAlloc_4900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4900_, 0, v_a_4894_);
v___x_4899_ = v_reuseFailAlloc_4900_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
return v___x_4899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0___boxed(lean_object* v_e_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_, lean_object* v___y_4909_, lean_object* v___y_4910_, lean_object* v___y_4911_, lean_object* v___y_4912_, lean_object* v___y_4913_, lean_object* v___y_4914_){
_start:
{
lean_object* v_res_4915_; 
v_res_4915_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(v_e_4902_, v___y_4903_, v___y_4904_, v___y_4905_, v___y_4906_, v___y_4907_, v___y_4908_, v___y_4909_, v___y_4910_, v___y_4911_, v___y_4912_, v___y_4913_);
lean_dec(v___y_4913_);
lean_dec_ref(v___y_4912_);
lean_dec(v___y_4911_);
lean_dec_ref(v___y_4910_);
lean_dec(v___y_4909_);
lean_dec_ref(v___y_4908_);
lean_dec(v___y_4907_);
lean_dec_ref(v___y_4906_);
lean_dec(v___y_4905_);
lean_dec(v___y_4904_);
lean_dec_ref(v___y_4903_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(lean_object* v_e_4916_, lean_object* v_a_4917_, lean_object* v_a_4918_, lean_object* v_a_4919_, lean_object* v_a_4920_, lean_object* v_a_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_, lean_object* v_a_4924_, lean_object* v_a_4925_, lean_object* v_a_4926_){
_start:
{
lean_object* v_00_u03b1_4932_; lean_object* v___y_4933_; lean_object* v___y_4934_; lean_object* v___y_4935_; lean_object* v___y_4936_; lean_object* v___y_4937_; lean_object* v___y_4938_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; lean_object* v___y_4942_; lean_object* v___x_4980_; 
lean_inc_ref(v_e_4916_);
v___x_4980_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4916_, v_a_4924_);
if (lean_obj_tag(v___x_4980_) == 0)
{
lean_object* v_a_4981_; lean_object* v___x_4982_; uint8_t v___x_4983_; 
v_a_4981_ = lean_ctor_get(v___x_4980_, 0);
lean_inc(v_a_4981_);
lean_dec_ref_known(v___x_4980_, 1);
v___x_4982_ = l_Lean_Expr_cleanupAnnotations(v_a_4981_);
lean_dec(v_a_4981_);
v___x_4983_ = l_Lean_Expr_isApp(v___x_4982_);
if (v___x_4983_ == 0)
{
lean_dec_ref(v___x_4982_);
lean_dec_ref(v_e_4916_);
goto v___jp_4928_;
}
else
{
lean_object* v___x_4984_; uint8_t v___x_4985_; 
v___x_4984_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4982_);
lean_dec_ref(v___x_4982_);
v___x_4985_ = l_Lean_Expr_isApp(v___x_4984_);
if (v___x_4985_ == 0)
{
lean_dec_ref(v___x_4984_);
lean_dec_ref(v_e_4916_);
goto v___jp_4928_;
}
else
{
lean_object* v___x_4986_; uint8_t v___x_4987_; 
v___x_4986_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4984_);
lean_dec_ref(v___x_4984_);
v___x_4987_ = l_Lean_Expr_isApp(v___x_4986_);
if (v___x_4987_ == 0)
{
lean_dec_ref(v___x_4986_);
lean_dec_ref(v_e_4916_);
goto v___jp_4928_;
}
else
{
lean_object* v_arg_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; uint8_t v___x_4991_; 
v_arg_4988_ = lean_ctor_get(v___x_4986_, 1);
lean_inc_ref(v_arg_4988_);
v___x_4989_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4986_);
lean_dec_ref(v___x_4986_);
v___x_4990_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__2));
v___x_4991_ = l_Lean_Expr_isConstOf(v___x_4989_, v___x_4990_);
if (v___x_4991_ == 0)
{
lean_object* v___x_4992_; uint8_t v___x_4993_; 
v___x_4992_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__5));
v___x_4993_ = l_Lean_Expr_isConstOf(v___x_4989_, v___x_4992_);
lean_dec_ref(v___x_4989_);
if (v___x_4993_ == 0)
{
lean_dec_ref(v_arg_4988_);
lean_dec_ref(v_e_4916_);
goto v___jp_4928_;
}
else
{
v_00_u03b1_4932_ = v_arg_4988_;
v___y_4933_ = v_a_4917_;
v___y_4934_ = v_a_4918_;
v___y_4935_ = v_a_4919_;
v___y_4936_ = v_a_4920_;
v___y_4937_ = v_a_4921_;
v___y_4938_ = v_a_4922_;
v___y_4939_ = v_a_4923_;
v___y_4940_ = v_a_4924_;
v___y_4941_ = v_a_4925_;
v___y_4942_ = v_a_4926_;
goto v___jp_4931_;
}
}
else
{
lean_dec_ref(v___x_4989_);
v_00_u03b1_4932_ = v_arg_4988_;
v___y_4933_ = v_a_4917_;
v___y_4934_ = v_a_4918_;
v___y_4935_ = v_a_4919_;
v___y_4936_ = v_a_4920_;
v___y_4937_ = v_a_4921_;
v___y_4938_ = v_a_4922_;
v___y_4939_ = v_a_4923_;
v___y_4940_ = v_a_4924_;
v___y_4941_ = v_a_4925_;
v___y_4942_ = v_a_4926_;
goto v___jp_4931_;
}
}
}
}
}
else
{
lean_object* v_a_4994_; lean_object* v___x_4996_; uint8_t v_isShared_4997_; uint8_t v_isSharedCheck_5001_; 
lean_dec_ref(v_e_4916_);
v_a_4994_ = lean_ctor_get(v___x_4980_, 0);
v_isSharedCheck_5001_ = !lean_is_exclusive(v___x_4980_);
if (v_isSharedCheck_5001_ == 0)
{
v___x_4996_ = v___x_4980_;
v_isShared_4997_ = v_isSharedCheck_5001_;
goto v_resetjp_4995_;
}
else
{
lean_inc(v_a_4994_);
lean_dec(v___x_4980_);
v___x_4996_ = lean_box(0);
v_isShared_4997_ = v_isSharedCheck_5001_;
goto v_resetjp_4995_;
}
v_resetjp_4995_:
{
lean_object* v___x_4999_; 
if (v_isShared_4997_ == 0)
{
v___x_4999_ = v___x_4996_;
goto v_reusejp_4998_;
}
else
{
lean_object* v_reuseFailAlloc_5000_; 
v_reuseFailAlloc_5000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5000_, 0, v_a_4994_);
v___x_4999_ = v_reuseFailAlloc_5000_;
goto v_reusejp_4998_;
}
v_reusejp_4998_:
{
return v___x_4999_;
}
}
}
v___jp_4928_:
{
lean_object* v___x_4929_; lean_object* v___x_4930_; 
v___x_4929_ = lean_box(0);
v___x_4930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4930_, 0, v___x_4929_);
return v___x_4930_;
}
v___jp_4931_:
{
lean_object* v___x_4943_; uint8_t v___x_4944_; 
v___x_4943_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f___closed__28));
v___x_4944_ = l_Lean_Expr_isConstOf(v_00_u03b1_4932_, v___x_4943_);
if (v___x_4944_ == 0)
{
lean_object* v___x_4945_; 
lean_inc_ref(v_00_u03b1_4932_);
v___x_4945_ = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_00_u03b1_4932_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_);
if (lean_obj_tag(v___x_4945_) == 0)
{
lean_object* v_a_4946_; 
v_a_4946_ = lean_ctor_get(v___x_4945_, 0);
lean_inc(v_a_4946_);
lean_dec_ref_known(v___x_4945_, 1);
if (lean_obj_tag(v_a_4946_) == 1)
{
lean_object* v_val_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; 
lean_dec_ref(v_00_u03b1_4932_);
v_val_4947_ = lean_ctor_get(v_a_4946_, 0);
lean_inc(v_val_4947_);
lean_dec_ref_known(v_a_4946_, 1);
v___x_4948_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4948_, 0, v_val_4947_);
lean_ctor_set_uint8(v___x_4948_, sizeof(void*)*1, v___x_4944_);
v___x_4949_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0(v_e_4916_, v___x_4948_, v___y_4933_, v___y_4934_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_);
lean_dec_ref_known(v___x_4948_, 1);
return v___x_4949_;
}
else
{
lean_object* v___x_4950_; 
lean_dec(v_a_4946_);
v___x_4950_ = l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(v_00_u03b1_4932_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_);
if (lean_obj_tag(v___x_4950_) == 0)
{
lean_object* v_a_4951_; lean_object* v___x_4953_; uint8_t v_isShared_4954_; uint8_t v_isSharedCheck_4961_; 
v_a_4951_ = lean_ctor_get(v___x_4950_, 0);
v_isSharedCheck_4961_ = !lean_is_exclusive(v___x_4950_);
if (v_isSharedCheck_4961_ == 0)
{
v___x_4953_ = v___x_4950_;
v_isShared_4954_ = v_isSharedCheck_4961_;
goto v_resetjp_4952_;
}
else
{
lean_inc(v_a_4951_);
lean_dec(v___x_4950_);
v___x_4953_ = lean_box(0);
v_isShared_4954_ = v_isSharedCheck_4961_;
goto v_resetjp_4952_;
}
v_resetjp_4952_:
{
if (lean_obj_tag(v_a_4951_) == 1)
{
lean_object* v_val_4955_; lean_object* v___x_4956_; 
lean_del_object(v___x_4953_);
v_val_4955_ = lean_ctor_get(v_a_4951_, 0);
lean_inc(v_val_4955_);
lean_dec_ref_known(v_a_4951_, 1);
v___x_4956_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1(v_e_4916_, v_val_4955_, v___y_4933_, v___y_4934_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_);
lean_dec(v_val_4955_);
return v___x_4956_;
}
else
{
lean_object* v___x_4957_; lean_object* v___x_4959_; 
lean_dec(v_a_4951_);
lean_dec_ref(v_e_4916_);
v___x_4957_ = lean_box(0);
if (v_isShared_4954_ == 0)
{
lean_ctor_set(v___x_4953_, 0, v___x_4957_);
v___x_4959_ = v___x_4953_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v___x_4957_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
}
else
{
lean_object* v_a_4962_; lean_object* v___x_4964_; uint8_t v_isShared_4965_; uint8_t v_isSharedCheck_4969_; 
lean_dec_ref(v_e_4916_);
v_a_4962_ = lean_ctor_get(v___x_4950_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4950_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4964_ = v___x_4950_;
v_isShared_4965_ = v_isSharedCheck_4969_;
goto v_resetjp_4963_;
}
else
{
lean_inc(v_a_4962_);
lean_dec(v___x_4950_);
v___x_4964_ = lean_box(0);
v_isShared_4965_ = v_isSharedCheck_4969_;
goto v_resetjp_4963_;
}
v_resetjp_4963_:
{
lean_object* v___x_4967_; 
if (v_isShared_4965_ == 0)
{
v___x_4967_ = v___x_4964_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_a_4962_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
}
}
else
{
lean_object* v_a_4970_; lean_object* v___x_4972_; uint8_t v_isShared_4973_; uint8_t v_isSharedCheck_4977_; 
lean_dec_ref(v_00_u03b1_4932_);
lean_dec_ref(v_e_4916_);
v_a_4970_ = lean_ctor_get(v___x_4945_, 0);
v_isSharedCheck_4977_ = !lean_is_exclusive(v___x_4945_);
if (v_isSharedCheck_4977_ == 0)
{
v___x_4972_ = v___x_4945_;
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
else
{
lean_inc(v_a_4970_);
lean_dec(v___x_4945_);
v___x_4972_ = lean_box(0);
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
v_resetjp_4971_:
{
lean_object* v___x_4975_; 
if (v_isShared_4973_ == 0)
{
v___x_4975_ = v___x_4972_;
goto v_reusejp_4974_;
}
else
{
lean_object* v_reuseFailAlloc_4976_; 
v_reuseFailAlloc_4976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4976_, 0, v_a_4970_);
v___x_4975_ = v_reuseFailAlloc_4976_;
goto v_reusejp_4974_;
}
v_reusejp_4974_:
{
return v___x_4975_;
}
}
}
}
else
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
lean_dec_ref(v_00_u03b1_4932_);
lean_dec_ref(v_e_4916_);
v___x_4978_ = lean_box(0);
v___x_4979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4979_, 0, v___x_4978_);
return v___x_4979_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast___boxed(lean_object* v_e_5002_, lean_object* v_a_5003_, lean_object* v_a_5004_, lean_object* v_a_5005_, lean_object* v_a_5006_, lean_object* v_a_5007_, lean_object* v_a_5008_, lean_object* v_a_5009_, lean_object* v_a_5010_, lean_object* v_a_5011_, lean_object* v_a_5012_, lean_object* v_a_5013_){
_start:
{
lean_object* v_res_5014_; 
v_res_5014_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(v_e_5002_, v_a_5003_, v_a_5004_, v_a_5005_, v_a_5006_, v_a_5007_, v_a_5008_, v_a_5009_, v_a_5010_, v_a_5011_, v_a_5012_);
lean_dec(v_a_5012_);
lean_dec_ref(v_a_5011_);
lean_dec(v_a_5010_);
lean_dec_ref(v_a_5009_);
lean_dec(v_a_5008_);
lean_dec_ref(v_a_5007_);
lean_dec(v_a_5006_);
lean_dec_ref(v_a_5005_);
lean_dec(v_a_5004_);
lean_dec(v_a_5003_);
return v_res_5014_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(lean_object* v_00_u03b2_5015_, lean_object* v_x_5016_, lean_object* v_x_5017_){
_start:
{
uint8_t v___x_5018_; 
v___x_5018_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___redArg(v_x_5016_, v_x_5017_);
return v___x_5018_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0___boxed(lean_object* v_00_u03b2_5019_, lean_object* v_x_5020_, lean_object* v_x_5021_){
_start:
{
uint8_t v_res_5022_; lean_object* v_r_5023_; 
v_res_5022_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0(v_00_u03b2_5019_, v_x_5020_, v_x_5021_);
lean_dec_ref(v_x_5021_);
lean_dec_ref(v_x_5020_);
v_r_5023_ = lean_box(v_res_5022_);
return v_r_5023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(lean_object* v_u_5024_, lean_object* v_type_5025_, lean_object* v_semiringInst_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_){
_start:
{
lean_object* v___x_5039_; 
v___x_5039_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___redArg(v_u_5024_, v_type_5025_, v_semiringInst_5026_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_);
return v___x_5039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3___boxed(lean_object* v_u_5040_, lean_object* v_type_5041_, lean_object* v_semiringInst_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_, lean_object* v___y_5045_, lean_object* v___y_5046_, lean_object* v___y_5047_, lean_object* v___y_5048_, lean_object* v___y_5049_, lean_object* v___y_5050_, lean_object* v___y_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_){
_start:
{
lean_object* v_res_5055_; 
v_res_5055_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__1_spec__3(v_u_5040_, v_type_5041_, v_semiringInst_5042_, v___y_5043_, v___y_5044_, v___y_5045_, v___y_5046_, v___y_5047_, v___y_5048_, v___y_5049_, v___y_5050_, v___y_5051_, v___y_5052_, v___y_5053_);
lean_dec(v___y_5053_);
lean_dec_ref(v___y_5052_);
lean_dec(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec(v___y_5049_);
lean_dec_ref(v___y_5048_);
lean_dec(v___y_5047_);
lean_dec_ref(v___y_5046_);
lean_dec(v___y_5045_);
lean_dec(v___y_5044_);
lean_dec_ref(v___y_5043_);
return v_res_5055_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2(lean_object* v_00_u03b2_5056_, lean_object* v_x_5057_, lean_object* v_x_5058_, lean_object* v_x_5059_){
_start:
{
lean_object* v___x_5060_; 
v___x_5060_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_x_5057_, v_x_5058_, v_x_5059_);
return v___x_5060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(lean_object* v_u_5061_, lean_object* v_type_5062_, lean_object* v_semiringInst_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_){
_start:
{
lean_object* v___x_5076_; 
v___x_5076_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___redArg(v_u_5061_, v_type_5062_, v_semiringInst_5063_, v___y_5069_, v___y_5070_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_);
return v___x_5076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13___boxed(lean_object* v_u_5077_, lean_object* v_type_5078_, lean_object* v_semiringInst_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_){
_start:
{
lean_object* v_res_5092_; 
v_res_5092_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___at___00Lean_Meta_Sym_Arith_getNatCastFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__6_spec__13(v_u_5077_, v_type_5078_, v_semiringInst_5079_, v___y_5080_, v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_);
lean_dec(v___y_5090_);
lean_dec_ref(v___y_5089_);
lean_dec(v___y_5088_);
lean_dec_ref(v___y_5087_);
lean_dec(v___y_5086_);
lean_dec_ref(v___y_5085_);
lean_dec(v___y_5084_);
lean_dec_ref(v___y_5083_);
lean_dec(v___y_5082_);
lean_dec(v___y_5081_);
lean_dec(v___y_5080_);
return v_res_5092_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_5093_, lean_object* v_x_5094_, size_t v_x_5095_, lean_object* v_x_5096_){
_start:
{
uint8_t v___x_5097_; 
v___x_5097_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___redArg(v_x_5094_, v_x_5095_, v_x_5096_);
return v___x_5097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_5098_, lean_object* v_x_5099_, lean_object* v_x_5100_, lean_object* v_x_5101_){
_start:
{
size_t v_x_134351__boxed_5102_; uint8_t v_res_5103_; lean_object* v_r_5104_; 
v_x_134351__boxed_5102_ = lean_unbox_usize(v_x_5100_);
lean_dec(v_x_5100_);
v_res_5103_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1(v_00_u03b2_5098_, v_x_5099_, v_x_134351__boxed_5102_, v_x_5101_);
lean_dec_ref(v_x_5101_);
lean_dec_ref(v_x_5099_);
v_r_5104_ = lean_box(v_res_5103_);
return v_r_5104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_5105_, lean_object* v_x_5106_, size_t v_x_5107_, size_t v_x_5108_, lean_object* v_x_5109_, lean_object* v_x_5110_){
_start:
{
lean_object* v___x_5111_; 
v___x_5111_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___redArg(v_x_5106_, v_x_5107_, v_x_5108_, v_x_5109_, v_x_5110_);
return v___x_5111_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_5112_, lean_object* v_x_5113_, lean_object* v_x_5114_, lean_object* v_x_5115_, lean_object* v_x_5116_, lean_object* v_x_5117_){
_start:
{
size_t v_x_134362__boxed_5118_; size_t v_x_134363__boxed_5119_; lean_object* v_res_5120_; 
v_x_134362__boxed_5118_ = lean_unbox_usize(v_x_5114_);
lean_dec(v_x_5114_);
v_x_134363__boxed_5119_ = lean_unbox_usize(v_x_5115_);
lean_dec(v_x_5115_);
v_res_5120_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5(v_00_u03b2_5112_, v_x_5113_, v_x_134362__boxed_5118_, v_x_134363__boxed_5119_, v_x_5116_, v_x_5117_);
return v_res_5120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(lean_object* v___x_5121_, lean_object* v_a_5122_, lean_object* v_as_5123_, size_t v_i_5124_, size_t v_stop_5125_, lean_object* v_b_5126_, lean_object* v___y_5127_, lean_object* v___y_5128_, lean_object* v___y_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_){
_start:
{
lean_object* v___x_5139_; 
v___x_5139_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___redArg(v___x_5121_, v_a_5122_, v_as_5123_, v_i_5124_, v_stop_5125_, v_b_5126_, v___y_5128_, v___y_5132_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_);
return v___x_5139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9___boxed(lean_object** _args){
lean_object* v___x_5140_ = _args[0];
lean_object* v_a_5141_ = _args[1];
lean_object* v_as_5142_ = _args[2];
lean_object* v_i_5143_ = _args[3];
lean_object* v_stop_5144_ = _args[4];
lean_object* v_b_5145_ = _args[5];
lean_object* v___y_5146_ = _args[6];
lean_object* v___y_5147_ = _args[7];
lean_object* v___y_5148_ = _args[8];
lean_object* v___y_5149_ = _args[9];
lean_object* v___y_5150_ = _args[10];
lean_object* v___y_5151_ = _args[11];
lean_object* v___y_5152_ = _args[12];
lean_object* v___y_5153_ = _args[13];
lean_object* v___y_5154_ = _args[14];
lean_object* v___y_5155_ = _args[15];
lean_object* v___y_5156_ = _args[16];
lean_object* v___y_5157_ = _args[17];
_start:
{
size_t v_i_boxed_5158_; size_t v_stop_boxed_5159_; lean_object* v_res_5160_; 
v_i_boxed_5158_ = lean_unbox_usize(v_i_5143_);
lean_dec(v_i_5143_);
v_stop_boxed_5159_ = lean_unbox_usize(v_stop_5144_);
lean_dec(v_stop_5144_);
v_res_5160_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__4_spec__9(v___x_5140_, v_a_5141_, v_as_5142_, v_i_boxed_5158_, v_stop_boxed_5159_, v_b_5145_, v___y_5146_, v___y_5147_, v___y_5148_, v___y_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_, v___y_5156_);
lean_dec(v___y_5156_);
lean_dec_ref(v___y_5155_);
lean_dec(v___y_5154_);
lean_dec_ref(v___y_5153_);
lean_dec(v___y_5152_);
lean_dec_ref(v___y_5151_);
lean_dec(v___y_5150_);
lean_dec_ref(v___y_5149_);
lean_dec(v___y_5148_);
lean_dec(v___y_5147_);
lean_dec_ref(v___y_5146_);
lean_dec_ref(v_as_5142_);
return v_res_5160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(lean_object* v_a_5161_, lean_object* v_a_5162_, lean_object* v_as_5163_, size_t v_i_5164_, size_t v_stop_5165_, lean_object* v_b_5166_, lean_object* v___y_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_, lean_object* v___y_5172_, lean_object* v___y_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_){
_start:
{
lean_object* v___x_5179_; 
v___x_5179_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___redArg(v_a_5161_, v_a_5162_, v_as_5163_, v_i_5164_, v_stop_5165_, v_b_5166_, v___y_5168_, v___y_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_);
return v___x_5179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17___boxed(lean_object** _args){
lean_object* v_a_5180_ = _args[0];
lean_object* v_a_5181_ = _args[1];
lean_object* v_as_5182_ = _args[2];
lean_object* v_i_5183_ = _args[3];
lean_object* v_stop_5184_ = _args[4];
lean_object* v_b_5185_ = _args[5];
lean_object* v___y_5186_ = _args[6];
lean_object* v___y_5187_ = _args[7];
lean_object* v___y_5188_ = _args[8];
lean_object* v___y_5189_ = _args[9];
lean_object* v___y_5190_ = _args[10];
lean_object* v___y_5191_ = _args[11];
lean_object* v___y_5192_ = _args[12];
lean_object* v___y_5193_ = _args[13];
lean_object* v___y_5194_ = _args[14];
lean_object* v___y_5195_ = _args[15];
lean_object* v___y_5196_ = _args[16];
lean_object* v___y_5197_ = _args[17];
_start:
{
size_t v_i_boxed_5198_; size_t v_stop_boxed_5199_; lean_object* v_res_5200_; 
v_i_boxed_5198_ = lean_unbox_usize(v_i_5183_);
lean_dec(v_i_5183_);
v_stop_boxed_5199_ = lean_unbox_usize(v_stop_5184_);
lean_dec(v_stop_5184_);
v_res_5200_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__1_spec__8_spec__17(v_a_5180_, v_a_5181_, v_as_5182_, v_i_boxed_5198_, v_stop_boxed_5199_, v_b_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_, v___y_5192_, v___y_5193_, v___y_5194_, v___y_5195_, v___y_5196_);
lean_dec(v___y_5196_);
lean_dec_ref(v___y_5195_);
lean_dec(v___y_5194_);
lean_dec_ref(v___y_5193_);
lean_dec(v___y_5192_);
lean_dec_ref(v___y_5191_);
lean_dec(v___y_5190_);
lean_dec_ref(v___y_5189_);
lean_dec(v___y_5188_);
lean_dec(v___y_5187_);
lean_dec(v___y_5186_);
lean_dec_ref(v_as_5182_);
return v_res_5200_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_5201_, lean_object* v_keys_5202_, lean_object* v_vals_5203_, lean_object* v_heq_5204_, lean_object* v_i_5205_, lean_object* v_k_5206_){
_start:
{
uint8_t v___x_5207_; 
v___x_5207_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___redArg(v_keys_5202_, v_i_5205_, v_k_5206_);
return v___x_5207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b2_5208_, lean_object* v_keys_5209_, lean_object* v_vals_5210_, lean_object* v_heq_5211_, lean_object* v_i_5212_, lean_object* v_k_5213_){
_start:
{
uint8_t v_res_5214_; lean_object* v_r_5215_; 
v_res_5214_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__0_spec__1_spec__5(v_00_u03b2_5208_, v_keys_5209_, v_vals_5210_, v_heq_5211_, v_i_5212_, v_k_5213_);
lean_dec_ref(v_k_5213_);
lean_dec_ref(v_vals_5210_);
lean_dec_ref(v_keys_5209_);
v_r_5215_ = lean_box(v_res_5214_);
return v_r_5215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10(lean_object* v_00_u03b2_5216_, lean_object* v_n_5217_, lean_object* v_k_5218_, lean_object* v_v_5219_){
_start:
{
lean_object* v___x_5220_; 
v___x_5220_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10___redArg(v_n_5217_, v_k_5218_, v_v_5219_);
return v___x_5220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(lean_object* v_00_u03b2_5221_, size_t v_depth_5222_, lean_object* v_keys_5223_, lean_object* v_vals_5224_, lean_object* v_heq_5225_, lean_object* v_i_5226_, lean_object* v_entries_5227_){
_start:
{
lean_object* v___x_5228_; 
v___x_5228_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___redArg(v_depth_5222_, v_keys_5223_, v_vals_5224_, v_i_5226_, v_entries_5227_);
return v___x_5228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11___boxed(lean_object* v_00_u03b2_5229_, lean_object* v_depth_5230_, lean_object* v_keys_5231_, lean_object* v_vals_5232_, lean_object* v_heq_5233_, lean_object* v_i_5234_, lean_object* v_entries_5235_){
_start:
{
size_t v_depth_boxed_5236_; lean_object* v_res_5237_; 
v_depth_boxed_5236_ = lean_unbox_usize(v_depth_5230_);
lean_dec(v_depth_5230_);
v_res_5237_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__11(v_00_u03b2_5229_, v_depth_boxed_5236_, v_keys_5231_, v_vals_5232_, v_heq_5233_, v_i_5234_, v_entries_5235_);
lean_dec_ref(v_vals_5232_);
lean_dec_ref(v_keys_5231_);
return v_res_5237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15(lean_object* v_00_u03b2_5238_, lean_object* v_x_5239_, lean_object* v_x_5240_, lean_object* v_x_5241_, lean_object* v_x_5242_){
_start:
{
lean_object* v___x_5243_; 
v___x_5243_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2_spec__5_spec__10_spec__15___redArg(v_x_5239_, v_x_5240_, v_x_5241_, v_x_5242_);
return v___x_5243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(lean_object* v_e_5244_, lean_object* v_a_5245_, lean_object* v_a_5246_, lean_object* v_a_5247_, lean_object* v_a_5248_, lean_object* v_a_5249_, lean_object* v_a_5250_, lean_object* v_a_5251_, lean_object* v_a_5252_, lean_object* v_a_5253_, lean_object* v_a_5254_){
_start:
{
lean_object* v___x_5260_; 
lean_inc_ref(v_e_5244_);
v___x_5260_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_5244_, v_a_5252_);
if (lean_obj_tag(v___x_5260_) == 0)
{
lean_object* v_a_5261_; lean_object* v___x_5262_; uint8_t v___x_5263_; 
v_a_5261_ = lean_ctor_get(v___x_5260_, 0);
lean_inc(v_a_5261_);
lean_dec_ref_known(v___x_5260_, 1);
v___x_5262_ = l_Lean_Expr_cleanupAnnotations(v_a_5261_);
lean_dec(v_a_5261_);
v___x_5263_ = l_Lean_Expr_isApp(v___x_5262_);
if (v___x_5263_ == 0)
{
lean_dec_ref(v___x_5262_);
lean_dec_ref(v_e_5244_);
goto v___jp_5256_;
}
else
{
lean_object* v___x_5264_; uint8_t v___x_5265_; 
v___x_5264_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5262_);
v___x_5265_ = l_Lean_Expr_isApp(v___x_5264_);
if (v___x_5265_ == 0)
{
lean_dec_ref(v___x_5264_);
lean_dec_ref(v___x_5262_);
lean_dec_ref(v_e_5244_);
goto v___jp_5256_;
}
else
{
lean_object* v___x_5266_; uint8_t v___x_5267_; 
v___x_5266_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5264_);
v___x_5267_ = l_Lean_Expr_isApp(v___x_5266_);
if (v___x_5267_ == 0)
{
lean_dec_ref(v___x_5266_);
lean_dec_ref(v___x_5264_);
lean_dec_ref(v___x_5262_);
lean_dec_ref(v_e_5244_);
goto v___jp_5256_;
}
else
{
lean_object* v___x_5268_; lean_object* v___x_5269_; uint8_t v___x_5270_; 
v___x_5268_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5266_);
v___x_5269_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isInvInst_spec__0___closed__6));
v___x_5270_ = l_Lean_Expr_isConstOf(v___x_5268_, v___x_5269_);
lean_dec_ref(v___x_5268_);
if (v___x_5270_ == 0)
{
lean_dec_ref(v___x_5266_);
lean_dec_ref(v___x_5264_);
lean_dec_ref(v___x_5262_);
lean_dec_ref(v_e_5244_);
goto v___jp_5256_;
}
else
{
lean_object* v_arg_5271_; lean_object* v_arg_5272_; lean_object* v_arg_5273_; lean_object* v___x_5274_; 
v_arg_5271_ = lean_ctor_get(v___x_5262_, 1);
lean_inc_ref(v_arg_5271_);
lean_dec_ref(v___x_5262_);
v_arg_5272_ = lean_ctor_get(v___x_5264_, 1);
lean_inc_ref(v_arg_5272_);
lean_dec_ref(v___x_5264_);
v_arg_5273_ = lean_ctor_get(v___x_5266_, 1);
lean_inc_ref(v_arg_5273_);
lean_dec_ref(v___x_5266_);
v___x_5274_ = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_arg_5273_, v_a_5249_, v_a_5250_, v_a_5251_, v_a_5252_, v_a_5253_, v_a_5254_);
if (lean_obj_tag(v___x_5274_) == 0)
{
lean_object* v_a_5275_; lean_object* v___x_5277_; uint8_t v_isShared_5278_; uint8_t v_isSharedCheck_5304_; 
v_a_5275_ = lean_ctor_get(v___x_5274_, 0);
v_isSharedCheck_5304_ = !lean_is_exclusive(v___x_5274_);
if (v_isSharedCheck_5304_ == 0)
{
v___x_5277_ = v___x_5274_;
v_isShared_5278_ = v_isSharedCheck_5304_;
goto v_resetjp_5276_;
}
else
{
lean_inc(v_a_5275_);
lean_dec(v___x_5274_);
v___x_5277_ = lean_box(0);
v_isShared_5278_ = v_isSharedCheck_5304_;
goto v_resetjp_5276_;
}
v_resetjp_5276_:
{
if (lean_obj_tag(v_a_5275_) == 1)
{
lean_object* v_val_5279_; uint8_t v___x_5280_; lean_object* v___x_5281_; lean_object* v___x_5282_; 
lean_del_object(v___x_5277_);
v_val_5279_ = lean_ctor_get(v_a_5275_, 0);
lean_inc(v_val_5279_);
lean_dec_ref_known(v_a_5275_, 1);
v___x_5280_ = 0;
v___x_5281_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5281_, 0, v_val_5279_);
lean_ctor_set_uint8(v___x_5281_, sizeof(void*)*1, v___x_5280_);
v___x_5282_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processInv(v_e_5244_, v_arg_5272_, v_arg_5271_, v___x_5281_, v_a_5245_, v_a_5246_, v_a_5247_, v_a_5248_, v_a_5249_, v_a_5250_, v_a_5251_, v_a_5252_, v_a_5253_, v_a_5254_);
lean_dec_ref_known(v___x_5281_, 1);
lean_dec_ref(v_arg_5272_);
if (lean_obj_tag(v___x_5282_) == 0)
{
lean_object* v___x_5284_; uint8_t v_isShared_5285_; uint8_t v_isSharedCheck_5290_; 
v_isSharedCheck_5290_ = !lean_is_exclusive(v___x_5282_);
if (v_isSharedCheck_5290_ == 0)
{
lean_object* v_unused_5291_; 
v_unused_5291_ = lean_ctor_get(v___x_5282_, 0);
lean_dec(v_unused_5291_);
v___x_5284_ = v___x_5282_;
v_isShared_5285_ = v_isSharedCheck_5290_;
goto v_resetjp_5283_;
}
else
{
lean_dec(v___x_5282_);
v___x_5284_ = lean_box(0);
v_isShared_5285_ = v_isSharedCheck_5290_;
goto v_resetjp_5283_;
}
v_resetjp_5283_:
{
lean_object* v___x_5286_; lean_object* v___x_5288_; 
v___x_5286_ = lean_box(v___x_5270_);
if (v_isShared_5285_ == 0)
{
lean_ctor_set(v___x_5284_, 0, v___x_5286_);
v___x_5288_ = v___x_5284_;
goto v_reusejp_5287_;
}
else
{
lean_object* v_reuseFailAlloc_5289_; 
v_reuseFailAlloc_5289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5289_, 0, v___x_5286_);
v___x_5288_ = v_reuseFailAlloc_5289_;
goto v_reusejp_5287_;
}
v_reusejp_5287_:
{
return v___x_5288_;
}
}
}
else
{
lean_object* v_a_5292_; lean_object* v___x_5294_; uint8_t v_isShared_5295_; uint8_t v_isSharedCheck_5299_; 
v_a_5292_ = lean_ctor_get(v___x_5282_, 0);
v_isSharedCheck_5299_ = !lean_is_exclusive(v___x_5282_);
if (v_isSharedCheck_5299_ == 0)
{
v___x_5294_ = v___x_5282_;
v_isShared_5295_ = v_isSharedCheck_5299_;
goto v_resetjp_5293_;
}
else
{
lean_inc(v_a_5292_);
lean_dec(v___x_5282_);
v___x_5294_ = lean_box(0);
v_isShared_5295_ = v_isSharedCheck_5299_;
goto v_resetjp_5293_;
}
v_resetjp_5293_:
{
lean_object* v___x_5297_; 
if (v_isShared_5295_ == 0)
{
v___x_5297_ = v___x_5294_;
goto v_reusejp_5296_;
}
else
{
lean_object* v_reuseFailAlloc_5298_; 
v_reuseFailAlloc_5298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5298_, 0, v_a_5292_);
v___x_5297_ = v_reuseFailAlloc_5298_;
goto v_reusejp_5296_;
}
v_reusejp_5296_:
{
return v___x_5297_;
}
}
}
}
else
{
lean_object* v___x_5300_; lean_object* v___x_5302_; 
lean_dec(v_a_5275_);
lean_dec_ref(v_arg_5272_);
lean_dec_ref(v_arg_5271_);
lean_dec_ref(v_e_5244_);
v___x_5300_ = lean_box(v___x_5270_);
if (v_isShared_5278_ == 0)
{
lean_ctor_set(v___x_5277_, 0, v___x_5300_);
v___x_5302_ = v___x_5277_;
goto v_reusejp_5301_;
}
else
{
lean_object* v_reuseFailAlloc_5303_; 
v_reuseFailAlloc_5303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5303_, 0, v___x_5300_);
v___x_5302_ = v_reuseFailAlloc_5303_;
goto v_reusejp_5301_;
}
v_reusejp_5301_:
{
return v___x_5302_;
}
}
}
}
else
{
lean_object* v_a_5305_; lean_object* v___x_5307_; uint8_t v_isShared_5308_; uint8_t v_isSharedCheck_5312_; 
lean_dec_ref(v_arg_5272_);
lean_dec_ref(v_arg_5271_);
lean_dec_ref(v_e_5244_);
v_a_5305_ = lean_ctor_get(v___x_5274_, 0);
v_isSharedCheck_5312_ = !lean_is_exclusive(v___x_5274_);
if (v_isSharedCheck_5312_ == 0)
{
v___x_5307_ = v___x_5274_;
v_isShared_5308_ = v_isSharedCheck_5312_;
goto v_resetjp_5306_;
}
else
{
lean_inc(v_a_5305_);
lean_dec(v___x_5274_);
v___x_5307_ = lean_box(0);
v_isShared_5308_ = v_isSharedCheck_5312_;
goto v_resetjp_5306_;
}
v_resetjp_5306_:
{
lean_object* v___x_5310_; 
if (v_isShared_5308_ == 0)
{
v___x_5310_ = v___x_5307_;
goto v_reusejp_5309_;
}
else
{
lean_object* v_reuseFailAlloc_5311_; 
v_reuseFailAlloc_5311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5311_, 0, v_a_5305_);
v___x_5310_ = v_reuseFailAlloc_5311_;
goto v_reusejp_5309_;
}
v_reusejp_5309_:
{
return v___x_5310_;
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
lean_object* v_a_5313_; lean_object* v___x_5315_; uint8_t v_isShared_5316_; uint8_t v_isSharedCheck_5320_; 
lean_dec_ref(v_e_5244_);
v_a_5313_ = lean_ctor_get(v___x_5260_, 0);
v_isSharedCheck_5320_ = !lean_is_exclusive(v___x_5260_);
if (v_isSharedCheck_5320_ == 0)
{
v___x_5315_ = v___x_5260_;
v_isShared_5316_ = v_isSharedCheck_5320_;
goto v_resetjp_5314_;
}
else
{
lean_inc(v_a_5313_);
lean_dec(v___x_5260_);
v___x_5315_ = lean_box(0);
v_isShared_5316_ = v_isSharedCheck_5320_;
goto v_resetjp_5314_;
}
v_resetjp_5314_:
{
lean_object* v___x_5318_; 
if (v_isShared_5316_ == 0)
{
v___x_5318_ = v___x_5315_;
goto v_reusejp_5317_;
}
else
{
lean_object* v_reuseFailAlloc_5319_; 
v_reuseFailAlloc_5319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5319_, 0, v_a_5313_);
v___x_5318_ = v_reuseFailAlloc_5319_;
goto v_reusejp_5317_;
}
v_reusejp_5317_:
{
return v___x_5318_;
}
}
}
v___jp_5256_:
{
uint8_t v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; 
v___x_5257_ = 0;
v___x_5258_ = lean_box(v___x_5257_);
v___x_5259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5259_, 0, v___x_5258_);
return v___x_5259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv___boxed(lean_object* v_e_5321_, lean_object* v_a_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_, lean_object* v_a_5325_, lean_object* v_a_5326_, lean_object* v_a_5327_, lean_object* v_a_5328_, lean_object* v_a_5329_, lean_object* v_a_5330_, lean_object* v_a_5331_, lean_object* v_a_5332_){
_start:
{
lean_object* v_res_5333_; 
v_res_5333_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(v_e_5321_, v_a_5322_, v_a_5323_, v_a_5324_, v_a_5325_, v_a_5326_, v_a_5327_, v_a_5328_, v_a_5329_, v_a_5330_, v_a_5331_);
lean_dec(v_a_5331_);
lean_dec_ref(v_a_5330_);
lean_dec(v_a_5329_);
lean_dec_ref(v_a_5328_);
lean_dec(v_a_5327_);
lean_dec_ref(v_a_5326_);
lean_dec(v_a_5325_);
lean_dec_ref(v_a_5324_);
lean_dec(v_a_5323_);
lean_dec(v_a_5322_);
return v_res_5333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0(lean_object* v_e_5334_, lean_object* v_val_5335_, lean_object* v_s_5336_){
_start:
{
lean_object* v_toRingState_5337_; lean_object* v_denoteEntries_5338_; lean_object* v_nextId_5339_; lean_object* v_steps_5340_; lean_object* v_queue_5341_; lean_object* v_basis_5342_; lean_object* v_diseqs_5343_; uint8_t v_recheck_5344_; lean_object* v_invSet_5345_; lean_object* v_powIdentityVarCount_5346_; lean_object* v_numEq0_x3f_5347_; uint8_t v_numEq0Updated_5348_; lean_object* v___x_5350_; uint8_t v_isShared_5351_; uint8_t v_isSharedCheck_5371_; 
v_toRingState_5337_ = lean_ctor_get(v_s_5336_, 0);
v_denoteEntries_5338_ = lean_ctor_get(v_s_5336_, 1);
v_nextId_5339_ = lean_ctor_get(v_s_5336_, 2);
v_steps_5340_ = lean_ctor_get(v_s_5336_, 3);
v_queue_5341_ = lean_ctor_get(v_s_5336_, 4);
v_basis_5342_ = lean_ctor_get(v_s_5336_, 5);
v_diseqs_5343_ = lean_ctor_get(v_s_5336_, 6);
v_recheck_5344_ = lean_ctor_get_uint8(v_s_5336_, sizeof(void*)*10);
v_invSet_5345_ = lean_ctor_get(v_s_5336_, 7);
v_powIdentityVarCount_5346_ = lean_ctor_get(v_s_5336_, 8);
v_numEq0_x3f_5347_ = lean_ctor_get(v_s_5336_, 9);
v_numEq0Updated_5348_ = lean_ctor_get_uint8(v_s_5336_, sizeof(void*)*10 + 1);
v_isSharedCheck_5371_ = !lean_is_exclusive(v_s_5336_);
if (v_isSharedCheck_5371_ == 0)
{
v___x_5350_ = v_s_5336_;
v_isShared_5351_ = v_isSharedCheck_5371_;
goto v_resetjp_5349_;
}
else
{
lean_inc(v_numEq0_x3f_5347_);
lean_inc(v_powIdentityVarCount_5346_);
lean_inc(v_invSet_5345_);
lean_inc(v_diseqs_5343_);
lean_inc(v_basis_5342_);
lean_inc(v_queue_5341_);
lean_inc(v_steps_5340_);
lean_inc(v_nextId_5339_);
lean_inc(v_denoteEntries_5338_);
lean_inc(v_toRingState_5337_);
lean_dec(v_s_5336_);
v___x_5350_ = lean_box(0);
v_isShared_5351_ = v_isSharedCheck_5371_;
goto v_resetjp_5349_;
}
v_resetjp_5349_:
{
lean_object* v_vars_5352_; lean_object* v_varMap_5353_; lean_object* v_denote_5354_; lean_object* v_natCastSet_5355_; lean_object* v_natCasts_5356_; uint8_t v_hasIntCast_5357_; lean_object* v___x_5359_; uint8_t v_isShared_5360_; uint8_t v_isSharedCheck_5370_; 
v_vars_5352_ = lean_ctor_get(v_toRingState_5337_, 0);
v_varMap_5353_ = lean_ctor_get(v_toRingState_5337_, 1);
v_denote_5354_ = lean_ctor_get(v_toRingState_5337_, 2);
v_natCastSet_5355_ = lean_ctor_get(v_toRingState_5337_, 3);
v_natCasts_5356_ = lean_ctor_get(v_toRingState_5337_, 4);
v_hasIntCast_5357_ = lean_ctor_get_uint8(v_toRingState_5337_, sizeof(void*)*5);
v_isSharedCheck_5370_ = !lean_is_exclusive(v_toRingState_5337_);
if (v_isSharedCheck_5370_ == 0)
{
v___x_5359_ = v_toRingState_5337_;
v_isShared_5360_ = v_isSharedCheck_5370_;
goto v_resetjp_5358_;
}
else
{
lean_inc(v_natCasts_5356_);
lean_inc(v_natCastSet_5355_);
lean_inc(v_denote_5354_);
lean_inc(v_varMap_5353_);
lean_inc(v_vars_5352_);
lean_dec(v_toRingState_5337_);
v___x_5359_ = lean_box(0);
v_isShared_5360_ = v_isSharedCheck_5370_;
goto v_resetjp_5358_;
}
v_resetjp_5358_:
{
lean_object* v___x_5361_; lean_object* v___x_5363_; 
lean_inc_ref(v_val_5335_);
lean_inc_ref(v_e_5334_);
v___x_5361_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_5354_, v_e_5334_, v_val_5335_);
if (v_isShared_5360_ == 0)
{
lean_ctor_set(v___x_5359_, 2, v___x_5361_);
v___x_5363_ = v___x_5359_;
goto v_reusejp_5362_;
}
else
{
lean_object* v_reuseFailAlloc_5369_; 
v_reuseFailAlloc_5369_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5369_, 0, v_vars_5352_);
lean_ctor_set(v_reuseFailAlloc_5369_, 1, v_varMap_5353_);
lean_ctor_set(v_reuseFailAlloc_5369_, 2, v___x_5361_);
lean_ctor_set(v_reuseFailAlloc_5369_, 3, v_natCastSet_5355_);
lean_ctor_set(v_reuseFailAlloc_5369_, 4, v_natCasts_5356_);
lean_ctor_set_uint8(v_reuseFailAlloc_5369_, sizeof(void*)*5, v_hasIntCast_5357_);
v___x_5363_ = v_reuseFailAlloc_5369_;
goto v_reusejp_5362_;
}
v_reusejp_5362_:
{
lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5367_; 
v___x_5364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5364_, 0, v_e_5334_);
lean_ctor_set(v___x_5364_, 1, v_val_5335_);
v___x_5365_ = l_Lean_PersistentArray_push___redArg(v_denoteEntries_5338_, v___x_5364_);
if (v_isShared_5351_ == 0)
{
lean_ctor_set(v___x_5350_, 1, v___x_5365_);
lean_ctor_set(v___x_5350_, 0, v___x_5363_);
v___x_5367_ = v___x_5350_;
goto v_reusejp_5366_;
}
else
{
lean_object* v_reuseFailAlloc_5368_; 
v_reuseFailAlloc_5368_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_5368_, 0, v___x_5363_);
lean_ctor_set(v_reuseFailAlloc_5368_, 1, v___x_5365_);
lean_ctor_set(v_reuseFailAlloc_5368_, 2, v_nextId_5339_);
lean_ctor_set(v_reuseFailAlloc_5368_, 3, v_steps_5340_);
lean_ctor_set(v_reuseFailAlloc_5368_, 4, v_queue_5341_);
lean_ctor_set(v_reuseFailAlloc_5368_, 5, v_basis_5342_);
lean_ctor_set(v_reuseFailAlloc_5368_, 6, v_diseqs_5343_);
lean_ctor_set(v_reuseFailAlloc_5368_, 7, v_invSet_5345_);
lean_ctor_set(v_reuseFailAlloc_5368_, 8, v_powIdentityVarCount_5346_);
lean_ctor_set(v_reuseFailAlloc_5368_, 9, v_numEq0_x3f_5347_);
lean_ctor_set_uint8(v_reuseFailAlloc_5368_, sizeof(void*)*10, v_recheck_5344_);
lean_ctor_set_uint8(v_reuseFailAlloc_5368_, sizeof(void*)*10 + 1, v_numEq0Updated_5348_);
v___x_5367_ = v_reuseFailAlloc_5368_;
goto v_reusejp_5366_;
}
v_reusejp_5366_:
{
return v___x_5367_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1(lean_object* v_e_5372_, lean_object* v_val_5373_, lean_object* v_s_5374_){
_start:
{
lean_object* v_denote_5375_; lean_object* v_vars_5376_; lean_object* v_varMap_5377_; lean_object* v___x_5379_; uint8_t v_isShared_5380_; uint8_t v_isSharedCheck_5385_; 
v_denote_5375_ = lean_ctor_get(v_s_5374_, 0);
v_vars_5376_ = lean_ctor_get(v_s_5374_, 1);
v_varMap_5377_ = lean_ctor_get(v_s_5374_, 2);
v_isSharedCheck_5385_ = !lean_is_exclusive(v_s_5374_);
if (v_isSharedCheck_5385_ == 0)
{
v___x_5379_ = v_s_5374_;
v_isShared_5380_ = v_isSharedCheck_5385_;
goto v_resetjp_5378_;
}
else
{
lean_inc(v_varMap_5377_);
lean_inc(v_vars_5376_);
lean_inc(v_denote_5375_);
lean_dec(v_s_5374_);
v___x_5379_ = lean_box(0);
v_isShared_5380_ = v_isSharedCheck_5385_;
goto v_resetjp_5378_;
}
v_resetjp_5378_:
{
lean_object* v___x_5381_; lean_object* v___x_5383_; 
v___x_5381_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_5375_, v_e_5372_, v_val_5373_);
if (v_isShared_5380_ == 0)
{
lean_ctor_set(v___x_5379_, 0, v___x_5381_);
v___x_5383_ = v___x_5379_;
goto v_reusejp_5382_;
}
else
{
lean_object* v_reuseFailAlloc_5384_; 
v_reuseFailAlloc_5384_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5384_, 0, v___x_5381_);
lean_ctor_set(v_reuseFailAlloc_5384_, 1, v_vars_5376_);
lean_ctor_set(v_reuseFailAlloc_5384_, 2, v_varMap_5377_);
v___x_5383_ = v_reuseFailAlloc_5384_;
goto v_reusejp_5382_;
}
v_reusejp_5382_:
{
return v___x_5383_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2(lean_object* v_e_5386_, lean_object* v_val_5387_, lean_object* v_s_5388_){
_start:
{
lean_object* v_vars_5389_; lean_object* v_varMap_5390_; lean_object* v_denote_5391_; lean_object* v_natCastSet_5392_; lean_object* v_natCasts_5393_; uint8_t v_hasIntCast_5394_; lean_object* v___x_5396_; uint8_t v_isShared_5397_; uint8_t v_isSharedCheck_5402_; 
v_vars_5389_ = lean_ctor_get(v_s_5388_, 0);
v_varMap_5390_ = lean_ctor_get(v_s_5388_, 1);
v_denote_5391_ = lean_ctor_get(v_s_5388_, 2);
v_natCastSet_5392_ = lean_ctor_get(v_s_5388_, 3);
v_natCasts_5393_ = lean_ctor_get(v_s_5388_, 4);
v_hasIntCast_5394_ = lean_ctor_get_uint8(v_s_5388_, sizeof(void*)*5);
v_isSharedCheck_5402_ = !lean_is_exclusive(v_s_5388_);
if (v_isSharedCheck_5402_ == 0)
{
v___x_5396_ = v_s_5388_;
v_isShared_5397_ = v_isSharedCheck_5402_;
goto v_resetjp_5395_;
}
else
{
lean_inc(v_natCasts_5393_);
lean_inc(v_natCastSet_5392_);
lean_inc(v_denote_5391_);
lean_inc(v_varMap_5390_);
lean_inc(v_vars_5389_);
lean_dec(v_s_5388_);
v___x_5396_ = lean_box(0);
v_isShared_5397_ = v_isSharedCheck_5402_;
goto v_resetjp_5395_;
}
v_resetjp_5395_:
{
lean_object* v___x_5398_; lean_object* v___x_5400_; 
v___x_5398_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processCast___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast_spec__0_spec__2___redArg(v_denote_5391_, v_e_5386_, v_val_5387_);
if (v_isShared_5397_ == 0)
{
lean_ctor_set(v___x_5396_, 2, v___x_5398_);
v___x_5400_ = v___x_5396_;
goto v_reusejp_5399_;
}
else
{
lean_object* v_reuseFailAlloc_5401_; 
v_reuseFailAlloc_5401_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5401_, 0, v_vars_5389_);
lean_ctor_set(v_reuseFailAlloc_5401_, 1, v_varMap_5390_);
lean_ctor_set(v_reuseFailAlloc_5401_, 2, v___x_5398_);
lean_ctor_set(v_reuseFailAlloc_5401_, 3, v_natCastSet_5392_);
lean_ctor_set(v_reuseFailAlloc_5401_, 4, v_natCasts_5393_);
lean_ctor_set_uint8(v_reuseFailAlloc_5401_, sizeof(void*)*5, v_hasIntCast_5394_);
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
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(lean_object* v_cls_5403_, lean_object* v_msg_5404_, lean_object* v___y_5405_, lean_object* v___y_5406_, lean_object* v___y_5407_, lean_object* v___y_5408_){
_start:
{
lean_object* v_ref_5410_; lean_object* v___x_5411_; lean_object* v_a_5412_; lean_object* v___x_5414_; uint8_t v_isShared_5415_; uint8_t v_isSharedCheck_5457_; 
v_ref_5410_ = lean_ctor_get(v___y_5407_, 2);
v___x_5411_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5404_, v___y_5405_, v___y_5406_, v___y_5407_, v___y_5408_);
v_a_5412_ = lean_ctor_get(v___x_5411_, 0);
v_isSharedCheck_5457_ = !lean_is_exclusive(v___x_5411_);
if (v_isSharedCheck_5457_ == 0)
{
v___x_5414_ = v___x_5411_;
v_isShared_5415_ = v_isSharedCheck_5457_;
goto v_resetjp_5413_;
}
else
{
lean_inc(v_a_5412_);
lean_dec(v___x_5411_);
v___x_5414_ = lean_box(0);
v_isShared_5415_ = v_isSharedCheck_5457_;
goto v_resetjp_5413_;
}
v_resetjp_5413_:
{
lean_object* v___x_5416_; lean_object* v_traceState_5417_; lean_object* v_env_5418_; lean_object* v_nextMacroScope_5419_; lean_object* v_ngen_5420_; lean_object* v_auxDeclNGen_5421_; lean_object* v_cache_5422_; lean_object* v_recordedDeps_5423_; lean_object* v_messages_5424_; lean_object* v_infoState_5425_; lean_object* v_snapshotTasks_5426_; lean_object* v___x_5428_; uint8_t v_isShared_5429_; uint8_t v_isSharedCheck_5456_; 
v___x_5416_ = lean_st_ref_take(v___y_5408_);
v_traceState_5417_ = lean_ctor_get(v___x_5416_, 4);
v_env_5418_ = lean_ctor_get(v___x_5416_, 0);
v_nextMacroScope_5419_ = lean_ctor_get(v___x_5416_, 1);
v_ngen_5420_ = lean_ctor_get(v___x_5416_, 2);
v_auxDeclNGen_5421_ = lean_ctor_get(v___x_5416_, 3);
v_cache_5422_ = lean_ctor_get(v___x_5416_, 5);
v_recordedDeps_5423_ = lean_ctor_get(v___x_5416_, 6);
v_messages_5424_ = lean_ctor_get(v___x_5416_, 7);
v_infoState_5425_ = lean_ctor_get(v___x_5416_, 8);
v_snapshotTasks_5426_ = lean_ctor_get(v___x_5416_, 9);
v_isSharedCheck_5456_ = !lean_is_exclusive(v___x_5416_);
if (v_isSharedCheck_5456_ == 0)
{
v___x_5428_ = v___x_5416_;
v_isShared_5429_ = v_isSharedCheck_5456_;
goto v_resetjp_5427_;
}
else
{
lean_inc(v_snapshotTasks_5426_);
lean_inc(v_infoState_5425_);
lean_inc(v_messages_5424_);
lean_inc(v_recordedDeps_5423_);
lean_inc(v_cache_5422_);
lean_inc(v_traceState_5417_);
lean_inc(v_auxDeclNGen_5421_);
lean_inc(v_ngen_5420_);
lean_inc(v_nextMacroScope_5419_);
lean_inc(v_env_5418_);
lean_dec(v___x_5416_);
v___x_5428_ = lean_box(0);
v_isShared_5429_ = v_isSharedCheck_5456_;
goto v_resetjp_5427_;
}
v_resetjp_5427_:
{
uint64_t v_tid_5430_; lean_object* v_traces_5431_; lean_object* v___x_5433_; uint8_t v_isShared_5434_; uint8_t v_isSharedCheck_5455_; 
v_tid_5430_ = lean_ctor_get_uint64(v_traceState_5417_, sizeof(void*)*1);
v_traces_5431_ = lean_ctor_get(v_traceState_5417_, 0);
v_isSharedCheck_5455_ = !lean_is_exclusive(v_traceState_5417_);
if (v_isSharedCheck_5455_ == 0)
{
v___x_5433_ = v_traceState_5417_;
v_isShared_5434_ = v_isSharedCheck_5455_;
goto v_resetjp_5432_;
}
else
{
lean_inc(v_traces_5431_);
lean_dec(v_traceState_5417_);
v___x_5433_ = lean_box(0);
v_isShared_5434_ = v_isSharedCheck_5455_;
goto v_resetjp_5432_;
}
v_resetjp_5432_:
{
lean_object* v___x_5435_; lean_object* v___x_5436_; double v___x_5437_; uint8_t v___x_5438_; lean_object* v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; lean_object* v___x_5444_; lean_object* v___x_5446_; 
v___x_5435_ = lean_box(0);
v___x_5436_ = lean_box(0);
v___x_5437_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0);
v___x_5438_ = 0;
v___x_5439_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_5440_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5440_, 0, v_cls_5403_);
lean_ctor_set(v___x_5440_, 1, v___x_5436_);
lean_ctor_set(v___x_5440_, 2, v___x_5439_);
lean_ctor_set_float(v___x_5440_, sizeof(void*)*3, v___x_5437_);
lean_ctor_set_float(v___x_5440_, sizeof(void*)*3 + 8, v___x_5437_);
lean_ctor_set_uint8(v___x_5440_, sizeof(void*)*3 + 16, v___x_5438_);
v___x_5441_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2));
v___x_5442_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_5442_, 0, v___x_5440_);
lean_ctor_set(v___x_5442_, 1, v_a_5412_);
lean_ctor_set(v___x_5442_, 2, v___x_5441_);
lean_inc(v_ref_5410_);
v___x_5443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5443_, 0, v_ref_5410_);
lean_ctor_set(v___x_5443_, 1, v___x_5442_);
v___x_5444_ = l_Lean_PersistentArray_push___redArg(v_traces_5431_, v___x_5443_);
if (v_isShared_5434_ == 0)
{
lean_ctor_set(v___x_5433_, 0, v___x_5444_);
v___x_5446_ = v___x_5433_;
goto v_reusejp_5445_;
}
else
{
lean_object* v_reuseFailAlloc_5454_; 
v_reuseFailAlloc_5454_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5454_, 0, v___x_5444_);
lean_ctor_set_uint64(v_reuseFailAlloc_5454_, sizeof(void*)*1, v_tid_5430_);
v___x_5446_ = v_reuseFailAlloc_5454_;
goto v_reusejp_5445_;
}
v_reusejp_5445_:
{
lean_object* v___x_5448_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 4, v___x_5446_);
v___x_5448_ = v___x_5428_;
goto v_reusejp_5447_;
}
else
{
lean_object* v_reuseFailAlloc_5453_; 
v_reuseFailAlloc_5453_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5453_, 0, v_env_5418_);
lean_ctor_set(v_reuseFailAlloc_5453_, 1, v_nextMacroScope_5419_);
lean_ctor_set(v_reuseFailAlloc_5453_, 2, v_ngen_5420_);
lean_ctor_set(v_reuseFailAlloc_5453_, 3, v_auxDeclNGen_5421_);
lean_ctor_set(v_reuseFailAlloc_5453_, 4, v___x_5446_);
lean_ctor_set(v_reuseFailAlloc_5453_, 5, v_cache_5422_);
lean_ctor_set(v_reuseFailAlloc_5453_, 6, v_recordedDeps_5423_);
lean_ctor_set(v_reuseFailAlloc_5453_, 7, v_messages_5424_);
lean_ctor_set(v_reuseFailAlloc_5453_, 8, v_infoState_5425_);
lean_ctor_set(v_reuseFailAlloc_5453_, 9, v_snapshotTasks_5426_);
v___x_5448_ = v_reuseFailAlloc_5453_;
goto v_reusejp_5447_;
}
v_reusejp_5447_:
{
lean_object* v___x_5449_; lean_object* v___x_5451_; 
v___x_5449_ = lean_st_ref_put(v___y_5408_, v___x_5448_);
if (v_isShared_5415_ == 0)
{
lean_ctor_set(v___x_5414_, 0, v___x_5435_);
v___x_5451_ = v___x_5414_;
goto v_reusejp_5450_;
}
else
{
lean_object* v_reuseFailAlloc_5452_; 
v_reuseFailAlloc_5452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5452_, 0, v___x_5435_);
v___x_5451_ = v_reuseFailAlloc_5452_;
goto v_reusejp_5450_;
}
v_reusejp_5450_:
{
return v___x_5451_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg___boxed(lean_object* v_cls_5458_, lean_object* v_msg_5459_, lean_object* v___y_5460_, lean_object* v___y_5461_, lean_object* v___y_5462_, lean_object* v___y_5463_, lean_object* v___y_5464_){
_start:
{
lean_object* v_res_5465_; 
v_res_5465_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v_cls_5458_, v_msg_5459_, v___y_5460_, v___y_5461_, v___y_5462_, v___y_5463_);
lean_dec(v___y_5463_);
lean_dec_ref(v___y_5462_);
lean_dec(v___y_5461_);
lean_dec_ref(v___y_5460_);
return v_res_5465_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(lean_object* v_cls_5466_, lean_object* v_msg_5467_, lean_object* v___y_5468_, lean_object* v___y_5469_, lean_object* v___y_5470_, lean_object* v___y_5471_){
_start:
{
lean_object* v_ref_5473_; lean_object* v___x_5474_; lean_object* v_a_5475_; lean_object* v___x_5477_; uint8_t v_isShared_5478_; uint8_t v_isSharedCheck_5520_; 
v_ref_5473_ = lean_ctor_get(v___y_5470_, 2);
v___x_5474_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5467_, v___y_5468_, v___y_5469_, v___y_5470_, v___y_5471_);
v_a_5475_ = lean_ctor_get(v___x_5474_, 0);
v_isSharedCheck_5520_ = !lean_is_exclusive(v___x_5474_);
if (v_isSharedCheck_5520_ == 0)
{
v___x_5477_ = v___x_5474_;
v_isShared_5478_ = v_isSharedCheck_5520_;
goto v_resetjp_5476_;
}
else
{
lean_inc(v_a_5475_);
lean_dec(v___x_5474_);
v___x_5477_ = lean_box(0);
v_isShared_5478_ = v_isSharedCheck_5520_;
goto v_resetjp_5476_;
}
v_resetjp_5476_:
{
lean_object* v___x_5479_; lean_object* v_traceState_5480_; lean_object* v_env_5481_; lean_object* v_nextMacroScope_5482_; lean_object* v_ngen_5483_; lean_object* v_auxDeclNGen_5484_; lean_object* v_cache_5485_; lean_object* v_recordedDeps_5486_; lean_object* v_messages_5487_; lean_object* v_infoState_5488_; lean_object* v_snapshotTasks_5489_; lean_object* v___x_5491_; uint8_t v_isShared_5492_; uint8_t v_isSharedCheck_5519_; 
v___x_5479_ = lean_st_ref_take(v___y_5471_);
v_traceState_5480_ = lean_ctor_get(v___x_5479_, 4);
v_env_5481_ = lean_ctor_get(v___x_5479_, 0);
v_nextMacroScope_5482_ = lean_ctor_get(v___x_5479_, 1);
v_ngen_5483_ = lean_ctor_get(v___x_5479_, 2);
v_auxDeclNGen_5484_ = lean_ctor_get(v___x_5479_, 3);
v_cache_5485_ = lean_ctor_get(v___x_5479_, 5);
v_recordedDeps_5486_ = lean_ctor_get(v___x_5479_, 6);
v_messages_5487_ = lean_ctor_get(v___x_5479_, 7);
v_infoState_5488_ = lean_ctor_get(v___x_5479_, 8);
v_snapshotTasks_5489_ = lean_ctor_get(v___x_5479_, 9);
v_isSharedCheck_5519_ = !lean_is_exclusive(v___x_5479_);
if (v_isSharedCheck_5519_ == 0)
{
v___x_5491_ = v___x_5479_;
v_isShared_5492_ = v_isSharedCheck_5519_;
goto v_resetjp_5490_;
}
else
{
lean_inc(v_snapshotTasks_5489_);
lean_inc(v_infoState_5488_);
lean_inc(v_messages_5487_);
lean_inc(v_recordedDeps_5486_);
lean_inc(v_cache_5485_);
lean_inc(v_traceState_5480_);
lean_inc(v_auxDeclNGen_5484_);
lean_inc(v_ngen_5483_);
lean_inc(v_nextMacroScope_5482_);
lean_inc(v_env_5481_);
lean_dec(v___x_5479_);
v___x_5491_ = lean_box(0);
v_isShared_5492_ = v_isSharedCheck_5519_;
goto v_resetjp_5490_;
}
v_resetjp_5490_:
{
uint64_t v_tid_5493_; lean_object* v_traces_5494_; lean_object* v___x_5496_; uint8_t v_isShared_5497_; uint8_t v_isSharedCheck_5518_; 
v_tid_5493_ = lean_ctor_get_uint64(v_traceState_5480_, sizeof(void*)*1);
v_traces_5494_ = lean_ctor_get(v_traceState_5480_, 0);
v_isSharedCheck_5518_ = !lean_is_exclusive(v_traceState_5480_);
if (v_isSharedCheck_5518_ == 0)
{
v___x_5496_ = v_traceState_5480_;
v_isShared_5497_ = v_isSharedCheck_5518_;
goto v_resetjp_5495_;
}
else
{
lean_inc(v_traces_5494_);
lean_dec(v_traceState_5480_);
v___x_5496_ = lean_box(0);
v_isShared_5497_ = v_isSharedCheck_5518_;
goto v_resetjp_5495_;
}
v_resetjp_5495_:
{
lean_object* v___x_5498_; lean_object* v___x_5499_; double v___x_5500_; uint8_t v___x_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; lean_object* v___x_5505_; lean_object* v___x_5506_; lean_object* v___x_5507_; lean_object* v___x_5509_; 
v___x_5498_ = lean_box(0);
v___x_5499_ = lean_box(0);
v___x_5500_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0);
v___x_5501_ = 0;
v___x_5502_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_5503_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5503_, 0, v_cls_5466_);
lean_ctor_set(v___x_5503_, 1, v___x_5499_);
lean_ctor_set(v___x_5503_, 2, v___x_5502_);
lean_ctor_set_float(v___x_5503_, sizeof(void*)*3, v___x_5500_);
lean_ctor_set_float(v___x_5503_, sizeof(void*)*3 + 8, v___x_5500_);
lean_ctor_set_uint8(v___x_5503_, sizeof(void*)*3 + 16, v___x_5501_);
v___x_5504_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2));
v___x_5505_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_5505_, 0, v___x_5503_);
lean_ctor_set(v___x_5505_, 1, v_a_5475_);
lean_ctor_set(v___x_5505_, 2, v___x_5504_);
lean_inc(v_ref_5473_);
v___x_5506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5506_, 0, v_ref_5473_);
lean_ctor_set(v___x_5506_, 1, v___x_5505_);
v___x_5507_ = l_Lean_PersistentArray_push___redArg(v_traces_5494_, v___x_5506_);
if (v_isShared_5497_ == 0)
{
lean_ctor_set(v___x_5496_, 0, v___x_5507_);
v___x_5509_ = v___x_5496_;
goto v_reusejp_5508_;
}
else
{
lean_object* v_reuseFailAlloc_5517_; 
v_reuseFailAlloc_5517_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5517_, 0, v___x_5507_);
lean_ctor_set_uint64(v_reuseFailAlloc_5517_, sizeof(void*)*1, v_tid_5493_);
v___x_5509_ = v_reuseFailAlloc_5517_;
goto v_reusejp_5508_;
}
v_reusejp_5508_:
{
lean_object* v___x_5511_; 
if (v_isShared_5492_ == 0)
{
lean_ctor_set(v___x_5491_, 4, v___x_5509_);
v___x_5511_ = v___x_5491_;
goto v_reusejp_5510_;
}
else
{
lean_object* v_reuseFailAlloc_5516_; 
v_reuseFailAlloc_5516_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5516_, 0, v_env_5481_);
lean_ctor_set(v_reuseFailAlloc_5516_, 1, v_nextMacroScope_5482_);
lean_ctor_set(v_reuseFailAlloc_5516_, 2, v_ngen_5483_);
lean_ctor_set(v_reuseFailAlloc_5516_, 3, v_auxDeclNGen_5484_);
lean_ctor_set(v_reuseFailAlloc_5516_, 4, v___x_5509_);
lean_ctor_set(v_reuseFailAlloc_5516_, 5, v_cache_5485_);
lean_ctor_set(v_reuseFailAlloc_5516_, 6, v_recordedDeps_5486_);
lean_ctor_set(v_reuseFailAlloc_5516_, 7, v_messages_5487_);
lean_ctor_set(v_reuseFailAlloc_5516_, 8, v_infoState_5488_);
lean_ctor_set(v_reuseFailAlloc_5516_, 9, v_snapshotTasks_5489_);
v___x_5511_ = v_reuseFailAlloc_5516_;
goto v_reusejp_5510_;
}
v_reusejp_5510_:
{
lean_object* v___x_5512_; lean_object* v___x_5514_; 
v___x_5512_ = lean_st_ref_put(v___y_5471_, v___x_5511_);
if (v_isShared_5478_ == 0)
{
lean_ctor_set(v___x_5477_, 0, v___x_5498_);
v___x_5514_ = v___x_5477_;
goto v_reusejp_5513_;
}
else
{
lean_object* v_reuseFailAlloc_5515_; 
v_reuseFailAlloc_5515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5515_, 0, v___x_5498_);
v___x_5514_ = v_reuseFailAlloc_5515_;
goto v_reusejp_5513_;
}
v_reusejp_5513_:
{
return v___x_5514_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg___boxed(lean_object* v_cls_5521_, lean_object* v_msg_5522_, lean_object* v___y_5523_, lean_object* v___y_5524_, lean_object* v___y_5525_, lean_object* v___y_5526_, lean_object* v___y_5527_){
_start:
{
lean_object* v_res_5528_; 
v_res_5528_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v_cls_5521_, v_msg_5522_, v___y_5523_, v___y_5524_, v___y_5525_, v___y_5526_);
lean_dec(v___y_5526_);
lean_dec_ref(v___y_5525_);
lean_dec(v___y_5524_);
lean_dec_ref(v___y_5523_);
return v_res_5528_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(lean_object* v_cls_5529_, lean_object* v_msg_5530_, lean_object* v___y_5531_, lean_object* v___y_5532_, lean_object* v___y_5533_, lean_object* v___y_5534_){
_start:
{
lean_object* v_ref_5536_; lean_object* v___x_5537_; lean_object* v_a_5538_; lean_object* v___x_5540_; uint8_t v_isShared_5541_; uint8_t v_isSharedCheck_5583_; 
v_ref_5536_ = lean_ctor_get(v___y_5533_, 2);
v___x_5537_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_isNegInst___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_toInt_x3f_spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5530_, v___y_5531_, v___y_5532_, v___y_5533_, v___y_5534_);
v_a_5538_ = lean_ctor_get(v___x_5537_, 0);
v_isSharedCheck_5583_ = !lean_is_exclusive(v___x_5537_);
if (v_isSharedCheck_5583_ == 0)
{
v___x_5540_ = v___x_5537_;
v_isShared_5541_ = v_isSharedCheck_5583_;
goto v_resetjp_5539_;
}
else
{
lean_inc(v_a_5538_);
lean_dec(v___x_5537_);
v___x_5540_ = lean_box(0);
v_isShared_5541_ = v_isSharedCheck_5583_;
goto v_resetjp_5539_;
}
v_resetjp_5539_:
{
lean_object* v___x_5542_; lean_object* v_traceState_5543_; lean_object* v_env_5544_; lean_object* v_nextMacroScope_5545_; lean_object* v_ngen_5546_; lean_object* v_auxDeclNGen_5547_; lean_object* v_cache_5548_; lean_object* v_recordedDeps_5549_; lean_object* v_messages_5550_; lean_object* v_infoState_5551_; lean_object* v_snapshotTasks_5552_; lean_object* v___x_5554_; uint8_t v_isShared_5555_; uint8_t v_isSharedCheck_5582_; 
v___x_5542_ = lean_st_ref_take(v___y_5534_);
v_traceState_5543_ = lean_ctor_get(v___x_5542_, 4);
v_env_5544_ = lean_ctor_get(v___x_5542_, 0);
v_nextMacroScope_5545_ = lean_ctor_get(v___x_5542_, 1);
v_ngen_5546_ = lean_ctor_get(v___x_5542_, 2);
v_auxDeclNGen_5547_ = lean_ctor_get(v___x_5542_, 3);
v_cache_5548_ = lean_ctor_get(v___x_5542_, 5);
v_recordedDeps_5549_ = lean_ctor_get(v___x_5542_, 6);
v_messages_5550_ = lean_ctor_get(v___x_5542_, 7);
v_infoState_5551_ = lean_ctor_get(v___x_5542_, 8);
v_snapshotTasks_5552_ = lean_ctor_get(v___x_5542_, 9);
v_isSharedCheck_5582_ = !lean_is_exclusive(v___x_5542_);
if (v_isSharedCheck_5582_ == 0)
{
v___x_5554_ = v___x_5542_;
v_isShared_5555_ = v_isSharedCheck_5582_;
goto v_resetjp_5553_;
}
else
{
lean_inc(v_snapshotTasks_5552_);
lean_inc(v_infoState_5551_);
lean_inc(v_messages_5550_);
lean_inc(v_recordedDeps_5549_);
lean_inc(v_cache_5548_);
lean_inc(v_traceState_5543_);
lean_inc(v_auxDeclNGen_5547_);
lean_inc(v_ngen_5546_);
lean_inc(v_nextMacroScope_5545_);
lean_inc(v_env_5544_);
lean_dec(v___x_5542_);
v___x_5554_ = lean_box(0);
v_isShared_5555_ = v_isSharedCheck_5582_;
goto v_resetjp_5553_;
}
v_resetjp_5553_:
{
uint64_t v_tid_5556_; lean_object* v_traces_5557_; lean_object* v___x_5559_; uint8_t v_isShared_5560_; uint8_t v_isSharedCheck_5581_; 
v_tid_5556_ = lean_ctor_get_uint64(v_traceState_5543_, sizeof(void*)*1);
v_traces_5557_ = lean_ctor_get(v_traceState_5543_, 0);
v_isSharedCheck_5581_ = !lean_is_exclusive(v_traceState_5543_);
if (v_isSharedCheck_5581_ == 0)
{
v___x_5559_ = v_traceState_5543_;
v_isShared_5560_ = v_isSharedCheck_5581_;
goto v_resetjp_5558_;
}
else
{
lean_inc(v_traces_5557_);
lean_dec(v_traceState_5543_);
v___x_5559_ = lean_box(0);
v_isShared_5560_ = v_isSharedCheck_5581_;
goto v_resetjp_5558_;
}
v_resetjp_5558_:
{
lean_object* v___x_5561_; lean_object* v___x_5562_; double v___x_5563_; uint8_t v___x_5564_; lean_object* v___x_5565_; lean_object* v___x_5566_; lean_object* v___x_5567_; lean_object* v___x_5568_; lean_object* v___x_5569_; lean_object* v___x_5570_; lean_object* v___x_5572_; 
v___x_5561_ = lean_box(0);
v___x_5562_ = lean_box(0);
v___x_5563_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__0);
v___x_5564_ = 0;
v___x_5565_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__1));
v___x_5566_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5566_, 0, v_cls_5529_);
lean_ctor_set(v___x_5566_, 1, v___x_5562_);
lean_ctor_set(v___x_5566_, 2, v___x_5565_);
lean_ctor_set_float(v___x_5566_, sizeof(void*)*3, v___x_5563_);
lean_ctor_set_float(v___x_5566_, sizeof(void*)*3 + 8, v___x_5563_);
lean_ctor_set_uint8(v___x_5566_, sizeof(void*)*3 + 16, v___x_5564_);
v___x_5567_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg___closed__2));
v___x_5568_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_5568_, 0, v___x_5566_);
lean_ctor_set(v___x_5568_, 1, v_a_5538_);
lean_ctor_set(v___x_5568_, 2, v___x_5567_);
lean_inc(v_ref_5536_);
v___x_5569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5569_, 0, v_ref_5536_);
lean_ctor_set(v___x_5569_, 1, v___x_5568_);
v___x_5570_ = l_Lean_PersistentArray_push___redArg(v_traces_5557_, v___x_5569_);
if (v_isShared_5560_ == 0)
{
lean_ctor_set(v___x_5559_, 0, v___x_5570_);
v___x_5572_ = v___x_5559_;
goto v_reusejp_5571_;
}
else
{
lean_object* v_reuseFailAlloc_5580_; 
v_reuseFailAlloc_5580_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5580_, 0, v___x_5570_);
lean_ctor_set_uint64(v_reuseFailAlloc_5580_, sizeof(void*)*1, v_tid_5556_);
v___x_5572_ = v_reuseFailAlloc_5580_;
goto v_reusejp_5571_;
}
v_reusejp_5571_:
{
lean_object* v___x_5574_; 
if (v_isShared_5555_ == 0)
{
lean_ctor_set(v___x_5554_, 4, v___x_5572_);
v___x_5574_ = v___x_5554_;
goto v_reusejp_5573_;
}
else
{
lean_object* v_reuseFailAlloc_5579_; 
v_reuseFailAlloc_5579_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5579_, 0, v_env_5544_);
lean_ctor_set(v_reuseFailAlloc_5579_, 1, v_nextMacroScope_5545_);
lean_ctor_set(v_reuseFailAlloc_5579_, 2, v_ngen_5546_);
lean_ctor_set(v_reuseFailAlloc_5579_, 3, v_auxDeclNGen_5547_);
lean_ctor_set(v_reuseFailAlloc_5579_, 4, v___x_5572_);
lean_ctor_set(v_reuseFailAlloc_5579_, 5, v_cache_5548_);
lean_ctor_set(v_reuseFailAlloc_5579_, 6, v_recordedDeps_5549_);
lean_ctor_set(v_reuseFailAlloc_5579_, 7, v_messages_5550_);
lean_ctor_set(v_reuseFailAlloc_5579_, 8, v_infoState_5551_);
lean_ctor_set(v_reuseFailAlloc_5579_, 9, v_snapshotTasks_5552_);
v___x_5574_ = v_reuseFailAlloc_5579_;
goto v_reusejp_5573_;
}
v_reusejp_5573_:
{
lean_object* v___x_5575_; lean_object* v___x_5577_; 
v___x_5575_ = lean_st_ref_put(v___y_5534_, v___x_5574_);
if (v_isShared_5541_ == 0)
{
lean_ctor_set(v___x_5540_, 0, v___x_5561_);
v___x_5577_ = v___x_5540_;
goto v_reusejp_5576_;
}
else
{
lean_object* v_reuseFailAlloc_5578_; 
v_reuseFailAlloc_5578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5578_, 0, v___x_5561_);
v___x_5577_ = v_reuseFailAlloc_5578_;
goto v_reusejp_5576_;
}
v_reusejp_5576_:
{
return v___x_5577_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg___boxed(lean_object* v_cls_5584_, lean_object* v_msg_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_, lean_object* v___y_5590_){
_start:
{
lean_object* v_res_5591_; 
v_res_5591_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v_cls_5584_, v_msg_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_);
lean_dec(v___y_5589_);
lean_dec_ref(v___y_5588_);
lean_dec(v___y_5587_);
lean_dec_ref(v___y_5586_);
return v_res_5591_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2(void){
_start:
{
lean_object* v___x_5597_; lean_object* v___x_5598_; lean_object* v___x_5599_; 
v___x_5597_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5598_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__1___redArg___closed__7));
v___x_5599_ = l_Lean_Name_append(v___x_5598_, v___x_5597_);
return v___x_5599_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4(void){
_start:
{
lean_object* v___x_5601_; lean_object* v___x_5602_; 
v___x_5601_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__3));
v___x_5602_ = l_Lean_stringToMessageData(v___x_5601_);
return v___x_5602_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6(void){
_start:
{
lean_object* v___x_5604_; lean_object* v___x_5605_; 
v___x_5604_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__5));
v___x_5605_ = l_Lean_stringToMessageData(v___x_5604_);
return v___x_5605_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8(void){
_start:
{
lean_object* v___x_5607_; lean_object* v___x_5608_; 
v___x_5607_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__7));
v___x_5608_ = l_Lean_stringToMessageData(v___x_5607_);
return v___x_5608_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10(void){
_start:
{
lean_object* v___x_5610_; lean_object* v___x_5611_; 
v___x_5610_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__9));
v___x_5611_ = l_Lean_stringToMessageData(v___x_5610_);
return v___x_5611_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12(void){
_start:
{
lean_object* v___x_5613_; lean_object* v___x_5614_; 
v___x_5613_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__11));
v___x_5614_ = l_Lean_stringToMessageData(v___x_5613_);
return v___x_5614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize(lean_object* v_e_5615_, lean_object* v_parent_x3f_5616_, lean_object* v_a_5617_, lean_object* v_a_5618_, lean_object* v_a_5619_, lean_object* v_a_5620_, lean_object* v_a_5621_, lean_object* v_a_5622_, lean_object* v_a_5623_, lean_object* v_a_5624_, lean_object* v_a_5625_, lean_object* v_a_5626_){
_start:
{
lean_object* v___y_5629_; lean_object* v___y_5630_; lean_object* v___y_5631_; lean_object* v___y_5632_; lean_object* v___y_5633_; lean_object* v___y_5634_; lean_object* v___y_5635_; lean_object* v___y_5636_; lean_object* v___y_5637_; lean_object* v___y_5638_; lean_object* v___y_5639_; lean_object* v___y_5640_; lean_object* v___y_5646_; lean_object* v___y_5647_; lean_object* v___y_5648_; lean_object* v___y_5649_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v___y_5652_; lean_object* v___y_5653_; lean_object* v___y_5654_; lean_object* v___y_5655_; lean_object* v___y_5656_; lean_object* v___y_5657_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; lean_object* v___y_5671_; lean_object* v___y_5672_; lean_object* v___y_5673_; lean_object* v___y_5674_; lean_object* v___y_5681_; lean_object* v___y_5682_; lean_object* v___y_5683_; lean_object* v___y_5684_; lean_object* v___y_5685_; lean_object* v___y_5686_; lean_object* v___y_5687_; lean_object* v___y_5688_; lean_object* v___y_5689_; lean_object* v___y_5690_; lean_object* v___y_5691_; lean_object* v___y_5692_; lean_object* v___x_5697_; 
v___x_5697_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_5619_);
if (lean_obj_tag(v___x_5697_) == 0)
{
lean_object* v_a_5698_; lean_object* v___x_5700_; uint8_t v_isShared_5701_; uint8_t v_isSharedCheck_6004_; 
v_a_5698_ = lean_ctor_get(v___x_5697_, 0);
v_isSharedCheck_6004_ = !lean_is_exclusive(v___x_5697_);
if (v_isSharedCheck_6004_ == 0)
{
v___x_5700_ = v___x_5697_;
v_isShared_5701_ = v_isSharedCheck_6004_;
goto v_resetjp_5699_;
}
else
{
lean_inc(v_a_5698_);
lean_dec(v___x_5697_);
v___x_5700_ = lean_box(0);
v_isShared_5701_ = v_isSharedCheck_6004_;
goto v_resetjp_5699_;
}
v_resetjp_5699_:
{
uint8_t v_ring_5702_; 
v_ring_5702_ = lean_ctor_get_uint8(v_a_5698_, sizeof(void*)*18 + 23);
lean_dec(v_a_5698_);
if (v_ring_5702_ == 0)
{
lean_object* v___x_5703_; lean_object* v___x_5705_; 
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v___x_5703_ = lean_box(0);
if (v_isShared_5701_ == 0)
{
lean_ctor_set(v___x_5700_, 0, v___x_5703_);
v___x_5705_ = v___x_5700_;
goto v_reusejp_5704_;
}
else
{
lean_object* v_reuseFailAlloc_5706_; 
v_reuseFailAlloc_5706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5706_, 0, v___x_5703_);
v___x_5705_ = v_reuseFailAlloc_5706_;
goto v_reusejp_5704_;
}
v_reusejp_5704_:
{
return v___x_5705_;
}
}
else
{
uint8_t v___x_5707_; 
v___x_5707_ = l_Lean_Meta_Grind_Arith_isIntModuleVirtualParent(v_parent_x3f_5616_);
if (v___x_5707_ == 0)
{
lean_object* v___x_5708_; 
lean_del_object(v___x_5700_);
lean_inc_ref(v_e_5615_);
v___x_5708_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeInv(v_e_5615_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5708_) == 0)
{
lean_object* v_a_5709_; lean_object* v___x_5711_; uint8_t v_isShared_5712_; uint8_t v_isSharedCheck_5991_; 
v_a_5709_ = lean_ctor_get(v___x_5708_, 0);
v_isSharedCheck_5991_ = !lean_is_exclusive(v___x_5708_);
if (v_isSharedCheck_5991_ == 0)
{
v___x_5711_ = v___x_5708_;
v_isShared_5712_ = v_isSharedCheck_5991_;
goto v_resetjp_5710_;
}
else
{
lean_inc(v_a_5709_);
lean_dec(v___x_5708_);
v___x_5711_ = lean_box(0);
v_isShared_5712_ = v_isSharedCheck_5991_;
goto v_resetjp_5710_;
}
v_resetjp_5710_:
{
uint8_t v___x_5713_; 
v___x_5713_ = lean_unbox(v_a_5709_);
lean_dec(v_a_5709_);
if (v___x_5713_ == 0)
{
lean_object* v___x_5714_; 
lean_del_object(v___x_5711_);
lean_inc_ref(v_e_5615_);
v___x_5714_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_internalizeCast(v_e_5615_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5714_) == 0)
{
lean_object* v___x_5716_; uint8_t v_isShared_5717_; uint8_t v_isSharedCheck_5985_; 
v_isSharedCheck_5985_ = !lean_is_exclusive(v___x_5714_);
if (v_isSharedCheck_5985_ == 0)
{
lean_object* v_unused_5986_; 
v_unused_5986_ = lean_ctor_get(v___x_5714_, 0);
lean_dec(v_unused_5986_);
v___x_5716_ = v___x_5714_;
v_isShared_5717_ = v_isSharedCheck_5985_;
goto v_resetjp_5715_;
}
else
{
lean_dec(v___x_5714_);
v___x_5716_ = lean_box(0);
v_isShared_5717_ = v_isSharedCheck_5985_;
goto v_resetjp_5715_;
}
v_resetjp_5715_:
{
lean_object* v___x_5718_; 
v___x_5718_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_getType_x3f(v_e_5615_);
if (lean_obj_tag(v___x_5718_) == 1)
{
lean_object* v_val_5719_; uint8_t v_a_5721_; uint8_t v___x_5955_; 
v_val_5719_ = lean_ctor_get(v___x_5718_, 0);
lean_inc(v_val_5719_);
lean_dec_ref_known(v___x_5718_, 1);
v___x_5955_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isForbiddenParent(v_parent_x3f_5616_);
if (v___x_5955_ == 0)
{
uint8_t v___x_5956_; 
lean_del_object(v___x_5716_);
v___x_5956_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_isIneqParent(v_parent_x3f_5616_);
if (v___x_5956_ == 0)
{
v_a_5721_ = v___x_5956_;
goto v___jp_5720_;
}
else
{
lean_object* v___x_5957_; 
lean_inc(v_val_5719_);
v___x_5957_ = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_val_5719_, v_a_5619_, v_a_5624_);
if (lean_obj_tag(v___x_5957_) == 0)
{
lean_object* v_a_5958_; lean_object* v___x_5960_; uint8_t v_isShared_5961_; uint8_t v_isSharedCheck_5968_; 
v_a_5958_ = lean_ctor_get(v___x_5957_, 0);
v_isSharedCheck_5968_ = !lean_is_exclusive(v___x_5957_);
if (v_isSharedCheck_5968_ == 0)
{
v___x_5960_ = v___x_5957_;
v_isShared_5961_ = v_isSharedCheck_5968_;
goto v_resetjp_5959_;
}
else
{
lean_inc(v_a_5958_);
lean_dec(v___x_5957_);
v___x_5960_ = lean_box(0);
v_isShared_5961_ = v_isSharedCheck_5968_;
goto v_resetjp_5959_;
}
v_resetjp_5959_:
{
uint8_t v___x_5962_; 
v___x_5962_ = lean_unbox(v_a_5958_);
if (v___x_5962_ == 0)
{
uint8_t v___x_5963_; 
lean_del_object(v___x_5960_);
v___x_5963_ = lean_unbox(v_a_5958_);
lean_dec(v_a_5958_);
v_a_5721_ = v___x_5963_;
goto v___jp_5720_;
}
else
{
lean_object* v___x_5964_; lean_object* v___x_5966_; 
lean_dec(v_a_5958_);
lean_dec(v_val_5719_);
lean_dec_ref(v_e_5615_);
v___x_5964_ = lean_box(0);
if (v_isShared_5961_ == 0)
{
lean_ctor_set(v___x_5960_, 0, v___x_5964_);
v___x_5966_ = v___x_5960_;
goto v_reusejp_5965_;
}
else
{
lean_object* v_reuseFailAlloc_5967_; 
v_reuseFailAlloc_5967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5967_, 0, v___x_5964_);
v___x_5966_ = v_reuseFailAlloc_5967_;
goto v_reusejp_5965_;
}
v_reusejp_5965_:
{
return v___x_5966_;
}
}
}
}
else
{
lean_object* v_a_5969_; lean_object* v___x_5971_; uint8_t v_isShared_5972_; uint8_t v_isSharedCheck_5976_; 
lean_dec(v_val_5719_);
lean_dec_ref(v_e_5615_);
v_a_5969_ = lean_ctor_get(v___x_5957_, 0);
v_isSharedCheck_5976_ = !lean_is_exclusive(v___x_5957_);
if (v_isSharedCheck_5976_ == 0)
{
v___x_5971_ = v___x_5957_;
v_isShared_5972_ = v_isSharedCheck_5976_;
goto v_resetjp_5970_;
}
else
{
lean_inc(v_a_5969_);
lean_dec(v___x_5957_);
v___x_5971_ = lean_box(0);
v_isShared_5972_ = v_isSharedCheck_5976_;
goto v_resetjp_5970_;
}
v_resetjp_5970_:
{
lean_object* v___x_5974_; 
if (v_isShared_5972_ == 0)
{
v___x_5974_ = v___x_5971_;
goto v_reusejp_5973_;
}
else
{
lean_object* v_reuseFailAlloc_5975_; 
v_reuseFailAlloc_5975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5975_, 0, v_a_5969_);
v___x_5974_ = v_reuseFailAlloc_5975_;
goto v_reusejp_5973_;
}
v_reusejp_5973_:
{
return v___x_5974_;
}
}
}
}
}
else
{
lean_object* v___x_5977_; lean_object* v___x_5979_; 
lean_dec(v_val_5719_);
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v___x_5977_ = lean_box(0);
if (v_isShared_5717_ == 0)
{
lean_ctor_set(v___x_5716_, 0, v___x_5977_);
v___x_5979_ = v___x_5716_;
goto v_reusejp_5978_;
}
else
{
lean_object* v_reuseFailAlloc_5980_; 
v_reuseFailAlloc_5980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5980_, 0, v___x_5977_);
v___x_5979_ = v_reuseFailAlloc_5980_;
goto v_reusejp_5978_;
}
v_reusejp_5978_:
{
return v___x_5979_;
}
}
v___jp_5720_:
{
lean_object* v___x_5722_; 
lean_inc(v_val_5719_);
v___x_5722_ = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_val_5719_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5722_) == 0)
{
lean_object* v_a_5723_; 
v_a_5723_ = lean_ctor_get(v___x_5722_, 0);
lean_inc(v_a_5723_);
lean_dec_ref_known(v___x_5722_, 1);
if (lean_obj_tag(v_a_5723_) == 1)
{
lean_object* v_val_5724_; lean_object* v___x_5725_; lean_object* v___x_5726_; 
lean_dec(v_val_5719_);
v_val_5724_ = lean_ctor_get(v_a_5723_, 0);
lean_inc_n(v_val_5724_, 2);
lean_dec_ref_known(v_a_5723_, 1);
v___x_5725_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_5725_, 0, v_val_5724_);
lean_ctor_set_uint8(v___x_5725_, sizeof(void*)*1, v_a_5721_);
lean_inc_ref(v_e_5615_);
v___x_5726_ = l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(v_e_5615_, v_ring_5702_, v___x_5725_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5726_) == 0)
{
lean_object* v_a_5727_; lean_object* v___x_5729_; uint8_t v_isShared_5730_; uint8_t v_isSharedCheck_5762_; 
v_a_5727_ = lean_ctor_get(v___x_5726_, 0);
v_isSharedCheck_5762_ = !lean_is_exclusive(v___x_5726_);
if (v_isSharedCheck_5762_ == 0)
{
v___x_5729_ = v___x_5726_;
v_isShared_5730_ = v_isSharedCheck_5762_;
goto v_resetjp_5728_;
}
else
{
lean_inc(v_a_5727_);
lean_dec(v___x_5726_);
v___x_5729_ = lean_box(0);
v_isShared_5730_ = v_isSharedCheck_5762_;
goto v_resetjp_5728_;
}
v_resetjp_5728_:
{
if (lean_obj_tag(v_a_5727_) == 1)
{
lean_object* v_toCold_5731_; lean_object* v_options_5732_; lean_object* v_val_5733_; lean_object* v_inheritedTraceOptions_5734_; uint8_t v_hasTrace_5735_; lean_object* v___f_5736_; 
lean_del_object(v___x_5729_);
v_toCold_5731_ = lean_ctor_get(v_a_5625_, 0);
v_options_5732_ = lean_ctor_get(v_toCold_5731_, 2);
v_val_5733_ = lean_ctor_get(v_a_5727_, 0);
lean_inc(v_val_5733_);
lean_dec_ref_known(v_a_5727_, 1);
v_inheritedTraceOptions_5734_ = lean_ctor_get(v_toCold_5731_, 11);
v_hasTrace_5735_ = lean_ctor_get_uint8(v_options_5732_, sizeof(void*)*1);
lean_inc_ref(v_e_5615_);
v___f_5736_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__0), 3, 2);
lean_closure_set(v___f_5736_, 0, v_e_5615_);
lean_closure_set(v___f_5736_, 1, v_val_5733_);
if (v_hasTrace_5735_ == 0)
{
lean_dec(v_val_5724_);
v___y_5663_ = v___f_5736_;
v___y_5664_ = v___x_5725_;
v___y_5665_ = v_a_5617_;
v___y_5666_ = v_a_5618_;
v___y_5667_ = v_a_5619_;
v___y_5668_ = v_a_5620_;
v___y_5669_ = v_a_5621_;
v___y_5670_ = v_a_5622_;
v___y_5671_ = v_a_5623_;
v___y_5672_ = v_a_5624_;
v___y_5673_ = v_a_5625_;
v___y_5674_ = v_a_5626_;
goto v___jp_5662_;
}
else
{
lean_object* v___x_5737_; lean_object* v___x_5738_; uint8_t v___x_5739_; 
v___x_5737_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5738_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5739_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5734_, v_options_5732_, v___x_5738_);
if (v___x_5739_ == 0)
{
lean_dec(v_val_5724_);
v___y_5663_ = v___f_5736_;
v___y_5664_ = v___x_5725_;
v___y_5665_ = v_a_5617_;
v___y_5666_ = v_a_5618_;
v___y_5667_ = v_a_5619_;
v___y_5668_ = v_a_5620_;
v___y_5669_ = v_a_5621_;
v___y_5670_ = v_a_5622_;
v___y_5671_ = v_a_5623_;
v___y_5672_ = v_a_5624_;
v___y_5673_ = v_a_5625_;
v___y_5674_ = v_a_5626_;
goto v___jp_5662_;
}
else
{
lean_object* v___x_5740_; 
v___x_5740_ = l_Lean_Meta_Grind_updateLastTag(v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5740_) == 0)
{
lean_object* v___x_5742_; uint8_t v_isShared_5743_; uint8_t v_isSharedCheck_5756_; 
v_isSharedCheck_5756_ = !lean_is_exclusive(v___x_5740_);
if (v_isSharedCheck_5756_ == 0)
{
lean_object* v_unused_5757_; 
v_unused_5757_ = lean_ctor_get(v___x_5740_, 0);
lean_dec(v_unused_5757_);
v___x_5742_ = v___x_5740_;
v_isShared_5743_ = v_isSharedCheck_5756_;
goto v_resetjp_5741_;
}
else
{
lean_dec(v___x_5740_);
v___x_5742_ = lean_box(0);
v_isShared_5743_ = v_isSharedCheck_5756_;
goto v_resetjp_5741_;
}
v_resetjp_5741_:
{
lean_object* v___x_5744_; lean_object* v___x_5745_; lean_object* v___x_5747_; 
v___x_5744_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__4);
v___x_5745_ = l_Nat_reprFast(v_val_5724_);
lean_dec(v_val_5724_);
if (v_isShared_5743_ == 0)
{
lean_ctor_set_tag(v___x_5742_, 3);
lean_ctor_set(v___x_5742_, 0, v___x_5745_);
v___x_5747_ = v___x_5742_;
goto v_reusejp_5746_;
}
else
{
lean_object* v_reuseFailAlloc_5755_; 
v_reuseFailAlloc_5755_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5755_, 0, v___x_5745_);
v___x_5747_ = v_reuseFailAlloc_5755_;
goto v_reusejp_5746_;
}
v_reusejp_5746_:
{
lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; 
v___x_5748_ = l_Lean_MessageData_ofFormat(v___x_5747_);
v___x_5749_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5749_, 0, v___x_5744_);
lean_ctor_set(v___x_5749_, 1, v___x_5748_);
v___x_5750_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5751_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5751_, 0, v___x_5749_);
lean_ctor_set(v___x_5751_, 1, v___x_5750_);
lean_inc_ref(v_e_5615_);
v___x_5752_ = l_Lean_MessageData_ofExpr(v_e_5615_);
v___x_5753_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5753_, 0, v___x_5751_);
lean_ctor_set(v___x_5753_, 1, v___x_5752_);
v___x_5754_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars_spec__0___redArg(v___x_5737_, v___x_5753_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5754_) == 0)
{
lean_dec_ref_known(v___x_5754_, 1);
v___y_5663_ = v___f_5736_;
v___y_5664_ = v___x_5725_;
v___y_5665_ = v_a_5617_;
v___y_5666_ = v_a_5618_;
v___y_5667_ = v_a_5619_;
v___y_5668_ = v_a_5620_;
v___y_5669_ = v_a_5621_;
v___y_5670_ = v_a_5622_;
v___y_5671_ = v_a_5623_;
v___y_5672_ = v_a_5624_;
v___y_5673_ = v_a_5625_;
v___y_5674_ = v_a_5626_;
goto v___jp_5662_;
}
else
{
lean_dec_ref(v___f_5736_);
lean_dec_ref_known(v___x_5725_, 1);
lean_dec_ref(v_e_5615_);
return v___x_5754_;
}
}
}
}
else
{
lean_dec_ref(v___f_5736_);
lean_dec_ref_known(v___x_5725_, 1);
lean_dec(v_val_5724_);
lean_dec_ref(v_e_5615_);
return v___x_5740_;
}
}
}
}
else
{
lean_object* v___x_5758_; lean_object* v___x_5760_; 
lean_dec(v_a_5727_);
lean_dec_ref_known(v___x_5725_, 1);
lean_dec(v_val_5724_);
lean_dec_ref(v_e_5615_);
v___x_5758_ = lean_box(0);
if (v_isShared_5730_ == 0)
{
lean_ctor_set(v___x_5729_, 0, v___x_5758_);
v___x_5760_ = v___x_5729_;
goto v_reusejp_5759_;
}
else
{
lean_object* v_reuseFailAlloc_5761_; 
v_reuseFailAlloc_5761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5761_, 0, v___x_5758_);
v___x_5760_ = v_reuseFailAlloc_5761_;
goto v_reusejp_5759_;
}
v_reusejp_5759_:
{
return v___x_5760_;
}
}
}
}
else
{
lean_object* v_a_5763_; lean_object* v___x_5765_; uint8_t v_isShared_5766_; uint8_t v_isSharedCheck_5770_; 
lean_dec_ref_known(v___x_5725_, 1);
lean_dec(v_val_5724_);
lean_dec_ref(v_e_5615_);
v_a_5763_ = lean_ctor_get(v___x_5726_, 0);
v_isSharedCheck_5770_ = !lean_is_exclusive(v___x_5726_);
if (v_isSharedCheck_5770_ == 0)
{
v___x_5765_ = v___x_5726_;
v_isShared_5766_ = v_isSharedCheck_5770_;
goto v_resetjp_5764_;
}
else
{
lean_inc(v_a_5763_);
lean_dec(v___x_5726_);
v___x_5765_ = lean_box(0);
v_isShared_5766_ = v_isSharedCheck_5770_;
goto v_resetjp_5764_;
}
v_resetjp_5764_:
{
lean_object* v___x_5768_; 
if (v_isShared_5766_ == 0)
{
v___x_5768_ = v___x_5765_;
goto v_reusejp_5767_;
}
else
{
lean_object* v_reuseFailAlloc_5769_; 
v_reuseFailAlloc_5769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5769_, 0, v_a_5763_);
v___x_5768_ = v_reuseFailAlloc_5769_;
goto v_reusejp_5767_;
}
v_reusejp_5767_:
{
return v___x_5768_;
}
}
}
}
else
{
lean_object* v___x_5771_; 
lean_dec(v_a_5723_);
lean_inc(v_val_5719_);
v___x_5771_ = l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(v_val_5719_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5771_) == 0)
{
lean_object* v_a_5772_; 
v_a_5772_ = lean_ctor_get(v___x_5771_, 0);
lean_inc(v_a_5772_);
lean_dec_ref_known(v___x_5771_, 1);
if (lean_obj_tag(v_a_5772_) == 1)
{
lean_object* v_val_5773_; lean_object* v___x_5774_; 
lean_dec(v_val_5719_);
v_val_5773_ = lean_ctor_get(v_a_5772_, 0);
lean_inc(v_val_5773_);
lean_dec_ref_known(v_a_5772_, 1);
lean_inc_ref(v_e_5615_);
v___x_5774_ = l_Lean_Meta_Grind_Arith_CommRing_sreify_x3f(v_e_5615_, v_val_5773_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5774_) == 0)
{
lean_object* v_a_5775_; lean_object* v___x_5777_; uint8_t v_isShared_5778_; uint8_t v_isSharedCheck_5810_; 
v_a_5775_ = lean_ctor_get(v___x_5774_, 0);
v_isSharedCheck_5810_ = !lean_is_exclusive(v___x_5774_);
if (v_isSharedCheck_5810_ == 0)
{
v___x_5777_ = v___x_5774_;
v_isShared_5778_ = v_isSharedCheck_5810_;
goto v_resetjp_5776_;
}
else
{
lean_inc(v_a_5775_);
lean_dec(v___x_5774_);
v___x_5777_ = lean_box(0);
v_isShared_5778_ = v_isSharedCheck_5810_;
goto v_resetjp_5776_;
}
v_resetjp_5776_:
{
if (lean_obj_tag(v_a_5775_) == 1)
{
lean_object* v_toCold_5779_; lean_object* v_options_5780_; lean_object* v_val_5781_; lean_object* v_inheritedTraceOptions_5782_; uint8_t v_hasTrace_5783_; lean_object* v___f_5784_; 
lean_del_object(v___x_5777_);
v_toCold_5779_ = lean_ctor_get(v_a_5625_, 0);
v_options_5780_ = lean_ctor_get(v_toCold_5779_, 2);
v_val_5781_ = lean_ctor_get(v_a_5775_, 0);
lean_inc(v_val_5781_);
lean_dec_ref_known(v_a_5775_, 1);
v_inheritedTraceOptions_5782_ = lean_ctor_get(v_toCold_5779_, 11);
v_hasTrace_5783_ = lean_ctor_get_uint8(v_options_5780_, sizeof(void*)*1);
lean_inc_ref(v_e_5615_);
v___f_5784_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1), 3, 2);
lean_closure_set(v___f_5784_, 0, v_e_5615_);
lean_closure_set(v___f_5784_, 1, v_val_5781_);
if (v_hasTrace_5783_ == 0)
{
v___y_5646_ = v___f_5784_;
v___y_5647_ = v_val_5773_;
v___y_5648_ = v_a_5617_;
v___y_5649_ = v_a_5618_;
v___y_5650_ = v_a_5619_;
v___y_5651_ = v_a_5620_;
v___y_5652_ = v_a_5621_;
v___y_5653_ = v_a_5622_;
v___y_5654_ = v_a_5623_;
v___y_5655_ = v_a_5624_;
v___y_5656_ = v_a_5625_;
v___y_5657_ = v_a_5626_;
goto v___jp_5645_;
}
else
{
lean_object* v___x_5785_; lean_object* v___x_5786_; uint8_t v___x_5787_; 
v___x_5785_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5786_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5787_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5782_, v_options_5780_, v___x_5786_);
if (v___x_5787_ == 0)
{
v___y_5646_ = v___f_5784_;
v___y_5647_ = v_val_5773_;
v___y_5648_ = v_a_5617_;
v___y_5649_ = v_a_5618_;
v___y_5650_ = v_a_5619_;
v___y_5651_ = v_a_5620_;
v___y_5652_ = v_a_5621_;
v___y_5653_ = v_a_5622_;
v___y_5654_ = v_a_5623_;
v___y_5655_ = v_a_5624_;
v___y_5656_ = v_a_5625_;
v___y_5657_ = v_a_5626_;
goto v___jp_5645_;
}
else
{
lean_object* v___x_5788_; 
v___x_5788_ = l_Lean_Meta_Grind_updateLastTag(v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5788_) == 0)
{
lean_object* v___x_5790_; uint8_t v_isShared_5791_; uint8_t v_isSharedCheck_5804_; 
v_isSharedCheck_5804_ = !lean_is_exclusive(v___x_5788_);
if (v_isSharedCheck_5804_ == 0)
{
lean_object* v_unused_5805_; 
v_unused_5805_ = lean_ctor_get(v___x_5788_, 0);
lean_dec(v_unused_5805_);
v___x_5790_ = v___x_5788_;
v_isShared_5791_ = v_isSharedCheck_5804_;
goto v_resetjp_5789_;
}
else
{
lean_dec(v___x_5788_);
v___x_5790_ = lean_box(0);
v_isShared_5791_ = v_isSharedCheck_5804_;
goto v_resetjp_5789_;
}
v_resetjp_5789_:
{
lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5795_; 
v___x_5792_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__8);
v___x_5793_ = l_Nat_reprFast(v_val_5773_);
if (v_isShared_5791_ == 0)
{
lean_ctor_set_tag(v___x_5790_, 3);
lean_ctor_set(v___x_5790_, 0, v___x_5793_);
v___x_5795_ = v___x_5790_;
goto v_reusejp_5794_;
}
else
{
lean_object* v_reuseFailAlloc_5803_; 
v_reuseFailAlloc_5803_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5803_, 0, v___x_5793_);
v___x_5795_ = v_reuseFailAlloc_5803_;
goto v_reusejp_5794_;
}
v_reusejp_5794_:
{
lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; 
v___x_5796_ = l_Lean_MessageData_ofFormat(v___x_5795_);
v___x_5797_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5797_, 0, v___x_5792_);
lean_ctor_set(v___x_5797_, 1, v___x_5796_);
v___x_5798_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5799_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5799_, 0, v___x_5797_);
lean_ctor_set(v___x_5799_, 1, v___x_5798_);
lean_inc_ref(v_e_5615_);
v___x_5800_ = l_Lean_MessageData_ofExpr(v_e_5615_);
v___x_5801_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5801_, 0, v___x_5799_);
lean_ctor_set(v___x_5801_, 1, v___x_5800_);
v___x_5802_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v___x_5785_, v___x_5801_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5802_) == 0)
{
lean_dec_ref_known(v___x_5802_, 1);
v___y_5646_ = v___f_5784_;
v___y_5647_ = v_val_5773_;
v___y_5648_ = v_a_5617_;
v___y_5649_ = v_a_5618_;
v___y_5650_ = v_a_5619_;
v___y_5651_ = v_a_5620_;
v___y_5652_ = v_a_5621_;
v___y_5653_ = v_a_5622_;
v___y_5654_ = v_a_5623_;
v___y_5655_ = v_a_5624_;
v___y_5656_ = v_a_5625_;
v___y_5657_ = v_a_5626_;
goto v___jp_5645_;
}
else
{
lean_dec_ref(v___f_5784_);
lean_dec(v_val_5773_);
lean_dec_ref(v_e_5615_);
return v___x_5802_;
}
}
}
}
else
{
lean_dec_ref(v___f_5784_);
lean_dec(v_val_5773_);
lean_dec_ref(v_e_5615_);
return v___x_5788_;
}
}
}
}
else
{
lean_object* v___x_5806_; lean_object* v___x_5808_; 
lean_dec(v_a_5775_);
lean_dec(v_val_5773_);
lean_dec_ref(v_e_5615_);
v___x_5806_ = lean_box(0);
if (v_isShared_5778_ == 0)
{
lean_ctor_set(v___x_5777_, 0, v___x_5806_);
v___x_5808_ = v___x_5777_;
goto v_reusejp_5807_;
}
else
{
lean_object* v_reuseFailAlloc_5809_; 
v_reuseFailAlloc_5809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5809_, 0, v___x_5806_);
v___x_5808_ = v_reuseFailAlloc_5809_;
goto v_reusejp_5807_;
}
v_reusejp_5807_:
{
return v___x_5808_;
}
}
}
}
else
{
lean_object* v_a_5811_; lean_object* v___x_5813_; uint8_t v_isShared_5814_; uint8_t v_isSharedCheck_5818_; 
lean_dec(v_val_5773_);
lean_dec_ref(v_e_5615_);
v_a_5811_ = lean_ctor_get(v___x_5774_, 0);
v_isSharedCheck_5818_ = !lean_is_exclusive(v___x_5774_);
if (v_isSharedCheck_5818_ == 0)
{
v___x_5813_ = v___x_5774_;
v_isShared_5814_ = v_isSharedCheck_5818_;
goto v_resetjp_5812_;
}
else
{
lean_inc(v_a_5811_);
lean_dec(v___x_5774_);
v___x_5813_ = lean_box(0);
v_isShared_5814_ = v_isSharedCheck_5818_;
goto v_resetjp_5812_;
}
v_resetjp_5812_:
{
lean_object* v___x_5816_; 
if (v_isShared_5814_ == 0)
{
v___x_5816_ = v___x_5813_;
goto v_reusejp_5815_;
}
else
{
lean_object* v_reuseFailAlloc_5817_; 
v_reuseFailAlloc_5817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5817_, 0, v_a_5811_);
v___x_5816_ = v_reuseFailAlloc_5817_;
goto v_reusejp_5815_;
}
v_reusejp_5815_:
{
return v___x_5816_;
}
}
}
}
else
{
lean_object* v___x_5819_; 
lean_dec(v_a_5772_);
lean_inc(v_val_5719_);
v___x_5819_ = l_Lean_Meta_Grind_Arith_CommRing_getNonCommRingId_x3f___redArg(v_val_5719_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5819_) == 0)
{
lean_object* v_a_5820_; 
v_a_5820_ = lean_ctor_get(v___x_5819_, 0);
lean_inc(v_a_5820_);
lean_dec_ref_known(v___x_5819_, 1);
if (lean_obj_tag(v_a_5820_) == 1)
{
lean_object* v_val_5821_; lean_object* v___x_5822_; 
lean_dec(v_val_5719_);
v_val_5821_ = lean_ctor_get(v_a_5820_, 0);
lean_inc(v_val_5821_);
lean_dec_ref_known(v_a_5820_, 1);
lean_inc_ref(v_e_5615_);
v___x_5822_ = l_Lean_Meta_Grind_Arith_CommRing_ncreify_x3f(v_e_5615_, v_ring_5702_, v_val_5821_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5822_) == 0)
{
lean_object* v_a_5823_; lean_object* v___x_5825_; uint8_t v_isShared_5826_; uint8_t v_isSharedCheck_5858_; 
v_a_5823_ = lean_ctor_get(v___x_5822_, 0);
v_isSharedCheck_5858_ = !lean_is_exclusive(v___x_5822_);
if (v_isSharedCheck_5858_ == 0)
{
v___x_5825_ = v___x_5822_;
v_isShared_5826_ = v_isSharedCheck_5858_;
goto v_resetjp_5824_;
}
else
{
lean_inc(v_a_5823_);
lean_dec(v___x_5822_);
v___x_5825_ = lean_box(0);
v_isShared_5826_ = v_isSharedCheck_5858_;
goto v_resetjp_5824_;
}
v_resetjp_5824_:
{
if (lean_obj_tag(v_a_5823_) == 1)
{
lean_object* v_toCold_5827_; lean_object* v_options_5828_; lean_object* v_val_5829_; lean_object* v_inheritedTraceOptions_5830_; uint8_t v_hasTrace_5831_; lean_object* v___f_5832_; 
lean_del_object(v___x_5825_);
v_toCold_5827_ = lean_ctor_get(v_a_5625_, 0);
v_options_5828_ = lean_ctor_get(v_toCold_5827_, 2);
v_val_5829_ = lean_ctor_get(v_a_5823_, 0);
lean_inc(v_val_5829_);
lean_dec_ref_known(v_a_5823_, 1);
v_inheritedTraceOptions_5830_ = lean_ctor_get(v_toCold_5827_, 11);
v_hasTrace_5831_ = lean_ctor_get_uint8(v_options_5828_, sizeof(void*)*1);
lean_inc_ref(v_e_5615_);
v___f_5832_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__2), 3, 2);
lean_closure_set(v___f_5832_, 0, v_e_5615_);
lean_closure_set(v___f_5832_, 1, v_val_5829_);
if (v_hasTrace_5831_ == 0)
{
v___y_5681_ = v___f_5832_;
v___y_5682_ = v_val_5821_;
v___y_5683_ = v_a_5617_;
v___y_5684_ = v_a_5618_;
v___y_5685_ = v_a_5619_;
v___y_5686_ = v_a_5620_;
v___y_5687_ = v_a_5621_;
v___y_5688_ = v_a_5622_;
v___y_5689_ = v_a_5623_;
v___y_5690_ = v_a_5624_;
v___y_5691_ = v_a_5625_;
v___y_5692_ = v_a_5626_;
goto v___jp_5680_;
}
else
{
lean_object* v___x_5833_; lean_object* v___x_5834_; uint8_t v___x_5835_; 
v___x_5833_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5834_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5835_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5830_, v_options_5828_, v___x_5834_);
if (v___x_5835_ == 0)
{
v___y_5681_ = v___f_5832_;
v___y_5682_ = v_val_5821_;
v___y_5683_ = v_a_5617_;
v___y_5684_ = v_a_5618_;
v___y_5685_ = v_a_5619_;
v___y_5686_ = v_a_5620_;
v___y_5687_ = v_a_5621_;
v___y_5688_ = v_a_5622_;
v___y_5689_ = v_a_5623_;
v___y_5690_ = v_a_5624_;
v___y_5691_ = v_a_5625_;
v___y_5692_ = v_a_5626_;
goto v___jp_5680_;
}
else
{
lean_object* v___x_5836_; 
v___x_5836_ = l_Lean_Meta_Grind_updateLastTag(v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5836_) == 0)
{
lean_object* v___x_5838_; uint8_t v_isShared_5839_; uint8_t v_isSharedCheck_5852_; 
v_isSharedCheck_5852_ = !lean_is_exclusive(v___x_5836_);
if (v_isSharedCheck_5852_ == 0)
{
lean_object* v_unused_5853_; 
v_unused_5853_ = lean_ctor_get(v___x_5836_, 0);
lean_dec(v_unused_5853_);
v___x_5838_ = v___x_5836_;
v_isShared_5839_ = v_isSharedCheck_5852_;
goto v_resetjp_5837_;
}
else
{
lean_dec(v___x_5836_);
v___x_5838_ = lean_box(0);
v_isShared_5839_ = v_isSharedCheck_5852_;
goto v_resetjp_5837_;
}
v_resetjp_5837_:
{
lean_object* v___x_5840_; lean_object* v___x_5841_; lean_object* v___x_5843_; 
v___x_5840_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__10);
v___x_5841_ = l_Nat_reprFast(v_val_5821_);
if (v_isShared_5839_ == 0)
{
lean_ctor_set_tag(v___x_5838_, 3);
lean_ctor_set(v___x_5838_, 0, v___x_5841_);
v___x_5843_ = v___x_5838_;
goto v_reusejp_5842_;
}
else
{
lean_object* v_reuseFailAlloc_5851_; 
v_reuseFailAlloc_5851_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5851_, 0, v___x_5841_);
v___x_5843_ = v_reuseFailAlloc_5851_;
goto v_reusejp_5842_;
}
v_reusejp_5842_:
{
lean_object* v___x_5844_; lean_object* v___x_5845_; lean_object* v___x_5846_; lean_object* v___x_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; 
v___x_5844_ = l_Lean_MessageData_ofFormat(v___x_5843_);
v___x_5845_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5845_, 0, v___x_5840_);
lean_ctor_set(v___x_5845_, 1, v___x_5844_);
v___x_5846_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5847_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5847_, 0, v___x_5845_);
lean_ctor_set(v___x_5847_, 1, v___x_5846_);
lean_inc_ref(v_e_5615_);
v___x_5848_ = l_Lean_MessageData_ofExpr(v_e_5615_);
v___x_5849_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5849_, 0, v___x_5847_);
lean_ctor_set(v___x_5849_, 1, v___x_5848_);
v___x_5850_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v___x_5833_, v___x_5849_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5850_) == 0)
{
lean_dec_ref_known(v___x_5850_, 1);
v___y_5681_ = v___f_5832_;
v___y_5682_ = v_val_5821_;
v___y_5683_ = v_a_5617_;
v___y_5684_ = v_a_5618_;
v___y_5685_ = v_a_5619_;
v___y_5686_ = v_a_5620_;
v___y_5687_ = v_a_5621_;
v___y_5688_ = v_a_5622_;
v___y_5689_ = v_a_5623_;
v___y_5690_ = v_a_5624_;
v___y_5691_ = v_a_5625_;
v___y_5692_ = v_a_5626_;
goto v___jp_5680_;
}
else
{
lean_dec_ref(v___f_5832_);
lean_dec(v_val_5821_);
lean_dec_ref(v_e_5615_);
return v___x_5850_;
}
}
}
}
else
{
lean_dec_ref(v___f_5832_);
lean_dec(v_val_5821_);
lean_dec_ref(v_e_5615_);
return v___x_5836_;
}
}
}
}
else
{
lean_object* v___x_5854_; lean_object* v___x_5856_; 
lean_dec(v_a_5823_);
lean_dec(v_val_5821_);
lean_dec_ref(v_e_5615_);
v___x_5854_ = lean_box(0);
if (v_isShared_5826_ == 0)
{
lean_ctor_set(v___x_5825_, 0, v___x_5854_);
v___x_5856_ = v___x_5825_;
goto v_reusejp_5855_;
}
else
{
lean_object* v_reuseFailAlloc_5857_; 
v_reuseFailAlloc_5857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5857_, 0, v___x_5854_);
v___x_5856_ = v_reuseFailAlloc_5857_;
goto v_reusejp_5855_;
}
v_reusejp_5855_:
{
return v___x_5856_;
}
}
}
}
else
{
lean_object* v_a_5859_; lean_object* v___x_5861_; uint8_t v_isShared_5862_; uint8_t v_isSharedCheck_5866_; 
lean_dec(v_val_5821_);
lean_dec_ref(v_e_5615_);
v_a_5859_ = lean_ctor_get(v___x_5822_, 0);
v_isSharedCheck_5866_ = !lean_is_exclusive(v___x_5822_);
if (v_isSharedCheck_5866_ == 0)
{
v___x_5861_ = v___x_5822_;
v_isShared_5862_ = v_isSharedCheck_5866_;
goto v_resetjp_5860_;
}
else
{
lean_inc(v_a_5859_);
lean_dec(v___x_5822_);
v___x_5861_ = lean_box(0);
v_isShared_5862_ = v_isSharedCheck_5866_;
goto v_resetjp_5860_;
}
v_resetjp_5860_:
{
lean_object* v___x_5864_; 
if (v_isShared_5862_ == 0)
{
v___x_5864_ = v___x_5861_;
goto v_reusejp_5863_;
}
else
{
lean_object* v_reuseFailAlloc_5865_; 
v_reuseFailAlloc_5865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5865_, 0, v_a_5859_);
v___x_5864_ = v_reuseFailAlloc_5865_;
goto v_reusejp_5863_;
}
v_reusejp_5863_:
{
return v___x_5864_;
}
}
}
}
else
{
lean_object* v___x_5867_; 
lean_dec(v_a_5820_);
v___x_5867_ = l_Lean_Meta_Grind_Arith_CommRing_getNonCommSemiringId_x3f___redArg(v_val_5719_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5867_) == 0)
{
lean_object* v_a_5868_; lean_object* v___x_5870_; uint8_t v_isShared_5871_; uint8_t v_isSharedCheck_5922_; 
v_a_5868_ = lean_ctor_get(v___x_5867_, 0);
v_isSharedCheck_5922_ = !lean_is_exclusive(v___x_5867_);
if (v_isSharedCheck_5922_ == 0)
{
v___x_5870_ = v___x_5867_;
v_isShared_5871_ = v_isSharedCheck_5922_;
goto v_resetjp_5869_;
}
else
{
lean_inc(v_a_5868_);
lean_dec(v___x_5867_);
v___x_5870_ = lean_box(0);
v_isShared_5871_ = v_isSharedCheck_5922_;
goto v_resetjp_5869_;
}
v_resetjp_5869_:
{
if (lean_obj_tag(v_a_5868_) == 1)
{
lean_object* v_val_5872_; lean_object* v___x_5873_; 
lean_del_object(v___x_5870_);
v_val_5872_ = lean_ctor_get(v_a_5868_, 0);
lean_inc(v_val_5872_);
lean_dec_ref_known(v_a_5868_, 1);
lean_inc_ref(v_e_5615_);
v___x_5873_ = l_Lean_Meta_Grind_Arith_CommRing_ncsreify_x3f(v_e_5615_, v_val_5872_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5873_) == 0)
{
lean_object* v_a_5874_; lean_object* v___x_5876_; uint8_t v_isShared_5877_; uint8_t v_isSharedCheck_5909_; 
v_a_5874_ = lean_ctor_get(v___x_5873_, 0);
v_isSharedCheck_5909_ = !lean_is_exclusive(v___x_5873_);
if (v_isSharedCheck_5909_ == 0)
{
v___x_5876_ = v___x_5873_;
v_isShared_5877_ = v_isSharedCheck_5909_;
goto v_resetjp_5875_;
}
else
{
lean_inc(v_a_5874_);
lean_dec(v___x_5873_);
v___x_5876_ = lean_box(0);
v_isShared_5877_ = v_isSharedCheck_5909_;
goto v_resetjp_5875_;
}
v_resetjp_5875_:
{
if (lean_obj_tag(v_a_5874_) == 1)
{
lean_object* v_toCold_5878_; lean_object* v_options_5879_; lean_object* v_val_5880_; lean_object* v_inheritedTraceOptions_5881_; uint8_t v_hasTrace_5882_; lean_object* v___f_5883_; 
lean_del_object(v___x_5876_);
v_toCold_5878_ = lean_ctor_get(v_a_5625_, 0);
v_options_5879_ = lean_ctor_get(v_toCold_5878_, 2);
v_val_5880_ = lean_ctor_get(v_a_5874_, 0);
lean_inc(v_val_5880_);
lean_dec_ref_known(v_a_5874_, 1);
v_inheritedTraceOptions_5881_ = lean_ctor_get(v_toCold_5878_, 11);
v_hasTrace_5882_ = lean_ctor_get_uint8(v_options_5879_, sizeof(void*)*1);
lean_inc_ref(v_e_5615_);
v___f_5883_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___lam__1), 3, 2);
lean_closure_set(v___f_5883_, 0, v_e_5615_);
lean_closure_set(v___f_5883_, 1, v_val_5880_);
if (v_hasTrace_5882_ == 0)
{
v___y_5629_ = v___f_5883_;
v___y_5630_ = v_val_5872_;
v___y_5631_ = v_a_5617_;
v___y_5632_ = v_a_5618_;
v___y_5633_ = v_a_5619_;
v___y_5634_ = v_a_5620_;
v___y_5635_ = v_a_5621_;
v___y_5636_ = v_a_5622_;
v___y_5637_ = v_a_5623_;
v___y_5638_ = v_a_5624_;
v___y_5639_ = v_a_5625_;
v___y_5640_ = v_a_5626_;
goto v___jp_5628_;
}
else
{
lean_object* v___x_5884_; lean_object* v___x_5885_; uint8_t v___x_5886_; 
v___x_5884_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__1));
v___x_5885_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__2);
v___x_5886_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5881_, v_options_5879_, v___x_5885_);
if (v___x_5886_ == 0)
{
v___y_5629_ = v___f_5883_;
v___y_5630_ = v_val_5872_;
v___y_5631_ = v_a_5617_;
v___y_5632_ = v_a_5618_;
v___y_5633_ = v_a_5619_;
v___y_5634_ = v_a_5620_;
v___y_5635_ = v_a_5621_;
v___y_5636_ = v_a_5622_;
v___y_5637_ = v_a_5623_;
v___y_5638_ = v_a_5624_;
v___y_5639_ = v_a_5625_;
v___y_5640_ = v_a_5626_;
goto v___jp_5628_;
}
else
{
lean_object* v___x_5887_; 
v___x_5887_ = l_Lean_Meta_Grind_updateLastTag(v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_, v_a_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5887_) == 0)
{
lean_object* v___x_5889_; uint8_t v_isShared_5890_; uint8_t v_isSharedCheck_5903_; 
v_isSharedCheck_5903_ = !lean_is_exclusive(v___x_5887_);
if (v_isSharedCheck_5903_ == 0)
{
lean_object* v_unused_5904_; 
v_unused_5904_ = lean_ctor_get(v___x_5887_, 0);
lean_dec(v_unused_5904_);
v___x_5889_ = v___x_5887_;
v_isShared_5890_ = v_isSharedCheck_5903_;
goto v_resetjp_5888_;
}
else
{
lean_dec(v___x_5887_);
v___x_5889_ = lean_box(0);
v_isShared_5890_ = v_isSharedCheck_5903_;
goto v_resetjp_5888_;
}
v_resetjp_5888_:
{
lean_object* v___x_5891_; lean_object* v___x_5892_; lean_object* v___x_5894_; 
v___x_5891_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__12);
v___x_5892_ = l_Nat_reprFast(v_val_5872_);
if (v_isShared_5890_ == 0)
{
lean_ctor_set_tag(v___x_5889_, 3);
lean_ctor_set(v___x_5889_, 0, v___x_5892_);
v___x_5894_ = v___x_5889_;
goto v_reusejp_5893_;
}
else
{
lean_object* v_reuseFailAlloc_5902_; 
v_reuseFailAlloc_5902_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5902_, 0, v___x_5892_);
v___x_5894_ = v_reuseFailAlloc_5902_;
goto v_reusejp_5893_;
}
v_reusejp_5893_:
{
lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5898_; lean_object* v___x_5899_; lean_object* v___x_5900_; lean_object* v___x_5901_; 
v___x_5895_ = l_Lean_MessageData_ofFormat(v___x_5894_);
v___x_5896_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5896_, 0, v___x_5891_);
lean_ctor_set(v___x_5896_, 1, v___x_5895_);
v___x_5897_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6, &l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6_once, _init_l_Lean_Meta_Grind_Arith_CommRing_internalize___closed__6);
v___x_5898_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5898_, 0, v___x_5896_);
lean_ctor_set(v___x_5898_, 1, v___x_5897_);
lean_inc_ref(v_e_5615_);
v___x_5899_ = l_Lean_MessageData_ofExpr(v_e_5615_);
v___x_5900_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5900_, 0, v___x_5898_);
lean_ctor_set(v___x_5900_, 1, v___x_5899_);
v___x_5901_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v___x_5884_, v___x_5900_, v_a_5623_, v_a_5624_, v_a_5625_, v_a_5626_);
if (lean_obj_tag(v___x_5901_) == 0)
{
lean_dec_ref_known(v___x_5901_, 1);
v___y_5629_ = v___f_5883_;
v___y_5630_ = v_val_5872_;
v___y_5631_ = v_a_5617_;
v___y_5632_ = v_a_5618_;
v___y_5633_ = v_a_5619_;
v___y_5634_ = v_a_5620_;
v___y_5635_ = v_a_5621_;
v___y_5636_ = v_a_5622_;
v___y_5637_ = v_a_5623_;
v___y_5638_ = v_a_5624_;
v___y_5639_ = v_a_5625_;
v___y_5640_ = v_a_5626_;
goto v___jp_5628_;
}
else
{
lean_dec_ref(v___f_5883_);
lean_dec(v_val_5872_);
lean_dec_ref(v_e_5615_);
return v___x_5901_;
}
}
}
}
else
{
lean_dec_ref(v___f_5883_);
lean_dec(v_val_5872_);
lean_dec_ref(v_e_5615_);
return v___x_5887_;
}
}
}
}
else
{
lean_object* v___x_5905_; lean_object* v___x_5907_; 
lean_dec(v_a_5874_);
lean_dec(v_val_5872_);
lean_dec_ref(v_e_5615_);
v___x_5905_ = lean_box(0);
if (v_isShared_5877_ == 0)
{
lean_ctor_set(v___x_5876_, 0, v___x_5905_);
v___x_5907_ = v___x_5876_;
goto v_reusejp_5906_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v___x_5905_);
v___x_5907_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5906_;
}
v_reusejp_5906_:
{
return v___x_5907_;
}
}
}
}
else
{
lean_object* v_a_5910_; lean_object* v___x_5912_; uint8_t v_isShared_5913_; uint8_t v_isSharedCheck_5917_; 
lean_dec(v_val_5872_);
lean_dec_ref(v_e_5615_);
v_a_5910_ = lean_ctor_get(v___x_5873_, 0);
v_isSharedCheck_5917_ = !lean_is_exclusive(v___x_5873_);
if (v_isSharedCheck_5917_ == 0)
{
v___x_5912_ = v___x_5873_;
v_isShared_5913_ = v_isSharedCheck_5917_;
goto v_resetjp_5911_;
}
else
{
lean_inc(v_a_5910_);
lean_dec(v___x_5873_);
v___x_5912_ = lean_box(0);
v_isShared_5913_ = v_isSharedCheck_5917_;
goto v_resetjp_5911_;
}
v_resetjp_5911_:
{
lean_object* v___x_5915_; 
if (v_isShared_5913_ == 0)
{
v___x_5915_ = v___x_5912_;
goto v_reusejp_5914_;
}
else
{
lean_object* v_reuseFailAlloc_5916_; 
v_reuseFailAlloc_5916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5916_, 0, v_a_5910_);
v___x_5915_ = v_reuseFailAlloc_5916_;
goto v_reusejp_5914_;
}
v_reusejp_5914_:
{
return v___x_5915_;
}
}
}
}
else
{
lean_object* v___x_5918_; lean_object* v___x_5920_; 
lean_dec(v_a_5868_);
lean_dec_ref(v_e_5615_);
v___x_5918_ = lean_box(0);
if (v_isShared_5871_ == 0)
{
lean_ctor_set(v___x_5870_, 0, v___x_5918_);
v___x_5920_ = v___x_5870_;
goto v_reusejp_5919_;
}
else
{
lean_object* v_reuseFailAlloc_5921_; 
v_reuseFailAlloc_5921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5921_, 0, v___x_5918_);
v___x_5920_ = v_reuseFailAlloc_5921_;
goto v_reusejp_5919_;
}
v_reusejp_5919_:
{
return v___x_5920_;
}
}
}
}
else
{
lean_object* v_a_5923_; lean_object* v___x_5925_; uint8_t v_isShared_5926_; uint8_t v_isSharedCheck_5930_; 
lean_dec_ref(v_e_5615_);
v_a_5923_ = lean_ctor_get(v___x_5867_, 0);
v_isSharedCheck_5930_ = !lean_is_exclusive(v___x_5867_);
if (v_isSharedCheck_5930_ == 0)
{
v___x_5925_ = v___x_5867_;
v_isShared_5926_ = v_isSharedCheck_5930_;
goto v_resetjp_5924_;
}
else
{
lean_inc(v_a_5923_);
lean_dec(v___x_5867_);
v___x_5925_ = lean_box(0);
v_isShared_5926_ = v_isSharedCheck_5930_;
goto v_resetjp_5924_;
}
v_resetjp_5924_:
{
lean_object* v___x_5928_; 
if (v_isShared_5926_ == 0)
{
v___x_5928_ = v___x_5925_;
goto v_reusejp_5927_;
}
else
{
lean_object* v_reuseFailAlloc_5929_; 
v_reuseFailAlloc_5929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5929_, 0, v_a_5923_);
v___x_5928_ = v_reuseFailAlloc_5929_;
goto v_reusejp_5927_;
}
v_reusejp_5927_:
{
return v___x_5928_;
}
}
}
}
}
else
{
lean_object* v_a_5931_; lean_object* v___x_5933_; uint8_t v_isShared_5934_; uint8_t v_isSharedCheck_5938_; 
lean_dec(v_val_5719_);
lean_dec_ref(v_e_5615_);
v_a_5931_ = lean_ctor_get(v___x_5819_, 0);
v_isSharedCheck_5938_ = !lean_is_exclusive(v___x_5819_);
if (v_isSharedCheck_5938_ == 0)
{
v___x_5933_ = v___x_5819_;
v_isShared_5934_ = v_isSharedCheck_5938_;
goto v_resetjp_5932_;
}
else
{
lean_inc(v_a_5931_);
lean_dec(v___x_5819_);
v___x_5933_ = lean_box(0);
v_isShared_5934_ = v_isSharedCheck_5938_;
goto v_resetjp_5932_;
}
v_resetjp_5932_:
{
lean_object* v___x_5936_; 
if (v_isShared_5934_ == 0)
{
v___x_5936_ = v___x_5933_;
goto v_reusejp_5935_;
}
else
{
lean_object* v_reuseFailAlloc_5937_; 
v_reuseFailAlloc_5937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5937_, 0, v_a_5931_);
v___x_5936_ = v_reuseFailAlloc_5937_;
goto v_reusejp_5935_;
}
v_reusejp_5935_:
{
return v___x_5936_;
}
}
}
}
}
else
{
lean_object* v_a_5939_; lean_object* v___x_5941_; uint8_t v_isShared_5942_; uint8_t v_isSharedCheck_5946_; 
lean_dec(v_val_5719_);
lean_dec_ref(v_e_5615_);
v_a_5939_ = lean_ctor_get(v___x_5771_, 0);
v_isSharedCheck_5946_ = !lean_is_exclusive(v___x_5771_);
if (v_isSharedCheck_5946_ == 0)
{
v___x_5941_ = v___x_5771_;
v_isShared_5942_ = v_isSharedCheck_5946_;
goto v_resetjp_5940_;
}
else
{
lean_inc(v_a_5939_);
lean_dec(v___x_5771_);
v___x_5941_ = lean_box(0);
v_isShared_5942_ = v_isSharedCheck_5946_;
goto v_resetjp_5940_;
}
v_resetjp_5940_:
{
lean_object* v___x_5944_; 
if (v_isShared_5942_ == 0)
{
v___x_5944_ = v___x_5941_;
goto v_reusejp_5943_;
}
else
{
lean_object* v_reuseFailAlloc_5945_; 
v_reuseFailAlloc_5945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5945_, 0, v_a_5939_);
v___x_5944_ = v_reuseFailAlloc_5945_;
goto v_reusejp_5943_;
}
v_reusejp_5943_:
{
return v___x_5944_;
}
}
}
}
}
else
{
lean_object* v_a_5947_; lean_object* v___x_5949_; uint8_t v_isShared_5950_; uint8_t v_isSharedCheck_5954_; 
lean_dec(v_val_5719_);
lean_dec_ref(v_e_5615_);
v_a_5947_ = lean_ctor_get(v___x_5722_, 0);
v_isSharedCheck_5954_ = !lean_is_exclusive(v___x_5722_);
if (v_isSharedCheck_5954_ == 0)
{
v___x_5949_ = v___x_5722_;
v_isShared_5950_ = v_isSharedCheck_5954_;
goto v_resetjp_5948_;
}
else
{
lean_inc(v_a_5947_);
lean_dec(v___x_5722_);
v___x_5949_ = lean_box(0);
v_isShared_5950_ = v_isSharedCheck_5954_;
goto v_resetjp_5948_;
}
v_resetjp_5948_:
{
lean_object* v___x_5952_; 
if (v_isShared_5950_ == 0)
{
v___x_5952_ = v___x_5949_;
goto v_reusejp_5951_;
}
else
{
lean_object* v_reuseFailAlloc_5953_; 
v_reuseFailAlloc_5953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5953_, 0, v_a_5947_);
v___x_5952_ = v_reuseFailAlloc_5953_;
goto v_reusejp_5951_;
}
v_reusejp_5951_:
{
return v___x_5952_;
}
}
}
}
}
else
{
lean_object* v___x_5981_; lean_object* v___x_5983_; 
lean_dec(v___x_5718_);
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v___x_5981_ = lean_box(0);
if (v_isShared_5717_ == 0)
{
lean_ctor_set(v___x_5716_, 0, v___x_5981_);
v___x_5983_ = v___x_5716_;
goto v_reusejp_5982_;
}
else
{
lean_object* v_reuseFailAlloc_5984_; 
v_reuseFailAlloc_5984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5984_, 0, v___x_5981_);
v___x_5983_ = v_reuseFailAlloc_5984_;
goto v_reusejp_5982_;
}
v_reusejp_5982_:
{
return v___x_5983_;
}
}
}
}
else
{
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
return v___x_5714_;
}
}
else
{
lean_object* v___x_5987_; lean_object* v___x_5989_; 
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v___x_5987_ = lean_box(0);
if (v_isShared_5712_ == 0)
{
lean_ctor_set(v___x_5711_, 0, v___x_5987_);
v___x_5989_ = v___x_5711_;
goto v_reusejp_5988_;
}
else
{
lean_object* v_reuseFailAlloc_5990_; 
v_reuseFailAlloc_5990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5990_, 0, v___x_5987_);
v___x_5989_ = v_reuseFailAlloc_5990_;
goto v_reusejp_5988_;
}
v_reusejp_5988_:
{
return v___x_5989_;
}
}
}
}
else
{
lean_object* v_a_5992_; lean_object* v___x_5994_; uint8_t v_isShared_5995_; uint8_t v_isSharedCheck_5999_; 
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v_a_5992_ = lean_ctor_get(v___x_5708_, 0);
v_isSharedCheck_5999_ = !lean_is_exclusive(v___x_5708_);
if (v_isSharedCheck_5999_ == 0)
{
v___x_5994_ = v___x_5708_;
v_isShared_5995_ = v_isSharedCheck_5999_;
goto v_resetjp_5993_;
}
else
{
lean_inc(v_a_5992_);
lean_dec(v___x_5708_);
v___x_5994_ = lean_box(0);
v_isShared_5995_ = v_isSharedCheck_5999_;
goto v_resetjp_5993_;
}
v_resetjp_5993_:
{
lean_object* v___x_5997_; 
if (v_isShared_5995_ == 0)
{
v___x_5997_ = v___x_5994_;
goto v_reusejp_5996_;
}
else
{
lean_object* v_reuseFailAlloc_5998_; 
v_reuseFailAlloc_5998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5998_, 0, v_a_5992_);
v___x_5997_ = v_reuseFailAlloc_5998_;
goto v_reusejp_5996_;
}
v_reusejp_5996_:
{
return v___x_5997_;
}
}
}
}
else
{
lean_object* v___x_6000_; lean_object* v___x_6002_; 
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v___x_6000_ = lean_box(0);
if (v_isShared_5701_ == 0)
{
lean_ctor_set(v___x_5700_, 0, v___x_6000_);
v___x_6002_ = v___x_5700_;
goto v_reusejp_6001_;
}
else
{
lean_object* v_reuseFailAlloc_6003_; 
v_reuseFailAlloc_6003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6003_, 0, v___x_6000_);
v___x_6002_ = v_reuseFailAlloc_6003_;
goto v_reusejp_6001_;
}
v_reusejp_6001_:
{
return v___x_6002_;
}
}
}
}
}
else
{
lean_object* v_a_6005_; lean_object* v___x_6007_; uint8_t v_isShared_6008_; uint8_t v_isSharedCheck_6012_; 
lean_dec(v_parent_x3f_5616_);
lean_dec_ref(v_e_5615_);
v_a_6005_ = lean_ctor_get(v___x_5697_, 0);
v_isSharedCheck_6012_ = !lean_is_exclusive(v___x_5697_);
if (v_isSharedCheck_6012_ == 0)
{
v___x_6007_ = v___x_5697_;
v_isShared_6008_ = v_isSharedCheck_6012_;
goto v_resetjp_6006_;
}
else
{
lean_inc(v_a_6005_);
lean_dec(v___x_5697_);
v___x_6007_ = lean_box(0);
v_isShared_6008_ = v_isSharedCheck_6012_;
goto v_resetjp_6006_;
}
v_resetjp_6006_:
{
lean_object* v___x_6010_; 
if (v_isShared_6008_ == 0)
{
v___x_6010_ = v___x_6007_;
goto v_reusejp_6009_;
}
else
{
lean_object* v_reuseFailAlloc_6011_; 
v_reuseFailAlloc_6011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6011_, 0, v_a_6005_);
v___x_6010_ = v_reuseFailAlloc_6011_;
goto v_reusejp_6009_;
}
v_reusejp_6009_:
{
return v___x_6010_;
}
}
}
v___jp_5628_:
{
lean_object* v___x_5641_; 
lean_inc_ref(v_e_5615_);
v___x_5641_ = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(v_e_5615_, v___y_5630_, v___y_5631_, v___y_5635_, v___y_5636_, v___y_5637_, v___y_5638_, v___y_5639_, v___y_5640_);
if (lean_obj_tag(v___x_5641_) == 0)
{
lean_object* v___x_5642_; lean_object* v___x_5643_; 
lean_dec_ref_known(v___x_5641_, 1);
v___x_5642_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5643_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5642_, v_e_5615_, v___y_5631_, v___y_5632_, v___y_5633_, v___y_5634_, v___y_5635_, v___y_5636_, v___y_5637_, v___y_5638_, v___y_5639_, v___y_5640_);
if (lean_obj_tag(v___x_5643_) == 0)
{
lean_object* v___x_5644_; 
lean_dec_ref_known(v___x_5643_, 1);
v___x_5644_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(v___y_5629_, v___y_5630_, v___y_5631_);
lean_dec(v___y_5630_);
return v___x_5644_;
}
else
{
lean_dec(v___y_5630_);
lean_dec_ref(v___y_5629_);
return v___x_5643_;
}
}
else
{
lean_dec(v___y_5630_);
lean_dec_ref(v___y_5629_);
lean_dec_ref(v_e_5615_);
return v___x_5641_;
}
}
v___jp_5645_:
{
lean_object* v___x_5658_; 
lean_inc_ref(v_e_5615_);
v___x_5658_ = l_Lean_Meta_Grind_Arith_CommRing_setTermSemiringId___redArg(v_e_5615_, v___y_5647_, v___y_5648_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_, v___y_5656_, v___y_5657_);
if (lean_obj_tag(v___x_5658_) == 0)
{
lean_object* v___x_5659_; lean_object* v___x_5660_; 
lean_dec_ref_known(v___x_5658_, 1);
v___x_5659_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5660_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5659_, v_e_5615_, v___y_5648_, v___y_5649_, v___y_5650_, v___y_5651_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_, v___y_5656_, v___y_5657_);
if (lean_obj_tag(v___x_5660_) == 0)
{
lean_object* v___x_5661_; 
lean_dec_ref_known(v___x_5660_, 1);
v___x_5661_ = l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___redArg(v___y_5646_, v___y_5647_, v___y_5648_);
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
lean_dec_ref(v_e_5615_);
return v___x_5658_;
}
}
v___jp_5662_:
{
lean_object* v___x_5675_; 
lean_inc_ref(v_e_5615_);
v___x_5675_ = l_Lean_Meta_Grind_Arith_CommRing_setTermRingId___redArg(v_e_5615_, v___y_5664_, v___y_5665_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_);
if (lean_obj_tag(v___x_5675_) == 0)
{
lean_object* v___x_5676_; lean_object* v___x_5677_; 
lean_dec_ref_known(v___x_5675_, 1);
v___x_5676_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5677_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5676_, v_e_5615_, v___y_5665_, v___y_5666_, v___y_5667_, v___y_5668_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_);
if (lean_obj_tag(v___x_5677_) == 0)
{
lean_object* v___x_5678_; 
lean_dec_ref_known(v___x_5677_, 1);
v___x_5678_ = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___redArg(v___y_5663_, v___y_5664_, v___y_5665_);
if (lean_obj_tag(v___x_5678_) == 0)
{
lean_object* v___x_5679_; 
lean_dec_ref_known(v___x_5678_, 1);
v___x_5679_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Internalize_0__Lean_Meta_Grind_Arith_CommRing_processPowIdentityVars(v___y_5664_, v___y_5665_, v___y_5666_, v___y_5667_, v___y_5668_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_);
lean_dec_ref(v___y_5664_);
return v___x_5679_;
}
else
{
lean_dec_ref(v___y_5664_);
return v___x_5678_;
}
}
else
{
lean_dec_ref(v___y_5664_);
lean_dec_ref(v___y_5663_);
return v___x_5677_;
}
}
else
{
lean_dec_ref(v___y_5664_);
lean_dec_ref(v___y_5663_);
lean_dec_ref(v_e_5615_);
return v___x_5675_;
}
}
v___jp_5680_:
{
lean_object* v___x_5693_; 
lean_inc_ref(v_e_5615_);
v___x_5693_ = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommRingId___redArg(v_e_5615_, v___y_5682_, v___y_5683_, v___y_5687_, v___y_5688_, v___y_5689_, v___y_5690_, v___y_5691_, v___y_5692_);
if (lean_obj_tag(v___x_5693_) == 0)
{
lean_object* v___x_5694_; lean_object* v___x_5695_; 
lean_dec_ref_known(v___x_5693_, 1);
v___x_5694_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_5695_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_5694_, v_e_5615_, v___y_5683_, v___y_5684_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_, v___y_5689_, v___y_5690_, v___y_5691_, v___y_5692_);
if (lean_obj_tag(v___x_5695_) == 0)
{
lean_object* v___x_5696_; 
lean_dec_ref_known(v___x_5695_, 1);
v___x_5696_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___redArg(v___y_5681_, v___y_5682_, v___y_5683_);
lean_dec(v___y_5682_);
return v___x_5696_;
}
else
{
lean_dec(v___y_5682_);
lean_dec_ref(v___y_5681_);
return v___x_5695_;
}
}
else
{
lean_dec(v___y_5682_);
lean_dec_ref(v___y_5681_);
lean_dec_ref(v_e_5615_);
return v___x_5693_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_internalize___boxed(lean_object* v_e_6013_, lean_object* v_parent_x3f_6014_, lean_object* v_a_6015_, lean_object* v_a_6016_, lean_object* v_a_6017_, lean_object* v_a_6018_, lean_object* v_a_6019_, lean_object* v_a_6020_, lean_object* v_a_6021_, lean_object* v_a_6022_, lean_object* v_a_6023_, lean_object* v_a_6024_, lean_object* v_a_6025_){
_start:
{
lean_object* v_res_6026_; 
v_res_6026_ = l_Lean_Meta_Grind_Arith_CommRing_internalize(v_e_6013_, v_parent_x3f_6014_, v_a_6015_, v_a_6016_, v_a_6017_, v_a_6018_, v_a_6019_, v_a_6020_, v_a_6021_, v_a_6022_, v_a_6023_, v_a_6024_);
lean_dec(v_a_6024_);
lean_dec_ref(v_a_6023_);
lean_dec(v_a_6022_);
lean_dec_ref(v_a_6021_);
lean_dec(v_a_6020_);
lean_dec_ref(v_a_6019_);
lean_dec(v_a_6018_);
lean_dec_ref(v_a_6017_);
lean_dec(v_a_6016_);
lean_dec(v_a_6015_);
return v_res_6026_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(lean_object* v_cls_6027_, lean_object* v_msg_6028_, lean_object* v___y_6029_, lean_object* v___y_6030_, lean_object* v___y_6031_, lean_object* v___y_6032_, lean_object* v___y_6033_, lean_object* v___y_6034_, lean_object* v___y_6035_, lean_object* v___y_6036_, lean_object* v___y_6037_, lean_object* v___y_6038_, lean_object* v___y_6039_){
_start:
{
lean_object* v___x_6041_; 
v___x_6041_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___redArg(v_cls_6027_, v_msg_6028_, v___y_6036_, v___y_6037_, v___y_6038_, v___y_6039_);
return v___x_6041_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0___boxed(lean_object* v_cls_6042_, lean_object* v_msg_6043_, lean_object* v___y_6044_, lean_object* v___y_6045_, lean_object* v___y_6046_, lean_object* v___y_6047_, lean_object* v___y_6048_, lean_object* v___y_6049_, lean_object* v___y_6050_, lean_object* v___y_6051_, lean_object* v___y_6052_, lean_object* v___y_6053_, lean_object* v___y_6054_, lean_object* v___y_6055_){
_start:
{
lean_object* v_res_6056_; 
v_res_6056_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__0(v_cls_6042_, v_msg_6043_, v___y_6044_, v___y_6045_, v___y_6046_, v___y_6047_, v___y_6048_, v___y_6049_, v___y_6050_, v___y_6051_, v___y_6052_, v___y_6053_, v___y_6054_);
lean_dec(v___y_6054_);
lean_dec_ref(v___y_6053_);
lean_dec(v___y_6052_);
lean_dec_ref(v___y_6051_);
lean_dec(v___y_6050_);
lean_dec_ref(v___y_6049_);
lean_dec(v___y_6048_);
lean_dec_ref(v___y_6047_);
lean_dec(v___y_6046_);
lean_dec(v___y_6045_);
lean_dec(v___y_6044_);
return v_res_6056_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(lean_object* v_cls_6057_, lean_object* v_msg_6058_, lean_object* v___y_6059_, lean_object* v___y_6060_, lean_object* v___y_6061_, lean_object* v___y_6062_, lean_object* v___y_6063_, lean_object* v___y_6064_, lean_object* v___y_6065_, lean_object* v___y_6066_, lean_object* v___y_6067_, lean_object* v___y_6068_, lean_object* v___y_6069_){
_start:
{
lean_object* v___x_6071_; 
v___x_6071_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___redArg(v_cls_6057_, v_msg_6058_, v___y_6066_, v___y_6067_, v___y_6068_, v___y_6069_);
return v___x_6071_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1___boxed(lean_object* v_cls_6072_, lean_object* v_msg_6073_, lean_object* v___y_6074_, lean_object* v___y_6075_, lean_object* v___y_6076_, lean_object* v___y_6077_, lean_object* v___y_6078_, lean_object* v___y_6079_, lean_object* v___y_6080_, lean_object* v___y_6081_, lean_object* v___y_6082_, lean_object* v___y_6083_, lean_object* v___y_6084_, lean_object* v___y_6085_){
_start:
{
lean_object* v_res_6086_; 
v_res_6086_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__1(v_cls_6072_, v_msg_6073_, v___y_6074_, v___y_6075_, v___y_6076_, v___y_6077_, v___y_6078_, v___y_6079_, v___y_6080_, v___y_6081_, v___y_6082_, v___y_6083_, v___y_6084_);
lean_dec(v___y_6084_);
lean_dec_ref(v___y_6083_);
lean_dec(v___y_6082_);
lean_dec_ref(v___y_6081_);
lean_dec(v___y_6080_);
lean_dec_ref(v___y_6079_);
lean_dec(v___y_6078_);
lean_dec_ref(v___y_6077_);
lean_dec(v___y_6076_);
lean_dec(v___y_6075_);
lean_dec(v___y_6074_);
return v_res_6086_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(lean_object* v_cls_6087_, lean_object* v_msg_6088_, lean_object* v___y_6089_, lean_object* v___y_6090_, lean_object* v___y_6091_, lean_object* v___y_6092_, lean_object* v___y_6093_, lean_object* v___y_6094_, lean_object* v___y_6095_, lean_object* v___y_6096_, lean_object* v___y_6097_, lean_object* v___y_6098_, lean_object* v___y_6099_){
_start:
{
lean_object* v___x_6101_; 
v___x_6101_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___redArg(v_cls_6087_, v_msg_6088_, v___y_6096_, v___y_6097_, v___y_6098_, v___y_6099_);
return v___x_6101_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2___boxed(lean_object* v_cls_6102_, lean_object* v_msg_6103_, lean_object* v___y_6104_, lean_object* v___y_6105_, lean_object* v___y_6106_, lean_object* v___y_6107_, lean_object* v___y_6108_, lean_object* v___y_6109_, lean_object* v___y_6110_, lean_object* v___y_6111_, lean_object* v___y_6112_, lean_object* v___y_6113_, lean_object* v___y_6114_, lean_object* v___y_6115_){
_start:
{
lean_object* v_res_6116_; 
v_res_6116_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_CommRing_internalize_spec__2(v_cls_6102_, v_msg_6103_, v___y_6104_, v___y_6105_, v___y_6106_, v___y_6107_, v___y_6108_, v___y_6109_, v___y_6110_, v___y_6111_, v___y_6112_, v___y_6113_, v___y_6114_);
lean_dec(v___y_6114_);
lean_dec_ref(v___y_6113_);
lean_dec(v___y_6112_);
lean_dec_ref(v___y_6111_);
lean_dec(v___y_6110_);
lean_dec_ref(v___y_6109_);
lean_dec(v___y_6108_);
lean_dec_ref(v___y_6107_);
lean_dec(v___y_6106_);
lean_dec(v___y_6105_);
lean_dec(v___y_6104_);
return v_res_6116_;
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
