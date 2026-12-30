// Lean compiler output
// Module: Lean.Meta.DiscrTree.Main
// Imports: public import Lean.Meta.Basic public import Lean.Meta.DiscrTree.Util import Lean.Meta.WHNF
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
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_throwIsDefEqStuck___redArg();
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint64_t l_Lean_Meta_DiscrTree_Key_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isStrictImplicit(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Meta_DiscrTree_insertKeyValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed(lean_object*, lean_object*);
uint8_t l_Array_isEqvAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_arity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_arity___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "_discr_tree_tmp"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 72, 223, 190, 190, 84, 146, 120)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__3 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__3_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__4 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__6 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__6_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(lean_object*);
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__0_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__3 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__3_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Add"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__4 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__4_value),LEAN_SCALAR_PTR_LITERAL(123, 91, 0, 102, 155, 93, 69, 240)}};
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 34, 112, 179, 66, 45, 192, 92)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__3_value),LEAN_SCALAR_PTR_LITERAL(210, 189, 86, 121, 130, 22, 242, 236)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_reduceDT(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_mkPathAux(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_mkPath(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__2_value;
static const lean_array_object l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4;
static const lean_closure_object l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5_value;
static const lean_array_object l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insertIfSpecific(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchLiberal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_arity(lean_object* v_x_1_){
_start:
{
switch(lean_obj_tag(v_x_1_))
{
case 4:
{
lean_object* v_a_2_; 
v_a_2_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_a_2_);
return v_a_2_;
}
case 3:
{
lean_object* v_a_3_; 
v_a_3_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_a_3_);
return v_a_3_;
}
case 5:
{
lean_object* v___x_4_; 
v___x_4_ = lean_unsigned_to_nat(1u);
return v___x_4_;
}
case 6:
{
lean_object* v_a_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v_a_5_ = lean_ctor_get(v_x_1_, 2);
v___x_6_ = lean_unsigned_to_nat(1u);
v___x_7_ = lean_nat_add(v___x_6_, v_a_5_);
return v___x_7_;
}
default: 
{
lean_object* v___x_8_; 
v___x_8_ = lean_unsigned_to_nat(0u);
return v___x_8_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_arity___boxed(lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Meta_DiscrTree_Key_arity(v_x_9_);
lean_dec(v_x_9_);
return v_res_10_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar___closed__0(void){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId));
v___x_16_ = l_Lean_mkMVar(v___x_15_);
return v___x_16_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar(void){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar___closed__0, &l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar___closed__0_once, _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar___closed__0);
return v___x_17_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(lean_object* v_a_18_, lean_object* v_i_19_, lean_object* v_infos_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_array_get_size(v_infos_20_);
v___x_27_ = lean_nat_dec_lt(v_i_19_, v___x_26_);
if (v___x_27_ == 0)
{
return l_Lean_Meta_isProof(v_a_18_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
}
else
{
lean_object* v_info_30_; uint8_t v_isInstance_31_; uint8_t v___y_33_; 
v_info_30_ = lean_array_fget_borrowed(v_infos_20_, v_i_19_);
v_isInstance_31_ = lean_ctor_get_uint8(v_info_30_, sizeof(void*)*1 + 4);
if (v_isInstance_31_ == 0)
{
uint8_t v___x_41_; 
v___x_41_ = l_Lean_Meta_ParamInfo_isImplicit(v_info_30_);
if (v___x_41_ == 0)
{
uint8_t v___x_42_; 
v___x_42_ = l_Lean_Meta_ParamInfo_isStrictImplicit(v_info_30_);
if (v___x_42_ == 0)
{
return l_Lean_Meta_isProof(v_a_18_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
}
else
{
v___y_33_ = v___x_42_;
goto v___jp_32_;
}
}
else
{
v___y_33_ = v___x_27_;
goto v___jp_32_;
}
}
else
{
uint8_t v_tag_45_; lean_object* v___x_46_; 
lean_dec_ref(v_a_18_);
v_tag_45_ = 0;
v___x_46_ = lean_box(v___x_27_);
struct lean_results_1 _res = {v___x_46_, v_tag_45_};
return _res;
}
v___jp_32_:
{
lean_object* v___y_34_; uint8_t v___y_35_; 
{
struct lean_results_1 _res = l_Lean_Meta_isType(v_a_18_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
v___y_34_ = _res.v0;
v___y_35_ = _res.v1;
}
if (v___y_35_ == 0)
{
uint8_t v___x_36_; 
v___x_36_ = lean_unbox(v___y_34_);
lean_dec(v___y_34_);
if (v___x_36_ == 0)
{
uint8_t v_tag_37_; lean_object* v___x_38_; 
v_tag_37_ = 0;
v___x_38_ = lean_box(v___y_33_);
struct lean_results_1 _res = {v___x_38_, v_tag_37_};
return _res;
}
else
{
uint8_t v_tag_39_; lean_object* v___x_40_; 
v_tag_39_ = 0;
v___x_40_ = lean_box(v_isInstance_31_);
struct lean_results_1 _res = {v___x_40_, v_tag_39_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_34_, v___y_35_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg___boxed(lean_object* v_a_47_, lean_object* v_i_48_, lean_object* v_infos_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(v_a_47_, v_i_48_, v_infos_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v_a_53_);
lean_dec_ref(v_a_52_);
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
lean_dec_ref(v_infos_49_);
lean_dec(v_i_48_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(lean_object* v_infos_56_, lean_object* v_x_57_, lean_object* v_x_58_, lean_object* v_x_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
if (lean_ptr_tag(v_x_58_) == 5)
{
lean_object* v_fn_65_; lean_object* v_arg_66_; lean_object* v___y_67_; uint8_t v___y_68_; 
v_fn_65_ = lean_ctor_get(v_x_58_, 0);
lean_inc_ref(v_fn_65_);
v_arg_66_ = lean_ctor_get(v_x_58_, 1);
lean_inc_ref_n(v_arg_66_, 2);
lean_dec_ref_known(v_x_58_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(v_arg_66_, v_x_57_, v_infos_56_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
uint8_t v___x_69_; 
v___x_69_ = lean_unbox(v___y_67_);
lean_dec(v___y_67_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = lean_unsigned_to_nat(1u);
v___x_71_ = lean_nat_sub(v_x_57_, v___x_70_);
lean_dec(v_x_57_);
v___x_72_ = lean_array_push(v_x_59_, v_arg_66_);
v_x_57_ = v___x_71_;
v_x_58_ = v_fn_65_;
v_x_59_ = v___x_72_;
goto _start;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec_ref(v_arg_66_);
v___x_75_ = lean_unsigned_to_nat(1u);
v___x_76_ = lean_nat_sub(v_x_57_, v___x_75_);
lean_dec(v_x_57_);
v___x_77_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
v___x_78_ = lean_array_push(v_x_59_, v___x_77_);
v_x_57_ = v___x_76_;
v_x_58_ = v_fn_65_;
v_x_59_ = v___x_78_;
goto _start;
}
}
else
{
uint8_t v_tag_81_; 
lean_dec_ref(v_arg_66_);
lean_dec_ref(v_fn_65_);
lean_dec_ref(v_x_59_);
lean_dec(v_x_57_);
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_81_};
return _res;
}
}
else
{
uint8_t v_tag_82_; 
lean_dec_ref(v_x_58_);
lean_dec(v_x_57_);
v_tag_82_ = 0;
struct lean_results_1 _res = {v_x_59_, v_tag_82_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux___boxed(lean_object* v_infos_83_, lean_object* v_x_84_, lean_object* v_x_85_, lean_object* v_x_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(v_infos_83_, v_x_84_, v_x_85_, v_x_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec_ref(v_infos_83_);
return v_res_92_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(lean_object* v_e_107_){
_start:
{
uint8_t v___x_108_; uint8_t v___x_109_; 
v___x_108_ = l_Lean_Expr_isRawNatLit(v_e_107_);
v___x_109_ = 1;
if (v___x_108_ == 0)
{
lean_object* v_f_110_; uint8_t v___x_111_; 
v_f_110_ = l_Lean_Expr_getAppFn(v_e_107_);
v___x_111_ = l_Lean_Expr_isConst(v_f_110_);
if (v___x_111_ == 0)
{
lean_dec_ref(v_f_110_);
lean_dec_ref(v_e_107_);
return v___x_108_;
}
else
{
lean_object* v_fName_112_; lean_object* v___x_130_; uint8_t v___x_131_; 
v_fName_112_ = l_Lean_Expr_constName_x21(v_f_110_);
lean_dec_ref(v_f_110_);
v___x_130_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_131_ = lean_name_eq(v_fName_112_, v___x_130_);
if (v___x_131_ == 0)
{
goto v___jp_119_;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_132_ = l_Lean_Expr_getAppNumArgs(v_e_107_);
v___x_133_ = lean_unsigned_to_nat(1u);
v___x_134_ = lean_nat_dec_eq(v___x_132_, v___x_133_);
lean_dec(v___x_132_);
if (v___x_134_ == 0)
{
goto v___jp_119_;
}
else
{
lean_object* v___x_135_; 
lean_dec(v_fName_112_);
v___x_135_ = l_Lean_Expr_appArg_x21(v_e_107_);
lean_dec_ref(v_e_107_);
v_e_107_ = v___x_135_;
goto _start;
}
}
v___jp_113_:
{
lean_object* v___x_114_; uint8_t v___x_115_; 
v___x_114_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2));
v___x_115_ = lean_name_eq(v_fName_112_, v___x_114_);
lean_dec(v_fName_112_);
if (v___x_115_ == 0)
{
lean_dec_ref(v_e_107_);
return v___x_108_;
}
else
{
lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_116_ = l_Lean_Expr_getAppNumArgs(v_e_107_);
lean_dec_ref(v_e_107_);
v___x_117_ = lean_unsigned_to_nat(0u);
v___x_118_ = lean_nat_dec_eq(v___x_116_, v___x_117_);
lean_dec(v___x_116_);
if (v___x_118_ == 0)
{
return v___x_118_;
}
else
{
return v___x_109_;
}
}
}
v___jp_119_:
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5));
v___x_121_ = lean_name_eq(v_fName_112_, v___x_120_);
if (v___x_121_ == 0)
{
goto v___jp_113_;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_122_ = l_Lean_Expr_getAppNumArgs(v_e_107_);
v___x_123_ = lean_unsigned_to_nat(3u);
v___x_124_ = lean_nat_dec_eq(v___x_122_, v___x_123_);
if (v___x_124_ == 0)
{
lean_dec(v___x_122_);
goto v___jp_113_;
}
else
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec(v_fName_112_);
v___x_125_ = lean_unsigned_to_nat(1u);
v___x_126_ = lean_nat_sub(v___x_122_, v___x_125_);
lean_dec(v___x_122_);
v___x_127_ = lean_nat_sub(v___x_126_, v___x_125_);
lean_dec(v___x_126_);
v___x_128_ = l_Lean_Expr_getRevArg_x21(v_e_107_, v___x_127_);
lean_dec_ref(v_e_107_);
v_e_107_ = v___x_128_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v_e_107_);
return v___x_109_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___boxed(lean_object* v_e_137_){
_start:
{
uint8_t v_res_138_; lean_object* v_r_139_; 
v_res_138_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v_e_137_);
v_r_139_ = lean_box(v_res_138_);
return v_r_139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(lean_object* v_e_142_){
_start:
{
lean_object* v_f_143_; 
v_f_143_ = l_Lean_Expr_getAppFn(v_e_142_);
switch(lean_ptr_tag(v_f_143_))
{
case 9:
{
lean_object* v_a_144_; 
lean_dec_ref(v_e_142_);
v_a_144_ = lean_ctor_get(v_f_143_, 0);
lean_inc_ref(v_a_144_);
lean_dec_ref_known(v_f_143_, 1);
if (lean_ptr_tag(v_a_144_) == 0)
{
lean_object* v_val_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_152_; 
v_val_145_ = lean_ctor_get(v_a_144_, 0);
v_isSharedCheck_152_ = !lean_is_exclusive(v_a_144_);
if (v_isSharedCheck_152_ == 0)
{
v___x_147_ = v_a_144_;
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_val_145_);
lean_dec(v_a_144_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_150_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set_tag(v___x_147_, 1);
v___x_150_ = v___x_147_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_val_145_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
else
{
lean_object* v___x_153_; 
lean_dec_ref(v_a_144_);
v___x_153_ = lean_box(0);
return v___x_153_;
}
}
case 4:
{
lean_object* v_declName_154_; lean_object* v___x_175_; uint8_t v___x_176_; 
v_declName_154_ = lean_ctor_get(v_f_143_, 0);
lean_inc(v_declName_154_);
lean_dec_ref_known(v_f_143_, 2);
v___x_175_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_176_ = lean_name_eq(v_declName_154_, v___x_175_);
if (v___x_176_ == 0)
{
goto v___jp_164_;
}
else
{
lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_177_ = l_Lean_Expr_getAppNumArgs(v_e_142_);
v___x_178_ = lean_unsigned_to_nat(1u);
v___x_179_ = lean_nat_dec_eq(v___x_177_, v___x_178_);
lean_dec(v___x_177_);
if (v___x_179_ == 0)
{
goto v___jp_164_;
}
else
{
lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v_declName_154_);
v___x_180_ = l_Lean_Expr_appArg_x21(v_e_142_);
lean_dec_ref(v_e_142_);
v___x_181_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(v___x_180_);
if (!lean_is_scalar(v___x_181_))
{
lean_object* v_val_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_190_; 
v_val_182_ = lean_ctor_get(v___x_181_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v___x_181_);
if (v_isSharedCheck_190_ == 0)
{
v___x_184_ = v___x_181_;
v_isShared_185_ = v_isSharedCheck_190_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_val_182_);
lean_dec(v___x_181_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_190_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_186_ = lean_nat_add(v_val_182_, v___x_178_);
lean_dec(v_val_182_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_186_);
v___x_188_ = v___x_184_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_186_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
else
{
return v___x_181_;
}
}
}
v___jp_155_:
{
lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2));
v___x_157_ = lean_name_eq(v_declName_154_, v___x_156_);
lean_dec(v_declName_154_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; 
lean_dec_ref(v_e_142_);
v___x_158_ = lean_box(0);
return v___x_158_;
}
else
{
lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_159_ = l_Lean_Expr_getAppNumArgs(v_e_142_);
lean_dec_ref(v_e_142_);
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = lean_nat_dec_eq(v___x_159_, v___x_160_);
lean_dec(v___x_159_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; 
v___x_162_ = lean_box(0);
return v___x_162_;
}
else
{
lean_object* v___x_163_; 
v___x_163_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0));
return v___x_163_;
}
}
}
v___jp_164_:
{
lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_165_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5));
v___x_166_ = lean_name_eq(v_declName_154_, v___x_165_);
if (v___x_166_ == 0)
{
goto v___jp_155_;
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_167_ = l_Lean_Expr_getAppNumArgs(v_e_142_);
v___x_168_ = lean_unsigned_to_nat(3u);
v___x_169_ = lean_nat_dec_eq(v___x_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_dec(v___x_167_);
goto v___jp_155_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
lean_dec(v_declName_154_);
v___x_170_ = lean_unsigned_to_nat(1u);
v___x_171_ = lean_nat_sub(v___x_167_, v___x_170_);
lean_dec(v___x_167_);
v___x_172_ = lean_nat_sub(v___x_171_, v___x_170_);
lean_dec(v___x_171_);
v___x_173_ = l_Lean_Expr_getRevArg_x21(v_e_142_, v___x_172_);
lean_dec_ref(v_e_142_);
v_e_142_ = v___x_173_;
goto _start;
}
}
}
}
default: 
{
lean_object* v___x_191_; 
lean_dec_ref(v_f_143_);
lean_dec_ref(v_e_142_);
v___x_191_ = lean_box(0);
return v___x_191_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(lean_object* v_e_192_){
_start:
{
uint8_t v___x_193_; 
lean_inc_ref(v_e_192_);
v___x_193_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v_e_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; 
lean_dec_ref(v_e_192_);
v___x_194_ = lean_box(0);
return v___x_194_;
}
else
{
lean_object* v___x_195_; 
v___x_195_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(v_e_192_);
if (lean_obj_tag(v___x_195_) == 1)
{
lean_object* v_val_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_204_; 
v_val_196_ = lean_ctor_get(v___x_195_, 0);
v_isSharedCheck_204_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_204_ == 0)
{
v___x_198_ = v___x_195_;
v_isShared_199_ = v_isSharedCheck_204_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_val_196_);
lean_dec(v___x_195_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_204_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v___x_200_; lean_object* v___x_202_; 
v___x_200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_200_, 0, v_val_196_);
if (v_isShared_199_ == 0)
{
lean_ctor_set(v___x_198_, 0, v___x_200_);
v___x_202_ = v___x_198_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
}
else
{
lean_object* v___x_205_; 
lean_dec(v___x_195_);
v___x_205_ = lean_box(0);
return v___x_205_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(lean_object* v_e_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = lean_whnf(v_e_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v___x_216_; uint8_t v___x_217_; uint8_t v_tag_218_; lean_object* v___x_219_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_a_215_);
lean_dec_ref_known(v___x_214_, 1);
v___x_216_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___closed__0));
v___x_217_ = l_Lean_Expr_isConstOf(v_a_215_, v___x_216_);
lean_dec(v_a_215_);
v_tag_218_ = 0;
v___x_219_ = lean_box(v___x_217_);
struct lean_results_1 _res = {v___x_219_, v_tag_218_};
return _res;
}
else
{
lean_object* v_a_220_; uint8_t v_tag_221_; 
v_a_220_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_a_220_);
lean_dec_ref_known(v___x_214_, 1);
v_tag_221_ = 1;
struct lean_results_1 _res = {v_a_220_, v_tag_221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___boxed(lean_object* v_e_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
lean_object* v_res_228_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(v_e_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_);
v_res_228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_228_, 0, _res.v0);
}
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
return v_res_228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(lean_object* v_fName_242_, lean_object* v_e_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_292_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6));
v___x_293_ = lean_name_eq(v_fName_242_, v___x_292_);
if (v___x_293_ == 0)
{
goto v___jp_276_;
}
else
{
lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_294_ = l_Lean_Expr_getAppNumArgs(v_e_243_);
v___x_295_ = lean_unsigned_to_nat(2u);
v___x_296_ = lean_nat_dec_eq(v___x_294_, v___x_295_);
lean_dec(v___x_294_);
if (v___x_296_ == 0)
{
goto v___jp_276_;
}
else
{
lean_object* v___x_297_; uint8_t v___x_298_; uint8_t v_tag_299_; lean_object* v___x_300_; 
v___x_297_ = l_Lean_Expr_appArg_x21(v_e_243_);
v___x_298_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v___x_297_);
v_tag_299_ = 0;
v___x_300_ = lean_box(v___x_298_);
struct lean_results_1 _res = {v___x_300_, v_tag_299_};
return _res;
}
}
v___jp_249_:
{
lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_250_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_251_ = lean_name_eq(v_fName_242_, v___x_250_);
if (v___x_251_ == 0)
{
uint8_t v_tag_252_; lean_object* v___x_253_; 
v_tag_252_ = 0;
v___x_253_ = lean_box(v___x_251_);
struct lean_results_1 _res = {v___x_253_, v_tag_252_};
return _res;
}
else
{
lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; uint8_t v_tag_257_; lean_object* v___x_258_; 
v___x_254_ = l_Lean_Expr_getAppNumArgs(v_e_243_);
v___x_255_ = lean_unsigned_to_nat(1u);
v___x_256_ = lean_nat_dec_eq(v___x_254_, v___x_255_);
lean_dec(v___x_254_);
v_tag_257_ = 0;
v___x_258_ = lean_box(v___x_256_);
struct lean_results_1 _res = {v___x_258_, v_tag_257_};
return _res;
}
}
v___jp_259_:
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2));
v___x_261_ = lean_name_eq(v_fName_242_, v___x_260_);
if (v___x_261_ == 0)
{
goto v___jp_249_;
}
else
{
lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_262_ = l_Lean_Expr_getAppNumArgs(v_e_243_);
v___x_263_ = lean_unsigned_to_nat(6u);
v___x_264_ = lean_nat_dec_eq(v___x_262_, v___x_263_);
if (v___x_264_ == 0)
{
lean_dec(v___x_262_);
goto v___jp_249_;
}
else
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v___x_265_ = lean_unsigned_to_nat(1u);
v___x_266_ = lean_nat_sub(v___x_262_, v___x_265_);
lean_dec(v___x_262_);
v___x_267_ = lean_nat_sub(v___x_266_, v___x_265_);
lean_dec(v___x_266_);
v___x_268_ = l_Lean_Expr_getRevArg_x21(v_e_243_, v___x_267_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(v___x_268_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
uint8_t v___x_271_; 
v___x_271_ = lean_unbox(v___y_269_);
if (v___x_271_ == 0)
{
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
else
{
lean_object* v___x_272_; uint8_t v___x_273_; uint8_t v_tag_274_; lean_object* v___x_275_; 
lean_dec(v___y_269_);
v___x_272_ = l_Lean_Expr_appArg_x21(v_e_243_);
v___x_273_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v___x_272_);
v_tag_274_ = 0;
v___x_275_ = lean_box(v___x_273_);
struct lean_results_1 _res = {v___x_275_, v_tag_274_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
}
}
}
v___jp_276_:
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5));
v___x_278_ = lean_name_eq(v_fName_242_, v___x_277_);
if (v___x_278_ == 0)
{
goto v___jp_259_;
}
else
{
lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_279_ = l_Lean_Expr_getAppNumArgs(v_e_243_);
v___x_280_ = lean_unsigned_to_nat(4u);
v___x_281_ = lean_nat_dec_eq(v___x_279_, v___x_280_);
if (v___x_281_ == 0)
{
lean_dec(v___x_279_);
goto v___jp_259_;
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
v___x_282_ = lean_unsigned_to_nat(1u);
v___x_283_ = lean_nat_sub(v___x_279_, v___x_282_);
lean_dec(v___x_279_);
v___x_284_ = l_Lean_Expr_getRevArg_x21(v_e_243_, v___x_283_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(v___x_284_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = lean_unbox(v___y_285_);
if (v___x_287_ == 0)
{
struct lean_results_1 _res = {v___y_285_, v___y_286_};
return _res;
}
else
{
lean_object* v___x_288_; uint8_t v___x_289_; uint8_t v_tag_290_; lean_object* v___x_291_; 
lean_dec(v___y_285_);
v___x_288_ = l_Lean_Expr_appArg_x21(v_e_243_);
v___x_289_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v___x_288_);
v_tag_290_ = 0;
v___x_291_ = lean_box(v___x_289_);
struct lean_results_1 _res = {v___x_291_, v_tag_290_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_285_, v___y_286_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___boxed(lean_object* v_fName_301_, lean_object* v_e_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_fName_301_, v_e_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec_ref(v_e_302_);
lean_dec(v_fName_301_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar(lean_object* v_fName_309_, lean_object* v_e_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_fName_309_, v_e_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar___boxed(lean_object* v_fName_318_, lean_object* v_e_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar(v_fName_318_, v_e_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec_ref(v_e_319_);
lean_dec(v_fName_318_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_reduce(lean_object* v_e_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_){
_start:
{
lean_object* v___y_332_; uint8_t v___y_333_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfCore(v_e_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
if (v___y_333_ == 0)
{
uint8_t v___x_334_; lean_object* v___y_335_; uint8_t v___y_336_; 
v___x_334_ = 0;
lean_inc(v___y_332_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v___y_332_, v___x_334_, v_a_327_, v_a_328_, v_a_329_, v_a_330_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
if (v___y_336_ == 0)
{
if (!lean_is_scalar(v___y_335_))
{
lean_object* v_val_342_; 
lean_dec(v___y_332_);
v_val_342_ = lean_ctor_get(v___y_335_, 0);
lean_inc(v_val_342_);
lean_dec_ref_known(v___y_335_, 1);
v_e_326_ = v_val_342_;
goto _start;
}
else
{
lean_object* v___x_337_; 
lean_inc(v___y_332_);
v___x_337_ = l_Lean_Expr_etaExpandedStrict_x3f(v___y_332_);
if (!lean_is_scalar(v___x_337_))
{
lean_object* v_val_339_; 
lean_dec(v___y_332_);
v_val_339_ = lean_ctor_get(v___x_337_, 0);
lean_inc(v_val_339_);
lean_dec_ref_known(v___x_337_, 1);
v_e_326_ = v_val_339_;
goto _start;
}
else
{
uint8_t v_tag_338_; 
v_tag_338_ = 0;
struct lean_results_1 _res = {v___y_332_, v_tag_338_};
return _res;
}
}
}
else
{
uint8_t v_tag_345_; 
lean_dec(v___y_332_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_335_, v_tag_345_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_332_, v___y_333_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduce___boxed(lean_object* v_e_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduce(v_e_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec(v_a_348_);
lean_dec_ref(v_a_347_);
return v_res_352_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(lean_object* v_fn_353_){
_start:
{
switch(lean_ptr_tag(v_fn_353_))
{
case 9:
{
uint8_t v___x_354_; 
v___x_354_ = 0;
return v___x_354_;
}
case 4:
{
uint8_t v___x_355_; 
v___x_355_ = 0;
return v___x_355_;
}
case 1:
{
uint8_t v___x_356_; 
v___x_356_ = 0;
return v___x_356_;
}
case 11:
{
uint8_t v___x_357_; 
v___x_357_ = 0;
return v___x_357_;
}
case 7:
{
uint8_t v___x_358_; 
v___x_358_ = 0;
return v___x_358_;
}
default: 
{
uint8_t v___x_359_; 
v___x_359_ = 1;
return v___x_359_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey___boxed(lean_object* v_fn_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(v_fn_360_);
lean_dec_ref(v_fn_360_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(lean_object* v_e_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v___y_369_; uint8_t v___y_370_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfCore(v_e_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
uint8_t v___x_371_; lean_object* v___y_372_; uint8_t v___y_373_; 
v___x_371_ = 0;
lean_inc(v___y_369_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v___y_369_, v___x_371_, v_a_364_, v_a_365_, v_a_366_, v_a_367_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
if (v___y_373_ == 0)
{
if (!lean_is_scalar(v___y_372_))
{
lean_object* v_val_375_; lean_object* v___x_376_; uint8_t v___x_377_; 
v_val_375_ = lean_ctor_get(v___y_372_, 0);
lean_inc(v_val_375_);
lean_dec_ref_known(v___y_372_, 1);
v___x_376_ = l_Lean_Expr_getAppFn(v_val_375_);
v___x_377_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(v___x_376_);
lean_dec_ref(v___x_376_);
if (v___x_377_ == 0)
{
lean_dec(v___y_369_);
v_e_363_ = v_val_375_;
goto _start;
}
else
{
uint8_t v_tag_380_; 
lean_dec(v_val_375_);
v_tag_380_ = 0;
struct lean_results_1 _res = {v___y_369_, v_tag_380_};
return _res;
}
}
else
{
uint8_t v_tag_374_; 
v_tag_374_ = 0;
struct lean_results_1 _res = {v___y_369_, v_tag_374_};
return _res;
}
}
else
{
uint8_t v_tag_381_; 
lean_dec(v___y_369_);
v_tag_381_ = 1;
struct lean_results_1 _res = {v___y_372_, v_tag_381_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_369_, v___y_370_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step___boxed(lean_object* v_e_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_){
_start:
{
lean_object* v_res_388_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(v_e_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
v_res_388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_388_, 0, _res.v0);
}
lean_dec(v_a_386_);
lean_dec_ref(v_a_385_);
lean_dec(v_a_384_);
lean_dec_ref(v_a_383_);
return v_res_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(lean_object* v_declName_389_, lean_object* v___y_390_){
_start:
{
lean_object* v___x_392_; lean_object* v_env_393_; lean_object* v___x_394_; uint8_t v_tag_395_; 
v___x_392_ = lean_st_ref_get(v___y_390_);
v_env_393_ = lean_ctor_get(v___x_392_, 0);
lean_inc_ref(v_env_393_);
lean_dec(v___x_392_);
v___x_394_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_393_, v_declName_389_);
lean_dec_ref(v_env_393_);
v_tag_395_ = 0;
struct lean_results_1 _res = {v___x_394_, v_tag_395_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg___boxed(lean_object* v_declName_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_396_, v___y_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v___y_397_);
return v_res_399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0(lean_object* v_declName_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_400_, v___y_404_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___boxed(lean_object* v_declName_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0(v_declName_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(lean_object* v_e_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_){
_start:
{
lean_object* v___y_422_; lean_object* v___y_423_; lean_object* v___y_424_; lean_object* v___y_425_; lean_object* v___x_432_; uint8_t v_proj_433_; 
v___x_432_ = l_Lean_Meta_Context_config(v_a_416_);
v_proj_433_ = lean_ctor_get_uint8(v___x_432_, 14);
lean_dec_ref(v___x_432_);
if (v_proj_433_ == 0)
{
lean_object* v___x_434_; 
v___x_434_ = l_Lean_Expr_getAppFn(v_e_415_);
if (lean_ptr_tag(v___x_434_) == 4)
{
lean_object* v_declName_435_; lean_object* v___y_436_; uint8_t v___y_437_; 
v_declName_435_ = lean_ctor_get(v___x_434_, 0);
lean_inc(v_declName_435_);
lean_dec_ref_known(v___x_434_, 2);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_435_, v_a_419_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
if (v___y_437_ == 0)
{
if (lean_obj_tag(v___y_436_) == 1)
{
lean_object* v_val_438_; uint8_t v_fromClass_439_; 
v_val_438_ = lean_ctor_get(v___y_436_, 0);
lean_inc(v_val_438_);
lean_dec_ref_known(v___y_436_, 1);
v_fromClass_439_ = lean_ctor_get_uint8(v_val_438_, sizeof(void*)*3);
if (v_fromClass_439_ == 0)
{
lean_object* v_numParams_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v_numParams_440_ = lean_ctor_get(v_val_438_, 1);
lean_inc(v_numParams_440_);
lean_dec(v_val_438_);
v___x_441_ = l_Lean_Expr_getAppNumArgs(v_e_415_);
v___x_442_ = lean_nat_dec_le(v___x_441_, v_numParams_440_);
lean_dec(v_numParams_440_);
lean_dec(v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; 
v___x_443_ = lean_whnf(v_e_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_443_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_443_);
lean_dec_ref(v___x_443_);
return _res;
}
else
{
uint8_t v_tag_444_; 
v_tag_444_ = 0;
struct lean_results_1 _res = {v_e_415_, v_tag_444_};
return _res;
}
}
else
{
lean_dec(v_val_438_);
v___y_422_ = v_a_416_;
v___y_423_ = v_a_417_;
v___y_424_ = v_a_418_;
v___y_425_ = v_a_419_;
goto v___jp_421_;
}
}
else
{
lean_dec(v___y_436_);
v___y_422_ = v_a_416_;
v___y_423_ = v_a_417_;
v___y_424_ = v_a_418_;
v___y_425_ = v_a_419_;
goto v___jp_421_;
}
}
else
{
uint8_t v_tag_445_; 
lean_dec_ref(v_e_415_);
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_436_, v_tag_445_};
return _res;
}
}
else
{
lean_dec_ref(v___x_434_);
v___y_422_ = v_a_416_;
v___y_423_ = v_a_417_;
v___y_424_ = v_a_418_;
v___y_425_ = v_a_419_;
goto v___jp_421_;
}
}
else
{
v___y_422_ = v_a_416_;
v___y_423_ = v_a_417_;
v___y_424_ = v_a_418_;
v___y_425_ = v_a_419_;
goto v___jp_421_;
}
v___jp_421_:
{
lean_object* v___y_426_; uint8_t v___y_427_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(v_e_415_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
if (v___y_427_ == 0)
{
lean_object* v___x_428_; 
lean_inc(v___y_426_);
v___x_428_ = l_Lean_Expr_etaExpandedStrict_x3f(v___y_426_);
if (!lean_is_scalar(v___x_428_))
{
lean_object* v_val_429_; 
lean_dec(v___y_426_);
v_val_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_val_429_);
lean_dec_ref_known(v___x_428_, 1);
v_e_415_ = v_val_429_;
v_a_416_ = v___y_422_;
v_a_417_ = v___y_423_;
v_a_418_ = v___y_424_;
v_a_419_ = v___y_425_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_426_, v___y_427_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_426_, v___y_427_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey___boxed(lean_object* v_e_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(v_e_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
return v_res_452_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_reduceDT(lean_object* v_e_453_, uint8_t v_root_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_){
_start:
{
if (v_root_454_ == 0)
{
return l_Lean_Meta_DiscrTree_reduce(v_e_453_, v_a_455_, v_a_456_, v_a_457_, v_a_458_);
}
else
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(v_e_453_, v_a_455_, v_a_456_, v_a_457_, v_a_458_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT___boxed(lean_object* v_e_464_, lean_object* v_root_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
uint8_t v_root_boxed_471_; lean_object* v_res_472_; 
v_root_boxed_471_ = lean_unbox(v_root_465_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduceDT(v_e_464_, v_root_boxed_471_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
v_res_472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_472_, 0, _res.v0);
}
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(lean_object* v_n_473_, lean_object* v_todo_474_){
_start:
{
lean_object* v_zero_475_; uint8_t v_isZero_476_; 
v_zero_475_ = lean_unsigned_to_nat(0u);
v_isZero_476_ = lean_nat_dec_eq(v_n_473_, v_zero_475_);
if (v_isZero_476_ == 1)
{
lean_dec(v_n_473_);
return v_todo_474_;
}
else
{
lean_object* v_one_477_; lean_object* v_n_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v_one_477_ = lean_unsigned_to_nat(1u);
v_n_478_ = lean_nat_sub(v_n_473_, v_one_477_);
lean_dec(v_n_473_);
v___x_479_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
v___x_480_ = lean_array_push(v_todo_474_, v___x_479_);
v_n_473_ = v_n_478_;
v_todo_474_ = v___x_480_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(uint8_t v_root_482_, lean_object* v_todo_483_, lean_object* v_e_484_, uint8_t v_noIndexAtArgs_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_v_492_; lean_object* v___y_497_; lean_object* v_todo_498_; uint8_t v___x_501_; 
v___x_501_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_484_);
if (v___x_501_ == 0)
{
lean_object* v___y_502_; uint8_t v___y_503_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduceDT(v_e_484_, v_root_482_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v___x_504_; lean_object* v_k_506_; lean_object* v_nargs_507_; lean_object* v_todo_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; 
v___x_504_ = l_Lean_Expr_getAppFn(v___y_502_);
switch(lean_ptr_tag(v___x_504_))
{
case 9:
{
lean_object* v_a_523_; 
lean_dec(v___y_502_);
v_a_523_ = lean_ctor_get(v___x_504_, 0);
lean_inc_ref(v_a_523_);
lean_dec_ref_known(v___x_504_, 1);
v_v_492_ = v_a_523_;
goto v___jp_491_;
}
case 4:
{
lean_object* v_declName_524_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; 
v_declName_524_ = lean_ctor_get(v___x_504_, 0);
if (v_root_482_ == 0)
{
lean_object* v___x_532_; 
lean_inc(v___y_502_);
v___x_532_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v___y_502_);
if (lean_obj_tag(v___x_532_) == 1)
{
lean_object* v_val_533_; 
lean_dec_ref_known(v___x_504_, 2);
lean_dec(v___y_502_);
v_val_533_ = lean_ctor_get(v___x_532_, 0);
lean_inc(v_val_533_);
lean_dec_ref_known(v___x_532_, 1);
v_v_492_ = v_val_533_;
goto v___jp_491_;
}
else
{
lean_object* v___y_534_; uint8_t v___y_535_; 
lean_dec(v___x_532_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_declName_524_, v___y_502_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
v___y_534_ = _res.v0;
v___y_535_ = _res.v1;
}
if (v___y_535_ == 0)
{
uint8_t v___x_536_; 
v___x_536_ = lean_unbox(v___y_534_);
lean_dec(v___y_534_);
if (v___x_536_ == 0)
{
v___y_526_ = v_a_486_;
v___y_527_ = v_a_487_;
v___y_528_ = v_a_488_;
v___y_529_ = v_a_489_;
goto v___jp_525_;
}
else
{
lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v_tag_539_; 
lean_dec_ref_known(v___x_504_, 2);
lean_dec(v___y_502_);
v___x_537_ = lean_box(0);
v___x_538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_538_, 0, v___x_537_);
lean_ctor_set(v___x_538_, 1, v_todo_483_);
v_tag_539_ = 0;
struct lean_results_1 _res = {v___x_538_, v_tag_539_};
return _res;
}
}
else
{
uint8_t v_tag_540_; 
lean_dec_ref_known(v___x_504_, 2);
lean_dec(v___y_502_);
lean_dec_ref(v_todo_483_);
v_tag_540_ = 1;
struct lean_results_1 _res = {v___y_534_, v_tag_540_};
return _res;
}
}
}
else
{
v___y_526_ = v_a_486_;
v___y_527_ = v_a_487_;
v___y_528_ = v_a_488_;
v___y_529_ = v_a_489_;
goto v___jp_525_;
}
v___jp_525_:
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = l_Lean_Expr_getAppNumArgs(v___y_502_);
lean_inc(v___x_530_);
lean_inc(v_declName_524_);
v___x_531_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_531_, 0, v_declName_524_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
v_k_506_ = v___x_531_;
v_nargs_507_ = v___x_530_;
v_todo_508_ = v_todo_483_;
v___y_509_ = v___y_526_;
v___y_510_ = v___y_527_;
v___y_511_ = v___y_528_;
v___y_512_ = v___y_529_;
goto v___jp_505_;
}
}
case 11:
{
lean_object* v_typeName_541_; lean_object* v_idx_542_; lean_object* v_struct_543_; lean_object* v___x_544_; lean_object* v___y_546_; lean_object* v_env_550_; uint8_t v___x_551_; 
v_typeName_541_ = lean_ctor_get(v___x_504_, 0);
v_idx_542_ = lean_ctor_get(v___x_504_, 1);
v_struct_543_ = lean_ctor_get(v___x_504_, 2);
v___x_544_ = lean_st_ref_get(v_a_489_);
v_env_550_ = lean_ctor_get(v___x_544_, 0);
lean_inc_ref(v_env_550_);
lean_dec(v___x_544_);
v___x_551_ = l_Lean_isClass(v_env_550_, v_typeName_541_);
lean_dec_ref(v_env_550_);
if (v___x_551_ == 0)
{
lean_inc_ref(v_struct_543_);
v___y_546_ = v_struct_543_;
goto v___jp_545_;
}
else
{
lean_object* v___x_552_; 
lean_inc_ref(v_struct_543_);
v___x_552_ = l_Lean_Meta_DiscrTree_mkNoindexAnnotation(v_struct_543_);
v___y_546_ = v___x_552_;
goto v___jp_545_;
}
v___jp_545_:
{
lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_547_ = l_Lean_Expr_getAppNumArgs(v___y_502_);
lean_inc(v___x_547_);
lean_inc(v_idx_542_);
lean_inc(v_typeName_541_);
v___x_548_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_548_, 0, v_typeName_541_);
lean_ctor_set(v___x_548_, 1, v_idx_542_);
lean_ctor_set(v___x_548_, 2, v___x_547_);
v___x_549_ = lean_array_push(v_todo_483_, v___y_546_);
v_k_506_ = v___x_548_;
v_nargs_507_ = v___x_547_;
v_todo_508_ = v___x_549_;
v___y_509_ = v_a_486_;
v___y_510_ = v_a_487_;
v___y_511_ = v_a_488_;
v___y_512_ = v_a_489_;
goto v___jp_505_;
}
}
case 1:
{
lean_object* v_fvarId_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v_fvarId_553_ = lean_ctor_get(v___x_504_, 0);
v___x_554_ = l_Lean_Expr_getAppNumArgs(v___y_502_);
lean_inc(v___x_554_);
lean_inc(v_fvarId_553_);
v___x_555_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_555_, 0, v_fvarId_553_);
lean_ctor_set(v___x_555_, 1, v___x_554_);
v_k_506_ = v___x_555_;
v_nargs_507_ = v___x_554_;
v_todo_508_ = v_todo_483_;
v___y_509_ = v_a_486_;
v___y_510_ = v_a_487_;
v___y_511_ = v_a_488_;
v___y_512_ = v_a_489_;
goto v___jp_505_;
}
case 2:
{
lean_object* v_mvarId_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
lean_dec(v___y_502_);
v_mvarId_556_ = lean_ctor_get(v___x_504_, 0);
lean_inc(v_mvarId_556_);
lean_dec_ref_known(v___x_504_, 1);
v___x_557_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId));
v___x_558_ = l_Lean_instBEqMVarId_beq(v_mvarId_556_, v___x_557_);
if (v___x_558_ == 0)
{
lean_object* v___y_559_; uint8_t v___y_560_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_556_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
v___y_559_ = _res.v0;
v___y_560_ = _res.v1;
}
if (v___y_560_ == 0)
{
uint8_t v___x_561_; 
v___x_561_ = lean_unbox(v___y_559_);
lean_dec(v___y_559_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v_tag_564_; 
v___x_562_ = lean_box(0);
v___x_563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
lean_ctor_set(v___x_563_, 1, v_todo_483_);
v_tag_564_ = 0;
struct lean_results_1 _res = {v___x_563_, v_tag_564_};
return _res;
}
else
{
lean_object* v___x_565_; lean_object* v___x_566_; uint8_t v_tag_567_; 
v___x_565_ = lean_box(1);
v___x_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
lean_ctor_set(v___x_566_, 1, v_todo_483_);
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
}
else
{
uint8_t v_tag_568_; 
lean_dec_ref(v_todo_483_);
v_tag_568_ = 1;
struct lean_results_1 _res = {v___y_559_, v_tag_568_};
return _res;
}
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; uint8_t v_tag_571_; 
lean_dec(v_mvarId_556_);
v___x_569_ = lean_box(0);
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
lean_ctor_set(v___x_570_, 1, v_todo_483_);
v_tag_571_ = 0;
struct lean_results_1 _res = {v___x_570_, v_tag_571_};
return _res;
}
}
case 7:
{
lean_object* v_binderType_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v_tag_576_; 
lean_dec(v___y_502_);
v_binderType_572_ = lean_ctor_get(v___x_504_, 1);
lean_inc_ref(v_binderType_572_);
lean_dec_ref_known(v___x_504_, 3);
v___x_573_ = lean_box(5);
v___x_574_ = lean_array_push(v_todo_483_, v_binderType_572_);
v___x_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_573_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
default: 
{
lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v_tag_579_; 
lean_dec_ref(v___x_504_);
lean_dec(v___y_502_);
v___x_577_ = lean_box(1);
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
lean_ctor_set(v___x_578_, 1, v_todo_483_);
v_tag_579_ = 0;
struct lean_results_1 _res = {v___x_578_, v_tag_579_};
return _res;
}
}
v___jp_505_:
{
lean_object* v___y_513_; uint8_t v___y_514_; 
lean_inc(v_nargs_507_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v___x_504_, v_nargs_507_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v___y_513_ = _res.v0;
v___y_514_ = _res.v1;
}
if (v___y_514_ == 0)
{
if (v_noIndexAtArgs_485_ == 0)
{
lean_object* v_paramInfo_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___y_518_; uint8_t v___y_519_; 
v_paramInfo_515_ = lean_ctor_get(v___y_513_, 0);
lean_inc_ref(v_paramInfo_515_);
lean_dec(v___y_513_);
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = lean_nat_sub(v_nargs_507_, v___x_516_);
lean_dec(v_nargs_507_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(v_paramInfo_515_, v___x_517_, v___y_502_, v_todo_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v___y_518_ = _res.v0;
v___y_519_ = _res.v1;
}
lean_dec_ref(v_paramInfo_515_);
if (v___y_519_ == 0)
{
v___y_497_ = v_k_506_;
v_todo_498_ = v___y_518_;
goto v___jp_496_;
}
else
{
uint8_t v_tag_520_; 
lean_dec(v_k_506_);
v_tag_520_ = 1;
struct lean_results_1 _res = {v___y_518_, v_tag_520_};
return _res;
}
}
else
{
lean_object* v___x_521_; 
lean_dec(v___y_513_);
lean_dec(v___y_502_);
v___x_521_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(v_nargs_507_, v_todo_508_);
v___y_497_ = v_k_506_;
v_todo_498_ = v___x_521_;
goto v___jp_496_;
}
}
else
{
uint8_t v_tag_522_; 
lean_dec_ref(v_todo_508_);
lean_dec(v_nargs_507_);
lean_dec(v_k_506_);
lean_dec(v___y_502_);
v_tag_522_ = 1;
struct lean_results_1 _res = {v___y_513_, v_tag_522_};
return _res;
}
}
}
else
{
uint8_t v_tag_580_; 
lean_dec_ref(v_todo_483_);
v_tag_580_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_580_};
return _res;
}
}
else
{
lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v_tag_583_; 
lean_dec_ref(v_e_484_);
v___x_581_ = lean_box(0);
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v_todo_483_);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
v___jp_491_:
{
lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v_tag_495_; 
v___x_493_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_493_, 0, v_v_492_);
v___x_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_ctor_set(v___x_494_, 1, v_todo_483_);
v_tag_495_ = 0;
struct lean_results_1 _res = {v___x_494_, v_tag_495_};
return _res;
}
v___jp_496_:
{
lean_object* v___x_499_; uint8_t v_tag_500_; 
v___x_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_499_, 0, v___y_497_);
lean_ctor_set(v___x_499_, 1, v_todo_498_);
v_tag_500_ = 0;
struct lean_results_1 _res = {v___x_499_, v_tag_500_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs___boxed(lean_object* v_root_584_, lean_object* v_todo_585_, lean_object* v_e_586_, lean_object* v_noIndexAtArgs_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
uint8_t v_root_boxed_593_; uint8_t v_noIndexAtArgs_boxed_594_; lean_object* v_res_595_; 
v_root_boxed_593_ = lean_unbox(v_root_584_);
v_noIndexAtArgs_boxed_594_ = lean_unbox(v_noIndexAtArgs_587_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(v_root_boxed_593_, v_todo_585_, v_e_586_, v_noIndexAtArgs_boxed_594_, v_a_588_, v_a_589_, v_a_590_, v_a_591_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v_a_591_);
lean_dec_ref(v_a_590_);
lean_dec(v_a_589_);
lean_dec_ref(v_a_588_);
return v_res_595_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_mkPathAux(uint8_t v_root_596_, lean_object* v_todo_597_, lean_object* v_keys_598_, uint8_t v_noIndexAtArgs_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
v___x_605_ = lean_array_get_size(v_todo_597_);
v___x_606_ = lean_unsigned_to_nat(0u);
v___x_607_ = lean_nat_dec_eq(v___x_605_, v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v_e_611_; lean_object* v_todo_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
v___x_608_ = l_Lean_instInhabitedExpr;
v___x_609_ = lean_unsigned_to_nat(1u);
v___x_610_ = lean_nat_sub(v___x_605_, v___x_609_);
v_e_611_ = lean_array_get(v___x_608_, v_todo_597_, v___x_610_);
lean_dec(v___x_610_);
v_todo_612_ = lean_array_pop(v_todo_597_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(v_root_596_, v_todo_612_, v_e_611_, v_noIndexAtArgs_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_object* v_fst_615_; lean_object* v_snd_616_; lean_object* v___x_617_; 
v_fst_615_ = lean_ctor_get(v___y_613_, 0);
lean_inc(v_fst_615_);
v_snd_616_ = lean_ctor_get(v___y_613_, 1);
lean_inc(v_snd_616_);
lean_dec(v___y_613_);
v___x_617_ = lean_array_push(v_keys_598_, v_fst_615_);
v_root_596_ = v___x_607_;
v_todo_597_ = v_snd_616_;
v_keys_598_ = v___x_617_;
goto _start;
}
else
{
uint8_t v_tag_620_; 
lean_dec_ref(v_keys_598_);
v_tag_620_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_620_};
return _res;
}
}
else
{
uint8_t v_tag_621_; 
lean_dec_ref(v_todo_597_);
v_tag_621_ = 0;
struct lean_results_1 _res = {v_keys_598_, v_tag_621_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux___boxed(lean_object* v_root_622_, lean_object* v_todo_623_, lean_object* v_keys_624_, lean_object* v_noIndexAtArgs_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_){
_start:
{
uint8_t v_root_boxed_631_; uint8_t v_noIndexAtArgs_boxed_632_; lean_object* v_res_633_; 
v_root_boxed_631_ = lean_unbox(v_root_622_);
v_noIndexAtArgs_boxed_632_ = lean_unbox(v_noIndexAtArgs_625_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_mkPathAux(v_root_boxed_631_, v_todo_623_, v_keys_624_, v_noIndexAtArgs_boxed_632_, v_a_626_, v_a_627_, v_a_628_, v_a_629_);
v_res_633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_633_, 0, _res.v0);
}
lean_dec(v_a_629_);
lean_dec_ref(v_a_628_);
lean_dec(v_a_627_);
lean_dec_ref(v_a_626_);
return v_res_633_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity(void){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = lean_unsigned_to_nat(8u);
return v___x_634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_mkPath(lean_object* v_e_635_, uint8_t v_noIndexAtArgs_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v___y_643_; lean_object* v___x_648_; uint8_t v_transparency_649_; lean_object* v___x_650_; lean_object* v_todo_651_; uint8_t v___x_652_; lean_object* v___x_653_; uint8_t v___x_654_; uint8_t v___x_655_; 
v___x_648_ = l_Lean_Meta_Context_config(v_a_637_);
v_transparency_649_ = lean_ctor_get_uint8(v___x_648_, 9);
lean_dec_ref(v___x_648_);
v___x_650_ = lean_unsigned_to_nat(8u);
v_todo_651_ = lean_mk_empty_array_with_capacity(v___x_650_);
v___x_652_ = 1;
lean_inc_ref(v_todo_651_);
v___x_653_ = lean_array_push(v_todo_651_, v_e_635_);
v___x_654_ = 2;
v___x_655_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_649_, v___x_654_);
if (v___x_655_ == 0)
{
lean_object* v_keyedConfig_656_; uint8_t v_trackZetaDelta_657_; lean_object* v_zetaDeltaSet_658_; lean_object* v_lctx_659_; lean_object* v_localInstances_660_; lean_object* v_defEqCtx_x3f_661_; lean_object* v_synthPendingDepth_662_; lean_object* v_customCanUnfoldPredicate_x3f_663_; uint8_t v_univApprox_664_; uint8_t v_inTypeClassResolution_665_; uint8_t v_cacheInferType_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v_keyedConfig_656_ = lean_ctor_get(v_a_637_, 0);
v_trackZetaDelta_657_ = lean_ctor_get_uint8(v_a_637_, sizeof(void*)*7);
v_zetaDeltaSet_658_ = lean_ctor_get(v_a_637_, 1);
v_lctx_659_ = lean_ctor_get(v_a_637_, 2);
v_localInstances_660_ = lean_ctor_get(v_a_637_, 3);
v_defEqCtx_x3f_661_ = lean_ctor_get(v_a_637_, 4);
v_synthPendingDepth_662_ = lean_ctor_get(v_a_637_, 5);
v_customCanUnfoldPredicate_x3f_663_ = lean_ctor_get(v_a_637_, 6);
v_univApprox_664_ = lean_ctor_get_uint8(v_a_637_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_665_ = lean_ctor_get_uint8(v_a_637_, sizeof(void*)*7 + 2);
v_cacheInferType_666_ = lean_ctor_get_uint8(v_a_637_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_656_);
v___x_667_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_654_, v_keyedConfig_656_);
lean_inc(v_customCanUnfoldPredicate_x3f_663_);
lean_inc(v_synthPendingDepth_662_);
lean_inc(v_defEqCtx_x3f_661_);
lean_inc_ref(v_localInstances_660_);
lean_inc_ref(v_lctx_659_);
lean_inc(v_zetaDeltaSet_658_);
v___x_668_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_668_, 0, v___x_667_);
lean_ctor_set(v___x_668_, 1, v_zetaDeltaSet_658_);
lean_ctor_set(v___x_668_, 2, v_lctx_659_);
lean_ctor_set(v___x_668_, 3, v_localInstances_660_);
lean_ctor_set(v___x_668_, 4, v_defEqCtx_x3f_661_);
lean_ctor_set(v___x_668_, 5, v_synthPendingDepth_662_);
lean_ctor_set(v___x_668_, 6, v_customCanUnfoldPredicate_x3f_663_);
lean_ctor_set_uint8(v___x_668_, sizeof(void*)*7, v_trackZetaDelta_657_);
lean_ctor_set_uint8(v___x_668_, sizeof(void*)*7 + 1, v_univApprox_664_);
lean_ctor_set_uint8(v___x_668_, sizeof(void*)*7 + 2, v_inTypeClassResolution_665_);
lean_ctor_set_uint8(v___x_668_, sizeof(void*)*7 + 3, v_cacheInferType_666_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_mkPathAux(v___x_652_, v___x_653_, v_todo_651_, v_noIndexAtArgs_636_, v___x_668_, v_a_638_, v_a_639_, v_a_640_);
v___x_669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_669_, 0, _res.v0);
}
lean_dec_ref_known(v___x_668_, 7);
v___y_643_ = v___x_669_;
goto v___jp_642_;
}
else
{
lean_object* v___x_670_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_mkPathAux(v___x_652_, v___x_653_, v_todo_651_, v_noIndexAtArgs_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___x_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_670_, 0, _res.v0);
}
v___y_643_ = v___x_670_;
goto v___jp_642_;
}
v___jp_642_:
{
if (lean_ptr_tag(v___y_643_) == 0)
{
lean_object* v_a_644_; uint8_t v_tag_645_; 
v_a_644_ = lean_ctor_get(v___y_643_, 0);
lean_inc(v_a_644_);
lean_dec_ref_known(v___y_643_, 1);
v_tag_645_ = 0;
struct lean_results_1 _res = {v_a_644_, v_tag_645_};
return _res;
}
else
{
lean_object* v_a_646_; uint8_t v_tag_647_; 
v_a_646_ = lean_ctor_get(v___y_643_, 0);
lean_inc(v_a_646_);
lean_dec_ref_known(v___y_643_, 1);
v_tag_647_ = 1;
struct lean_results_1 _res = {v_a_646_, v_tag_647_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath___boxed(lean_object* v_e_671_, lean_object* v_noIndexAtArgs_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_678_; lean_object* v_res_679_; 
v_noIndexAtArgs_boxed_678_ = lean_unbox(v_noIndexAtArgs_672_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_mkPath(v_e_671_, v_noIndexAtArgs_boxed_678_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
lean_dec(v_a_674_);
lean_dec_ref(v_a_673_);
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insert___redArg(lean_object* v_inst_680_, lean_object* v_d_681_, lean_object* v_e_682_, lean_object* v_v_683_, uint8_t v_noIndexAtArgs_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_){
_start:
{
lean_object* v___y_690_; uint8_t v___y_691_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_mkPath(v_e_682_, v_noIndexAtArgs_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
lean_object* v___x_692_; uint8_t v_tag_693_; 
v___x_692_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_680_, v_d_681_, v___y_690_, v_v_683_);
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
else
{
uint8_t v_tag_694_; 
lean_dec(v_v_683_);
lean_dec_ref(v_d_681_);
lean_dec_ref(v_inst_680_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_694_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg___boxed(lean_object* v_inst_695_, lean_object* v_d_696_, lean_object* v_e_697_, lean_object* v_v_698_, lean_object* v_noIndexAtArgs_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_705_; lean_object* v_res_706_; 
v_noIndexAtArgs_boxed_705_ = lean_unbox(v_noIndexAtArgs_699_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_insert___redArg(v_inst_695_, v_d_696_, v_e_697_, v_v_698_, v_noIndexAtArgs_boxed_705_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v_res_706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_706_, 0, _res.v0);
}
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
lean_dec(v_a_701_);
lean_dec_ref(v_a_700_);
return v_res_706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insert(lean_object* v_00_u03b1_707_, lean_object* v_inst_708_, lean_object* v_d_709_, lean_object* v_e_710_, lean_object* v_v_711_, uint8_t v_noIndexAtArgs_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
return l_Lean_Meta_DiscrTree_insert___redArg(v_inst_708_, v_d_709_, v_e_710_, v_v_711_, v_noIndexAtArgs_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___boxed(lean_object* v_00_u03b1_720_, lean_object* v_inst_721_, lean_object* v_d_722_, lean_object* v_e_723_, lean_object* v_v_724_, lean_object* v_noIndexAtArgs_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_731_; lean_object* v_res_732_; 
v_noIndexAtArgs_boxed_731_ = lean_unbox(v_noIndexAtArgs_725_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_insert(v_00_u03b1_720_, v_inst_721_, v_d_722_, v_e_723_, v_v_724_, v_noIndexAtArgs_boxed_731_, v_a_726_, v_a_727_, v_a_728_, v_a_729_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
return v_res_732_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_748_ = lean_array_get_size(v___x_747_);
return v___x_748_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7(void){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_755_ = lean_array_get_size(v___x_754_);
return v___x_755_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(lean_object* v_inst_756_, lean_object* v_d_757_, lean_object* v_e_758_, lean_object* v_v_759_, uint8_t v_noIndexAtArgs_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
lean_object* v___y_766_; uint8_t v___y_767_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_mkPath(v_e_758_, v_noIndexAtArgs_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
if (v___y_767_ == 0)
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_779_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_780_ = lean_array_get_size(v___y_766_);
v___x_781_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7);
v___x_782_ = lean_nat_dec_eq(v___x_780_, v___x_781_);
if (v___x_782_ == 0)
{
goto v___jp_771_;
}
else
{
lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_783_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_784_ = l_Array_isEqvAux___redArg(v___y_766_, v___x_779_, v___x_783_, v___x_780_);
if (v___x_784_ == 0)
{
goto v___jp_771_;
}
else
{
uint8_t v_tag_785_; 
lean_dec(v___y_766_);
lean_dec(v_v_759_);
lean_dec_ref(v_inst_756_);
v_tag_785_ = 0;
struct lean_results_1 _res = {v_d_757_, v_tag_785_};
return _res;
}
}
v___jp_768_:
{
lean_object* v___x_769_; uint8_t v_tag_770_; 
v___x_769_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_756_, v_d_757_, v___y_766_, v_v_759_);
v_tag_770_ = 0;
struct lean_results_1 _res = {v___x_769_, v_tag_770_};
return _res;
}
v___jp_771_:
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_772_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_773_ = lean_array_get_size(v___y_766_);
v___x_774_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4);
v___x_775_ = lean_nat_dec_eq(v___x_773_, v___x_774_);
if (v___x_775_ == 0)
{
goto v___jp_768_;
}
else
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_777_ = l_Array_isEqvAux___redArg(v___y_766_, v___x_772_, v___x_776_, v___x_773_);
if (v___x_777_ == 0)
{
goto v___jp_768_;
}
else
{
uint8_t v_tag_778_; 
lean_dec(v___y_766_);
lean_dec(v_v_759_);
lean_dec_ref(v_inst_756_);
v_tag_778_ = 0;
struct lean_results_1 _res = {v_d_757_, v_tag_778_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_786_; 
lean_dec(v_v_759_);
lean_dec_ref(v_d_757_);
lean_dec_ref(v_inst_756_);
v_tag_786_ = 1;
struct lean_results_1 _res = {v___y_766_, v_tag_786_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___boxed(lean_object* v_inst_787_, lean_object* v_d_788_, lean_object* v_e_789_, lean_object* v_v_790_, lean_object* v_noIndexAtArgs_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_797_; lean_object* v_res_798_; 
v_noIndexAtArgs_boxed_797_ = lean_unbox(v_noIndexAtArgs_791_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_787_, v_d_788_, v_e_789_, v_v_790_, v_noIndexAtArgs_boxed_797_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v_res_798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_798_, 0, _res.v0);
}
lean_dec(v_a_795_);
lean_dec_ref(v_a_794_);
lean_dec(v_a_793_);
lean_dec_ref(v_a_792_);
return v_res_798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_insertIfSpecific(lean_object* v_00_u03b1_799_, lean_object* v_inst_800_, lean_object* v_d_801_, lean_object* v_e_802_, lean_object* v_v_803_, uint8_t v_noIndexAtArgs_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
return l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_800_, v_d_801_, v_e_802_, v_v_803_, v_noIndexAtArgs_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___boxed(lean_object* v_00_u03b1_812_, lean_object* v_inst_813_, lean_object* v_d_814_, lean_object* v_e_815_, lean_object* v_v_816_, lean_object* v_noIndexAtArgs_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_823_; lean_object* v_res_824_; 
v_noIndexAtArgs_boxed_823_ = lean_unbox(v_noIndexAtArgs_817_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_insertIfSpecific(v_00_u03b1_812_, v_inst_813_, v_d_814_, v_e_815_, v_v_816_, v_noIndexAtArgs_boxed_823_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
v_res_824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_824_, 0, _res.v0);
}
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
return v_res_824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object* v_declName_825_, lean_object* v___y_826_){
_start:
{
lean_object* v___x_828_; lean_object* v_env_829_; uint8_t v___x_830_; uint8_t v_tag_831_; lean_object* v___x_832_; 
v___x_828_ = lean_st_ref_get(v___y_826_);
v_env_829_ = lean_ctor_get(v___x_828_, 0);
lean_inc_ref(v_env_829_);
lean_dec(v___x_828_);
v___x_830_ = l_Lean_isRecCore(v_env_829_, v_declName_825_);
lean_dec_ref(v_env_829_);
v_tag_831_ = 0;
v___x_832_ = lean_box(v___x_830_);
struct lean_results_1 _res = {v___x_832_, v_tag_831_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object* v_declName_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v_res_836_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_833_, v___y_834_);
v_res_836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_836_, 0, _res.v0);
}
lean_dec(v___y_834_);
lean_dec(v_declName_833_);
return v_res_836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object* v_declName_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
return l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_837_, v___y_841_);
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object* v_declName_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_){
_start:
{
lean_object* v_res_851_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(v_declName_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_);
v_res_851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_851_, 0, _res.v0);
}
lean_dec(v___y_849_);
lean_dec_ref(v___y_848_);
lean_dec(v___y_847_);
lean_dec_ref(v___y_846_);
lean_dec(v_declName_845_);
return v_res_851_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object* v_a_852_, lean_object* v_b_853_){
_start:
{
lean_object* v_array_855_; lean_object* v_start_856_; lean_object* v_stop_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_877_; 
v_array_855_ = lean_ctor_get(v_a_852_, 0);
v_start_856_ = lean_ctor_get(v_a_852_, 1);
v_stop_857_ = lean_ctor_get(v_a_852_, 2);
v_isSharedCheck_877_ = !lean_is_exclusive(v_a_852_);
if (v_isSharedCheck_877_ == 0)
{
v___x_859_ = v_a_852_;
v_isShared_860_ = v_isSharedCheck_877_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_stop_857_);
lean_inc(v_start_856_);
lean_inc(v_array_855_);
lean_dec(v_a_852_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_877_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
uint8_t v___x_861_; 
v___x_861_ = lean_nat_dec_lt(v_start_856_, v_stop_857_);
if (v___x_861_ == 0)
{
uint8_t v_tag_862_; 
lean_del_object(v___x_859_);
lean_dec(v_stop_857_);
lean_dec(v_start_856_);
lean_dec_ref(v_array_855_);
v_tag_862_ = 0;
struct lean_results_1 _res = {v_b_853_, v_tag_862_};
return _res;
}
else
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_863_ = lean_box(0);
v___x_864_ = lean_unsigned_to_nat(1u);
v___x_865_ = lean_nat_add(v_start_856_, v___x_864_);
lean_inc_ref(v_array_855_);
if (v_isShared_860_ == 0)
{
lean_ctor_set(v___x_859_, 1, v___x_865_);
v___x_867_ = v___x_859_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_array_855_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___x_865_);
lean_ctor_set(v_reuseFailAlloc_876_, 2, v_stop_857_);
v___x_867_ = v_reuseFailAlloc_876_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
lean_object* v___x_868_; uint8_t v___x_869_; 
v___x_868_ = lean_array_fget(v_array_855_, v_start_856_);
lean_dec(v_start_856_);
lean_dec_ref(v_array_855_);
v___x_869_ = l_Lean_Expr_hasExprMVar(v___x_868_);
lean_dec(v___x_868_);
if (v___x_869_ == 0)
{
v_a_852_ = v___x_867_;
v_b_853_ = v___x_863_;
goto _start;
}
else
{
lean_object* v___y_872_; uint8_t v___y_873_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwIsDefEqStuck___redArg();
v___y_872_ = _res.v0;
v___y_873_ = _res.v1;
}
if (v___y_873_ == 0)
{
lean_dec(v___y_872_);
v_a_852_ = v___x_867_;
v_b_853_ = v___x_863_;
goto _start;
}
else
{
lean_dec_ref(v___x_867_);
struct lean_results_1 _res = {v___y_872_, v___y_873_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object* v_a_878_, lean_object* v_b_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_a_878_, v_b_879_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
return v_res_881_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_882_, lean_object* v___y_883_){
_start:
{
lean_object* v___x_885_; lean_object* v_env_886_; uint8_t v___x_887_; uint8_t v_tag_888_; lean_object* v___x_889_; 
v___x_885_ = lean_st_ref_get(v___y_883_);
v_env_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc_ref(v_env_886_);
lean_dec(v___x_885_);
v___x_887_ = l_Lean_getReducibilityStatusCore(v_env_886_, v_declName_882_);
lean_dec_ref(v_env_886_);
v_tag_888_ = 0;
v___x_889_ = lean_box(v___x_887_);
struct lean_results_1 _res = {v___x_889_, v_tag_888_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
lean_object* v_res_893_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_890_, v___y_891_);
v_res_893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_893_, 0, _res.v0);
}
lean_dec(v___y_891_);
return v_res_893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(lean_object* v_declName_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
lean_object* v___y_900_; uint8_t v___y_901_; uint8_t v___x_902_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_894_, v___y_898_);
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
v___x_902_ = lean_unbox(v___y_900_);
lean_dec(v___y_900_);
if (v___x_902_ == 0)
{
uint8_t v___x_903_; uint8_t v_tag_904_; lean_object* v___x_905_; 
v___x_903_ = 1;
v_tag_904_ = 0;
v___x_905_ = lean_box(v___x_903_);
struct lean_results_1 _res = {v___x_905_, v_tag_904_};
return _res;
}
else
{
uint8_t v___x_906_; uint8_t v_tag_907_; lean_object* v___x_908_; 
v___x_906_ = 0;
v_tag_907_ = 0;
v___x_908_ = lean_box(v___x_906_);
struct lean_results_1 _res = {v___x_908_, v_tag_907_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0___boxed(lean_object* v_declName_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object* v_e_924_, uint8_t v_isMatch_925_, uint8_t v_root_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_){
_start:
{
lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_949_; uint8_t v___y_950_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduceDT(v_e_924_, v_root_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v___y_952_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_976_; lean_object* v___y_977_; lean_object* v___y_978_; lean_object* v___y_979_; 
if (v_root_926_ == 0)
{
lean_object* v___x_1054_; 
lean_inc(v___y_949_);
v___x_1054_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v___y_949_);
if (lean_obj_tag(v___x_1054_) == 1)
{
lean_object* v_val_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1065_; 
lean_dec(v___y_949_);
v_val_1055_ = lean_ctor_get(v___x_1054_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_1054_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1057_ = v___x_1054_;
v_isShared_1058_ = v_isSharedCheck_1065_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_val_1055_);
lean_dec(v___x_1054_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1065_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
lean_ctor_set_tag(v___x_1057_, 2);
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_val_1055_);
v___x_1060_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; uint8_t v_tag_1063_; 
v___x_1061_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1060_);
lean_ctor_set(v___x_1062_, 1, v___x_1061_);
v_tag_1063_ = 0;
struct lean_results_1 _res = {v___x_1062_, v_tag_1063_};
return _res;
}
}
}
else
{
lean_dec(v___x_1054_);
v___y_976_ = v_a_927_;
v___y_977_ = v_a_928_;
v___y_978_ = v_a_929_;
v___y_979_ = v_a_930_;
goto v___jp_975_;
}
}
else
{
v___y_976_ = v_a_927_;
v___y_977_ = v_a_928_;
v___y_978_ = v_a_929_;
v___y_979_ = v_a_930_;
goto v___jp_975_;
}
v___jp_951_:
{
lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_953_ = l_Lean_Expr_getAppNumArgs(v___y_949_);
lean_inc(v___x_953_);
v___x_954_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_954_, 0, v___y_952_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
v___x_955_ = l_Lean_Expr_isApp(v___y_949_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; 
lean_dec(v___x_953_);
lean_dec(v___y_949_);
v___x_956_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_933_ = v___x_954_;
v___y_934_ = v___x_956_;
goto v___jp_932_;
}
else
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = lean_mk_empty_array_with_capacity(v___x_953_);
lean_dec(v___x_953_);
v___x_958_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_949_, v___x_957_);
lean_dec(v___y_949_);
v___y_933_ = v___x_954_;
v___y_934_ = v___x_958_;
goto v___jp_932_;
}
}
v___jp_959_:
{
lean_object* v_numDiscrs_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___y_972_; uint8_t v___y_973_; 
v_numDiscrs_967_ = lean_ctor_get(v___y_965_, 1);
lean_inc(v_numDiscrs_967_);
v___x_968_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_965_);
lean_dec_ref(v___y_965_);
v___x_969_ = lean_nat_add(v___x_968_, v_numDiscrs_967_);
lean_dec(v_numDiscrs_967_);
v___x_970_ = l_Array_toSubarray___redArg(v___y_966_, v___x_968_, v___x_969_);
v___x_971_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v___x_970_, v___x_971_);
v___y_972_ = _res.v0;
v___y_973_ = _res.v1;
}
if (v___y_973_ == 0)
{
lean_dec(v___y_972_);
v___y_952_ = v___y_964_;
goto v___jp_951_;
}
else
{
uint8_t v_tag_974_; 
lean_dec(v___y_964_);
lean_dec(v___y_949_);
v_tag_974_ = 1;
struct lean_results_1 _res = {v___y_972_, v_tag_974_};
return _res;
}
}
v___jp_975_:
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_Expr_getAppFn(v___y_949_);
switch(lean_ptr_tag(v___x_980_))
{
case 9:
{
lean_object* v_a_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; uint8_t v_tag_985_; 
lean_dec(v___y_949_);
v_a_981_ = lean_ctor_get(v___x_980_, 0);
lean_inc_ref(v_a_981_);
lean_dec_ref_known(v___x_980_, 1);
v___x_982_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_982_, 0, v_a_981_);
v___x_983_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_982_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
case 4:
{
lean_object* v_declName_986_; lean_object* v___x_987_; uint8_t v_isDefEqStuckEx_988_; 
v_declName_986_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_declName_986_);
lean_dec_ref_known(v___x_980_, 2);
v___x_987_ = l_Lean_Meta_Context_config(v___y_976_);
v_isDefEqStuckEx_988_ = lean_ctor_get_uint8(v___x_987_, 4);
lean_dec_ref(v___x_987_);
if (v_isDefEqStuckEx_988_ == 0)
{
v___y_952_ = v_declName_986_;
goto v___jp_951_;
}
else
{
uint8_t v___x_989_; 
v___x_989_ = l_Lean_Expr_hasExprMVar(v___y_949_);
if (v___x_989_ == 0)
{
v___y_952_ = v_declName_986_;
goto v___jp_951_;
}
else
{
lean_object* v___y_990_; uint8_t v___y_991_; 
lean_inc(v_declName_986_);
{
struct lean_results_1 _res = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_986_, v___y_976_, v___y_977_, v___y_978_, v___y_979_);
v___y_990_ = _res.v0;
v___y_991_ = _res.v1;
}
if (v___y_991_ == 0)
{
uint8_t v___x_992_; 
v___x_992_ = lean_unbox(v___y_990_);
lean_dec(v___y_990_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; lean_object* v_env_994_; lean_object* v___x_995_; 
v___x_993_ = lean_st_ref_get(v___y_979_);
v_env_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc_ref(v_env_994_);
lean_dec(v___x_993_);
v___x_995_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_994_, v___y_949_);
lean_dec_ref(v_env_994_);
if (lean_obj_tag(v___x_995_) == 1)
{
lean_object* v_val_996_; uint8_t v___x_997_; 
v_val_996_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_val_996_);
lean_dec_ref_known(v___x_995_, 1);
v___x_997_ = l_Lean_Expr_isApp(v___y_949_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; 
v___x_998_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_960_ = v___y_978_;
v___y_961_ = v___y_976_;
v___y_962_ = v___y_977_;
v___y_963_ = v___y_979_;
v___y_964_ = v_declName_986_;
v___y_965_ = v_val_996_;
v___y_966_ = v___x_998_;
goto v___jp_959_;
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = l_Lean_Expr_getAppNumArgs(v___y_949_);
v___x_1000_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_999_, v___y_949_);
lean_dec(v___x_999_);
v___y_960_ = v___y_978_;
v___y_961_ = v___y_976_;
v___y_962_ = v___y_977_;
v___y_963_ = v___y_979_;
v___y_964_ = v_declName_986_;
v___y_965_ = v_val_996_;
v___y_966_ = v___x_1000_;
goto v___jp_959_;
}
}
else
{
lean_object* v___y_1001_; uint8_t v___y_1002_; uint8_t v___x_1003_; 
lean_dec(v___x_995_);
{
struct lean_results_1 _res = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_986_, v___y_979_);
v___y_1001_ = _res.v0;
v___y_1002_ = _res.v1;
}
v___x_1003_ = lean_unbox(v___y_1001_);
lean_dec(v___y_1001_);
if (v___x_1003_ == 0)
{
v___y_952_ = v_declName_986_;
goto v___jp_951_;
}
else
{
lean_object* v___y_1004_; uint8_t v___y_1005_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwIsDefEqStuck___redArg();
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
if (v___y_1005_ == 0)
{
lean_dec(v___y_1004_);
v___y_952_ = v_declName_986_;
goto v___jp_951_;
}
else
{
uint8_t v_tag_1006_; 
lean_dec(v_declName_986_);
lean_dec(v___y_949_);
v_tag_1006_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1006_};
return _res;
}
}
}
}
else
{
lean_object* v___y_1007_; uint8_t v___y_1008_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwIsDefEqStuck___redArg();
v___y_1007_ = _res.v0;
v___y_1008_ = _res.v1;
}
if (v___y_1008_ == 0)
{
lean_dec(v___y_1007_);
v___y_952_ = v_declName_986_;
goto v___jp_951_;
}
else
{
uint8_t v_tag_1009_; 
lean_dec(v_declName_986_);
lean_dec(v___y_949_);
v_tag_1009_ = 1;
struct lean_results_1 _res = {v___y_1007_, v_tag_1009_};
return _res;
}
}
}
else
{
uint8_t v_tag_1010_; 
lean_dec(v_declName_986_);
lean_dec(v___y_949_);
v_tag_1010_ = 1;
struct lean_results_1 _res = {v___y_990_, v_tag_1010_};
return _res;
}
}
}
}
case 1:
{
lean_object* v_fvarId_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v_fvarId_1011_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_fvarId_1011_);
lean_dec_ref_known(v___x_980_, 1);
v___x_1012_ = l_Lean_Expr_getAppNumArgs(v___y_949_);
lean_inc(v___x_1012_);
v___x_1013_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1013_, 0, v_fvarId_1011_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
v___x_1014_ = l_Lean_Expr_isApp(v___y_949_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; 
lean_dec(v___x_1012_);
lean_dec(v___y_949_);
v___x_1015_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_938_ = v___x_1013_;
v___y_939_ = v___x_1015_;
goto v___jp_937_;
}
else
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = lean_mk_empty_array_with_capacity(v___x_1012_);
lean_dec(v___x_1012_);
v___x_1017_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_949_, v___x_1016_);
lean_dec(v___y_949_);
v___y_938_ = v___x_1013_;
v___y_939_ = v___x_1017_;
goto v___jp_937_;
}
}
case 2:
{
lean_dec(v___y_949_);
if (v_isMatch_925_ == 0)
{
lean_object* v_mvarId_1018_; lean_object* v___x_1019_; uint8_t v_isDefEqStuckEx_1020_; 
v_mvarId_1018_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_mvarId_1018_);
lean_dec_ref_known(v___x_980_, 1);
v___x_1019_ = l_Lean_Meta_Context_config(v___y_976_);
v_isDefEqStuckEx_1020_ = lean_ctor_get_uint8(v___x_1019_, 4);
lean_dec_ref(v___x_1019_);
if (v_isDefEqStuckEx_1020_ == 0)
{
lean_object* v___y_1021_; uint8_t v___y_1022_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1018_, v___y_976_, v___y_977_, v___y_978_, v___y_979_);
v___y_1021_ = _res.v0;
v___y_1022_ = _res.v1;
}
if (v___y_1022_ == 0)
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_unbox(v___y_1021_);
lean_dec(v___y_1021_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; uint8_t v_tag_1025_; 
v___x_1024_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___x_1024_, v_tag_1025_};
return _res;
}
else
{
lean_object* v___x_1026_; uint8_t v_tag_1027_; 
v___x_1026_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
v_tag_1027_ = 0;
struct lean_results_1 _res = {v___x_1026_, v_tag_1027_};
return _res;
}
}
else
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1021_, v_tag_1028_};
return _res;
}
}
else
{
lean_object* v___x_1029_; uint8_t v_tag_1030_; 
lean_dec(v_mvarId_1018_);
v___x_1029_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
v_tag_1030_ = 0;
struct lean_results_1 _res = {v___x_1029_, v_tag_1030_};
return _res;
}
}
else
{
lean_object* v___x_1031_; uint8_t v_tag_1032_; 
lean_dec_ref_known(v___x_980_, 1);
v___x_1031_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
v_tag_1032_ = 0;
struct lean_results_1 _res = {v___x_1031_, v_tag_1032_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1033_; lean_object* v_idx_1034_; lean_object* v_struct_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; uint8_t v___x_1041_; 
v_typeName_1033_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_typeName_1033_);
v_idx_1034_ = lean_ctor_get(v___x_980_, 1);
lean_inc(v_idx_1034_);
v_struct_1035_ = lean_ctor_get(v___x_980_, 2);
lean_inc_ref(v_struct_1035_);
lean_dec_ref_known(v___x_980_, 3);
v___x_1036_ = l_Lean_Expr_getAppNumArgs(v___y_949_);
lean_inc(v___x_1036_);
v___x_1037_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1037_, 0, v_typeName_1033_);
lean_ctor_set(v___x_1037_, 1, v_idx_1034_);
lean_ctor_set(v___x_1037_, 2, v___x_1036_);
v___x_1038_ = lean_unsigned_to_nat(1u);
v___x_1039_ = lean_mk_empty_array_with_capacity(v___x_1038_);
v___x_1040_ = lean_array_push(v___x_1039_, v_struct_1035_);
v___x_1041_ = l_Lean_Expr_isApp(v___y_949_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; 
lean_dec(v___x_1036_);
lean_dec(v___y_949_);
v___x_1042_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_943_ = v___x_1037_;
v___y_944_ = v___x_1040_;
v___y_945_ = v___x_1042_;
goto v___jp_942_;
}
else
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_mk_empty_array_with_capacity(v___x_1036_);
lean_dec(v___x_1036_);
v___x_1044_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_949_, v___x_1043_);
lean_dec(v___y_949_);
v___y_943_ = v___x_1037_;
v___y_944_ = v___x_1040_;
v___y_945_ = v___x_1044_;
goto v___jp_942_;
}
}
case 7:
{
lean_object* v_binderType_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v_tag_1051_; 
lean_dec(v___y_949_);
v_binderType_1045_ = lean_ctor_get(v___x_980_, 1);
lean_inc_ref(v_binderType_1045_);
lean_dec_ref_known(v___x_980_, 3);
v___x_1046_ = lean_box(5);
v___x_1047_ = lean_unsigned_to_nat(1u);
v___x_1048_ = lean_mk_empty_array_with_capacity(v___x_1047_);
v___x_1049_ = lean_array_push(v___x_1048_, v_binderType_1045_);
v___x_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1046_);
lean_ctor_set(v___x_1050_, 1, v___x_1049_);
v_tag_1051_ = 0;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
default: 
{
lean_object* v___x_1052_; uint8_t v_tag_1053_; 
lean_dec_ref(v___x_980_);
lean_dec(v___y_949_);
v___x_1052_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
v_tag_1053_ = 0;
struct lean_results_1 _res = {v___x_1052_, v_tag_1053_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1066_; 
v_tag_1066_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_1066_};
return _res;
}
v___jp_932_:
{
lean_object* v___x_935_; uint8_t v_tag_936_; 
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v___y_933_);
lean_ctor_set(v___x_935_, 1, v___y_934_);
v_tag_936_ = 0;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
v___jp_937_:
{
lean_object* v___x_940_; uint8_t v_tag_941_; 
v___x_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_940_, 0, v___y_938_);
lean_ctor_set(v___x_940_, 1, v___y_939_);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
v___jp_942_:
{
lean_object* v___x_946_; lean_object* v___x_947_; uint8_t v_tag_948_; 
v___x_946_ = l_Array_append___redArg(v___y_944_, v___y_945_);
lean_dec_ref(v___y_945_);
v___x_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_947_, 0, v___y_943_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
v_tag_948_ = 0;
struct lean_results_1 _res = {v___x_947_, v_tag_948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object* v_e_1067_, lean_object* v_isMatch_1068_, lean_object* v_root_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
uint8_t v_isMatch_boxed_1075_; uint8_t v_root_boxed_1076_; lean_object* v_res_1077_; 
v_isMatch_boxed_1075_ = lean_unbox(v_isMatch_1068_);
v_root_boxed_1076_ = lean_unbox(v_root_1069_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1067_, v_isMatch_boxed_1075_, v_root_boxed_1076_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
v_res_1077_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1077_, 0, _res.v0);
}
lean_dec(v_a_1073_);
lean_dec_ref(v_a_1072_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
return v_res_1077_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
return l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1078_, v___y_1082_);
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_){
_start:
{
lean_object* v_res_1092_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(v_declName_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v_res_1092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1092_, 0, _res.v0);
}
lean_dec(v___y_1090_);
lean_dec_ref(v___y_1089_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
return v_res_1092_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object* v_inst_1093_, lean_object* v_R_1094_, lean_object* v_a_1095_, lean_object* v_b_1096_, lean_object* v_c_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_a_1095_, v_b_1096_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object* v_inst_1105_, lean_object* v_R_1106_, lean_object* v_a_1107_, lean_object* v_b_1108_, lean_object* v_c_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v_res_1115_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(v_inst_1105_, v_R_1106_, v_a_1107_, v_b_1108_, v_c_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
v_res_1115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1115_, 0, _res.v0);
}
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
return v_res_1115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(lean_object* v_e_1116_, uint8_t v_root_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
uint8_t v___x_1123_; 
v___x_1123_ = 1;
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1116_, v___x_1123_, v_root_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs___boxed(lean_object* v_e_1126_, lean_object* v_root_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
uint8_t v_root_boxed_1133_; lean_object* v_res_1134_; 
v_root_boxed_1133_ = lean_unbox(v_root_1127_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(v_e_1126_, v_root_boxed_1133_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v_res_1134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1134_, 0, _res.v0);
}
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
return v_res_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(lean_object* v_e_1135_, uint8_t v_root_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_){
_start:
{
uint8_t v___x_1142_; 
v___x_1142_ = 0;
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1135_, v___x_1142_, v_root_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs___boxed(lean_object* v_e_1145_, lean_object* v_root_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_){
_start:
{
uint8_t v_root_boxed_1152_; lean_object* v_res_1153_; 
v_root_boxed_1152_ = lean_unbox(v_root_1146_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(v_e_1145_, v_root_boxed_1152_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v_a_1150_);
lean_dec_ref(v_a_1149_);
lean_dec(v_a_1148_);
lean_dec_ref(v_a_1147_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1154_, lean_object* v_vals_1155_, lean_object* v_k_1156_, lean_object* v_miss_1157_, size_t v_i_1158_){
_start:
{
size_t v___x_1159_; uint8_t v___x_1160_; 
v___x_1159_ = lean_array_size(v_keys_1154_);
v___x_1160_ = lean_usize_dec_lt(v_i_1158_, v___x_1159_);
if (v___x_1160_ == 0)
{
lean_inc(v_miss_1157_);
return v_miss_1157_;
}
else
{
lean_object* v_key_1161_; uint8_t v___x_1162_; 
v_key_1161_ = lean_array_uget_borrowed(v_keys_1154_, v_i_1158_);
v___x_1162_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_1156_, v_key_1161_);
if (v___x_1162_ == 0)
{
size_t v___x_1163_; size_t v___x_1164_; 
v___x_1163_ = ((size_t)1ULL);
v___x_1164_ = lean_usize_add(v_i_1158_, v___x_1163_);
v_i_1158_ = v___x_1164_;
goto _start;
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = lean_array_uget_borrowed(v_vals_1155_, v_i_1158_);
lean_inc(v___x_1166_);
v___x_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
return v___x_1167_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1168_, lean_object* v_vals_1169_, lean_object* v_k_1170_, lean_object* v_miss_1171_, lean_object* v_i_1172_){
_start:
{
size_t v_i_boxed_1173_; lean_object* v_res_1174_; 
v_i_boxed_1173_ = lean_unbox_usize(v_i_1172_);
lean_dec(v_i_1172_);
v_res_1174_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1168_, v_vals_1169_, v_k_1170_, v_miss_1171_, v_i_boxed_1173_);
lean_dec(v_miss_1171_);
lean_dec(v_k_1170_);
lean_dec_ref(v_vals_1169_);
lean_dec_ref(v_keys_1168_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(lean_object* v_x_1175_, size_t v_x_1176_, lean_object* v_x_1177_){
_start:
{
if (lean_ptr_tag(v_x_1175_) == 0)
{
lean_object* v_es_1178_; lean_object* v___x_1179_; size_t v___x_1180_; size_t v___x_1181_; lean_object* v_j_1182_; lean_object* v___x_1183_; 
v_es_1178_ = lean_ctor_get(v_x_1175_, 0);
v___x_1179_ = lean_box(2);
v___x_1180_ = ((size_t)31ULL);
v___x_1181_ = lean_usize_land(v_x_1176_, v___x_1180_);
v_j_1182_ = lean_usize_to_nat(v___x_1181_);
v___x_1183_ = lean_array_get_borrowed(v___x_1179_, v_es_1178_, v_j_1182_);
lean_dec(v_j_1182_);
switch(lean_obj_tag(v___x_1183_))
{
case 0:
{
lean_object* v_key_1184_; lean_object* v_val_1185_; uint8_t v___x_1186_; 
v_key_1184_ = lean_ctor_get(v___x_1183_, 0);
v_val_1185_ = lean_ctor_get(v___x_1183_, 1);
v___x_1186_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_1177_, v_key_1184_);
if (v___x_1186_ == 0)
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_box(0);
return v___x_1187_;
}
else
{
lean_object* v___x_1188_; 
lean_inc(v_val_1185_);
v___x_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1188_, 0, v_val_1185_);
return v___x_1188_;
}
}
case 1:
{
lean_object* v_node_1189_; size_t v___x_1190_; size_t v___x_1191_; 
v_node_1189_ = lean_ctor_get(v___x_1183_, 0);
v___x_1190_ = ((size_t)5ULL);
v___x_1191_ = lean_usize_shift_right(v_x_1176_, v___x_1190_);
v_x_1175_ = v_node_1189_;
v_x_1176_ = v___x_1191_;
goto _start;
}
case 2:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_box(0);
return v___x_1193_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1194_; lean_object* v_vs_1195_; lean_object* v___x_1196_; size_t v_i_1197_; lean_object* v___x_1198_; 
v_ks_1194_ = lean_ctor_get(v_x_1175_, 0);
v_vs_1195_ = lean_ctor_get(v_x_1175_, 1);
v___x_1196_ = lean_box(0);
v_i_1197_ = ((size_t)0ULL);
v___x_1198_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_ks_1194_, v_vs_1195_, v_x_1177_, v___x_1196_, v_i_1197_);
return v___x_1198_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg___boxed(lean_object* v_x_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_){
_start:
{
size_t v_x_234__boxed_1202_; lean_object* v_res_1203_; 
v_x_234__boxed_1202_ = lean_unbox_usize(v_x_1200_);
lean_dec(v_x_1200_);
v_res_1203_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1199_, v_x_234__boxed_1202_, v_x_1201_);
lean_dec(v_x_1201_);
lean_dec_ref(v_x_1199_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(lean_object* v_x_1204_, lean_object* v_x_1205_){
_start:
{
uint64_t v___x_1206_; size_t v___x_1207_; lean_object* v___x_1208_; 
v___x_1206_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_1205_);
v___x_1207_ = lean_uint64_to_usize(v___x_1206_);
v___x_1208_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1204_, v___x_1207_, v_x_1205_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg___boxed(lean_object* v_x_1209_, lean_object* v_x_1210_){
_start:
{
lean_object* v_res_1211_; 
v_res_1211_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1209_, v_x_1210_);
lean_dec(v_x_1210_);
lean_dec_ref(v_x_1209_);
return v_res_1211_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1(void){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v_result_1216_; lean_object* v___x_1217_; 
v___x_1214_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_1215_ = lean_unsigned_to_nat(8u);
v_result_1216_ = lean_mk_empty_array_with_capacity(v___x_1215_);
v___x_1217_ = l_Array_append___redArg(v_result_1216_, v___x_1214_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(lean_object* v_d_1218_){
_start:
{
lean_object* v___x_1219_; lean_object* v_result_1220_; lean_object* v_val_1222_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1219_ = lean_unsigned_to_nat(8u);
v_result_1220_ = lean_mk_empty_array_with_capacity(v___x_1219_);
v___x_1226_ = lean_box(0);
v___x_1227_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1218_, v___x_1226_);
if (!lean_is_scalar(v___x_1227_))
{
lean_object* v_val_1228_; 
v_val_1228_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_val_1228_);
lean_dec_ref_known(v___x_1227_, 1);
switch(lean_obj_tag(v_val_1228_))
{
case 2:
{
lean_object* v___x_1229_; 
v___x_1229_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1228_);
v_val_1222_ = v___x_1229_;
goto v___jp_1221_;
}
case 3:
{
lean_object* v___x_1230_; 
v___x_1230_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1228_);
v_val_1222_ = v___x_1230_;
goto v___jp_1221_;
}
default: 
{
v_val_1222_ = v_val_1228_;
goto v___jp_1221_;
}
}
}
else
{
return v_result_1220_;
}
v___jp_1221_:
{
if (lean_ptr_tag(v_val_1222_) == 0)
{
lean_object* v___x_1223_; 
lean_dec_ref_known(v_val_1222_, 2);
lean_dec_ref(v_result_1220_);
v___x_1223_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1, &l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1);
return v___x_1223_;
}
else
{
lean_object* v_vs_1224_; lean_object* v___x_1225_; 
v_vs_1224_ = lean_ctor_get(v_val_1222_, 0);
lean_inc_ref(v_vs_1224_);
lean_dec_ref(v_val_1222_);
v___x_1225_ = l_Array_append___redArg(v_result_1220_, v_vs_1224_);
lean_dec_ref(v_vs_1224_);
return v___x_1225_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___boxed(lean_object* v_d_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1231_);
lean_dec_ref(v_d_1231_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(lean_object* v_00_u03b1_1233_, lean_object* v_d_1234_){
_start:
{
lean_object* v___x_1235_; 
v___x_1235_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1234_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_1236_, lean_object* v_d_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(v_00_u03b1_1236_, v_d_1237_);
lean_dec_ref(v_d_1237_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(lean_object* v_00_u03b2_1239_, lean_object* v_x_1240_, lean_object* v_x_1241_){
_start:
{
lean_object* v___x_1242_; 
v___x_1242_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1240_, v_x_1241_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___boxed(lean_object* v_00_u03b2_1243_, lean_object* v_x_1244_, lean_object* v_x_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(v_00_u03b2_1243_, v_x_1244_, v_x_1245_);
lean_dec(v_x_1245_);
lean_dec_ref(v_x_1244_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(lean_object* v_00_u03b2_1247_, lean_object* v_x_1248_, size_t v_x_1249_, lean_object* v_x_1250_){
_start:
{
lean_object* v___x_1251_; 
v___x_1251_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1248_, v_x_1249_, v_x_1250_);
return v___x_1251_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_, lean_object* v_x_1255_){
_start:
{
size_t v_x_350__boxed_1256_; lean_object* v_res_1257_; 
v_x_350__boxed_1256_ = lean_unbox_usize(v_x_1254_);
lean_dec(v_x_1254_);
v_res_1257_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(v_00_u03b2_1252_, v_x_1253_, v_x_350__boxed_1256_, v_x_1255_);
lean_dec(v_x_1255_);
lean_dec_ref(v_x_1253_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1258_, lean_object* v_keys_1259_, lean_object* v_vals_1260_, lean_object* v_heq_1261_, lean_object* v_k_1262_, lean_object* v_miss_1263_, size_t v_i_1264_){
_start:
{
lean_object* v___x_1265_; 
v___x_1265_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1259_, v_vals_1260_, v_k_1262_, v_miss_1263_, v_i_1264_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1266_, lean_object* v_keys_1267_, lean_object* v_vals_1268_, lean_object* v_heq_1269_, lean_object* v_k_1270_, lean_object* v_miss_1271_, lean_object* v_i_1272_){
_start:
{
size_t v_i_boxed_1273_; lean_object* v_res_1274_; 
v_i_boxed_1273_ = lean_unbox_usize(v_i_1272_);
lean_dec(v_i_1272_);
v_res_1274_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(v_00_u03b2_1266_, v_keys_1267_, v_vals_1268_, v_heq_1269_, v_k_1270_, v_miss_1271_, v_i_boxed_1273_);
lean_dec(v_miss_1271_);
lean_dec(v_k_1270_);
lean_dec_ref(v_vals_1268_);
lean_dec_ref(v_keys_1267_);
return v_res_1274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(lean_object* v_todo_1275_, lean_object* v_ks_1276_, lean_object* v_i_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v___x_1283_; uint8_t v___x_1284_; 
v___x_1283_ = lean_array_get_size(v_ks_1276_);
v___x_1284_ = lean_nat_dec_lt(v_i_1277_, v___x_1283_);
if (v___x_1284_ == 0)
{
lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; uint8_t v_tag_1288_; lean_object* v___x_1289_; 
lean_dec(v_i_1277_);
v___x_1285_ = lean_array_get_size(v_todo_1275_);
lean_dec_ref(v_todo_1275_);
v___x_1286_ = lean_unsigned_to_nat(0u);
v___x_1287_ = lean_nat_dec_eq(v___x_1285_, v___x_1286_);
v_tag_1288_ = 0;
v___x_1289_ = lean_box(v___x_1287_);
struct lean_results_1 _res = {v___x_1289_, v_tag_1288_};
return _res;
}
else
{
lean_object* v___x_1290_; lean_object* v___x_1291_; uint8_t v___x_1292_; 
v___x_1290_ = lean_array_get_size(v_todo_1275_);
v___x_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = lean_nat_dec_eq(v___x_1290_, v___x_1291_);
if (v___x_1292_ == 0)
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v_e_1296_; lean_object* v_todo_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1293_ = l_Lean_instInhabitedExpr;
v___x_1294_ = lean_unsigned_to_nat(1u);
v___x_1295_ = lean_nat_sub(v___x_1290_, v___x_1294_);
v_e_1296_ = lean_array_get(v___x_1293_, v_todo_1275_, v___x_1295_);
lean_dec(v___x_1295_);
v_todo_1297_ = lean_array_pop(v_todo_1275_);
v___x_1298_ = lean_array_fget_borrowed(v_ks_1276_, v_i_1277_);
v___x_1299_ = lean_box(0);
v___x_1300_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1298_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_object* v___y_1301_; uint8_t v___y_1302_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1296_, v___x_1284_, v___x_1300_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
if (v___y_1302_ == 0)
{
lean_object* v_fst_1303_; lean_object* v_snd_1304_; uint8_t v___x_1305_; 
v_fst_1303_ = lean_ctor_get(v___y_1301_, 0);
lean_inc(v_fst_1303_);
v_snd_1304_ = lean_ctor_get(v___y_1301_, 1);
lean_inc(v_snd_1304_);
lean_dec(v___y_1301_);
v___x_1305_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1298_, v_fst_1303_);
lean_dec(v_fst_1303_);
if (v___x_1305_ == 0)
{
uint8_t v_tag_1306_; lean_object* v___x_1307_; 
lean_dec(v_snd_1304_);
lean_dec_ref(v_todo_1297_);
lean_dec(v_i_1277_);
v_tag_1306_ = 0;
v___x_1307_ = lean_box(v___x_1305_);
struct lean_results_1 _res = {v___x_1307_, v_tag_1306_};
return _res;
}
else
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = l_Array_append___redArg(v_todo_1297_, v_snd_1304_);
lean_dec(v_snd_1304_);
v___x_1309_ = lean_nat_add(v_i_1277_, v___x_1294_);
lean_dec(v_i_1277_);
v_todo_1275_ = v___x_1308_;
v_i_1277_ = v___x_1309_;
goto _start;
}
}
else
{
uint8_t v_tag_1312_; 
lean_dec_ref(v_todo_1297_);
lean_dec(v_i_1277_);
v_tag_1312_ = 1;
struct lean_results_1 _res = {v___y_1301_, v_tag_1312_};
return _res;
}
}
else
{
lean_object* v___x_1313_; 
lean_dec(v_e_1296_);
v___x_1313_ = lean_nat_add(v_i_1277_, v___x_1294_);
lean_dec(v_i_1277_);
v_todo_1275_ = v_todo_1297_;
v_i_1277_ = v___x_1313_;
goto _start;
}
}
else
{
uint8_t v___x_1316_; uint8_t v_tag_1317_; lean_object* v___x_1318_; 
lean_dec(v_i_1277_);
lean_dec_ref(v_todo_1275_);
v___x_1316_ = 0;
v_tag_1317_ = 0;
v___x_1318_ = lean_box(v___x_1316_);
struct lean_results_1 _res = {v___x_1318_, v_tag_1317_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1___boxed(lean_object* v_todo_1319_, lean_object* v_ks_1320_, lean_object* v_i_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1319_, v_ks_1320_, v_i_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec_ref(v_ks_1320_);
return v_res_1327_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object* v_a_1328_, lean_object* v_b_1329_){
_start:
{
lean_object* v_fst_1330_; lean_object* v_fst_1331_; uint8_t v___x_1332_; 
v_fst_1330_ = lean_ctor_get(v_a_1328_, 0);
v_fst_1331_ = lean_ctor_get(v_b_1329_, 0);
v___x_1332_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_1330_, v_fst_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_a_1333_, lean_object* v_b_1334_){
_start:
{
uint8_t v_res_1335_; lean_object* v_r_1336_; 
v_res_1335_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1333_, v_b_1334_);
lean_dec_ref(v_b_1334_);
lean_dec_ref(v_a_1333_);
v_r_1336_ = lean_box(v_res_1335_);
return v_r_1336_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(lean_object* v_as_1337_, lean_object* v_k_1338_, lean_object* v_x_1339_, lean_object* v_x_1340_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v_m_1343_; lean_object* v_a_1344_; uint8_t v___x_1345_; 
v___x_1341_ = lean_nat_add(v_x_1339_, v_x_1340_);
v___x_1342_ = lean_unsigned_to_nat(1u);
v_m_1343_ = lean_nat_shiftr(v___x_1341_, v___x_1342_);
lean_dec(v___x_1341_);
v_a_1344_ = lean_array_fget_borrowed(v_as_1337_, v_m_1343_);
v___x_1345_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1344_, v_k_1338_);
if (v___x_1345_ == 0)
{
uint8_t v___x_1346_; 
lean_dec(v_x_1340_);
v___x_1346_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_k_1338_, v_a_1344_);
if (v___x_1346_ == 0)
{
lean_object* v___x_1347_; 
lean_dec(v_m_1343_);
lean_dec(v_x_1339_);
lean_inc(v_a_1344_);
v___x_1347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1347_, 0, v_a_1344_);
return v___x_1347_;
}
else
{
lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = lean_unsigned_to_nat(0u);
v___x_1349_ = lean_nat_dec_eq(v_m_1343_, v___x_1348_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = lean_nat_sub(v_m_1343_, v___x_1342_);
lean_dec(v_m_1343_);
v___x_1351_ = lean_nat_dec_lt(v___x_1350_, v_x_1339_);
if (v___x_1351_ == 0)
{
v_x_1340_ = v___x_1350_;
goto _start;
}
else
{
lean_object* v___x_1353_; 
lean_dec(v___x_1350_);
lean_dec(v_x_1339_);
v___x_1353_ = lean_box(0);
return v___x_1353_;
}
}
else
{
lean_object* v___x_1354_; 
lean_dec(v_m_1343_);
lean_dec(v_x_1339_);
v___x_1354_ = lean_box(0);
return v___x_1354_;
}
}
}
else
{
uint8_t v___x_1355_; 
lean_dec(v_x_1339_);
v___x_1355_ = lean_nat_dec_lt(v_m_1343_, v_x_1340_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; 
lean_dec(v_m_1343_);
lean_dec(v_x_1340_);
v___x_1356_ = lean_box(0);
return v___x_1356_;
}
else
{
lean_object* v___x_1357_; 
v___x_1357_ = lean_nat_add(v_m_1343_, v___x_1342_);
lean_dec(v_m_1343_);
v_x_1339_ = v___x_1357_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object* v_as_1359_, lean_object* v_k_1360_, lean_object* v_x_1361_, lean_object* v_x_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1359_, v_k_1360_, v_x_1361_, v_x_1362_);
lean_dec_ref(v_k_1360_);
lean_dec_ref(v_as_1359_);
return v_res_1363_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v___x_1366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(lean_object* v_todo_1367_, lean_object* v_c_1368_, lean_object* v_result_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v___y_1376_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v_val_1387_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___y_1395_; lean_object* v___y_1396_; lean_object* v___y_1397_; lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v_val_1402_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1436_; lean_object* v_result_1437_; lean_object* v___y_1438_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v_val_1453_; lean_object* v___y_1457_; lean_object* v___y_1458_; lean_object* v___y_1459_; lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v_val_1462_; 
if (lean_ptr_tag(v_c_1368_) == 3)
{
lean_object* v_keys_1480_; lean_object* v_i_1481_; lean_object* v_v_1482_; lean_object* v___y_1483_; uint8_t v___y_1484_; 
v_keys_1480_ = lean_ctor_get(v_c_1368_, 0);
lean_inc_ref(v_keys_1480_);
v_i_1481_ = lean_ctor_get(v_c_1368_, 1);
lean_inc(v_i_1481_);
v_v_1482_ = lean_ctor_get(v_c_1368_, 2);
lean_inc(v_v_1482_);
lean_dec_ref_known(v_c_1368_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1367_, v_keys_1480_, v_i_1481_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
lean_dec_ref(v_keys_1480_);
if (v___y_1484_ == 0)
{
uint8_t v___x_1485_; 
v___x_1485_ = lean_unbox(v___y_1483_);
lean_dec(v___y_1483_);
if (v___x_1485_ == 0)
{
uint8_t v_tag_1486_; 
lean_dec(v_v_1482_);
v_tag_1486_ = 0;
struct lean_results_1 _res = {v_result_1369_, v_tag_1486_};
return _res;
}
else
{
lean_object* v___x_1487_; uint8_t v_tag_1488_; 
v___x_1487_ = lean_array_push(v_result_1369_, v_v_1482_);
v_tag_1488_ = 0;
struct lean_results_1 _res = {v___x_1487_, v_tag_1488_};
return _res;
}
}
else
{
uint8_t v_tag_1489_; 
lean_dec(v_v_1482_);
lean_dec_ref(v_result_1369_);
v_tag_1489_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1489_};
return _res;
}
}
else
{
lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v_val_1493_; uint8_t v___x_1496_; 
v___x_1490_ = lean_array_get_size(v_todo_1367_);
v___x_1491_ = lean_unsigned_to_nat(0u);
v___x_1496_ = lean_nat_dec_eq(v___x_1490_, v___x_1491_);
if (v___x_1496_ == 0)
{
lean_object* v___x_1497_; lean_object* v_val_1513_; 
v___x_1497_ = l_Lean_instInhabitedExpr;
switch(lean_ptr_tag(v_c_1368_))
{
case 2:
{
lean_object* v___x_1524_; 
lean_inc_ref(v_c_1368_);
v___x_1524_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v_val_1513_ = v___x_1524_;
goto v___jp_1512_;
}
case 3:
{
lean_object* v___x_1525_; 
lean_inc_ref(v_c_1368_);
v___x_1525_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v_val_1513_ = v___x_1525_;
goto v___jp_1512_;
}
default: 
{
lean_inc_ref(v_c_1368_);
v_val_1513_ = v_c_1368_;
goto v___jp_1512_;
}
}
v___jp_1498_:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v_e_1501_; lean_object* v_todo_1502_; uint8_t v___x_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v___x_1499_ = lean_unsigned_to_nat(1u);
v___x_1500_ = lean_nat_sub(v___x_1490_, v___x_1499_);
v_e_1501_ = lean_array_get(v___x_1497_, v_todo_1367_, v___x_1500_);
lean_dec(v___x_1500_);
v_todo_1502_ = lean_array_pop(v_todo_1367_);
v___x_1503_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1501_, v___x_1503_, v___x_1496_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
lean_object* v_fst_1506_; lean_object* v_snd_1507_; lean_object* v___x_1508_; 
v_fst_1506_ = lean_ctor_get(v___y_1504_, 0);
lean_inc(v_fst_1506_);
v_snd_1507_ = lean_ctor_get(v___y_1504_, 1);
lean_inc(v_snd_1507_);
lean_dec(v___y_1504_);
v___x_1508_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_1368_))
{
case 2:
{
lean_object* v___x_1509_; 
lean_inc_ref(v_c_1368_);
v___x_1509_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v___y_1457_ = v___x_1508_;
v___y_1458_ = v_fst_1506_;
v___y_1459_ = v___x_1499_;
v___y_1460_ = v_todo_1502_;
v___y_1461_ = v_snd_1507_;
v_val_1462_ = v___x_1509_;
goto v___jp_1456_;
}
case 3:
{
lean_object* v___x_1510_; 
lean_inc_ref(v_c_1368_);
v___x_1510_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v___y_1457_ = v___x_1508_;
v___y_1458_ = v_fst_1506_;
v___y_1459_ = v___x_1499_;
v___y_1460_ = v_todo_1502_;
v___y_1461_ = v_snd_1507_;
v_val_1462_ = v___x_1510_;
goto v___jp_1456_;
}
default: 
{
lean_inc_ref(v_c_1368_);
v___y_1457_ = v___x_1508_;
v___y_1458_ = v_fst_1506_;
v___y_1459_ = v___x_1499_;
v___y_1460_ = v_todo_1502_;
v___y_1461_ = v_snd_1507_;
v_val_1462_ = v_c_1368_;
goto v___jp_1456_;
}
}
}
else
{
uint8_t v_tag_1511_; 
lean_dec_ref(v_todo_1502_);
lean_dec_ref(v_result_1369_);
lean_dec_ref(v_c_1368_);
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1511_};
return _res;
}
}
v___jp_1512_:
{
switch(lean_ptr_tag(v_val_1513_))
{
case 0:
{
lean_dec_ref_known(v_val_1513_, 2);
goto v___jp_1498_;
}
case 1:
{
lean_object* v_children_1514_; lean_object* v___x_1515_; uint8_t v___x_1516_; 
v_children_1514_ = lean_ctor_get(v_val_1513_, 1);
lean_inc_ref(v_children_1514_);
lean_dec_ref_known(v_val_1513_, 2);
v___x_1515_ = lean_array_get_size(v_children_1514_);
lean_dec_ref(v_children_1514_);
v___x_1516_ = lean_nat_dec_eq(v___x_1515_, v___x_1491_);
if (v___x_1516_ == 0)
{
goto v___jp_1498_;
}
else
{
uint8_t v_tag_1517_; 
lean_dec_ref(v_c_1368_);
lean_dec_ref(v_todo_1367_);
v_tag_1517_ = 0;
struct lean_results_1 _res = {v_result_1369_, v_tag_1517_};
return _res;
}
}
case 4:
{
lean_object* v_children_1518_; lean_object* v_base_1519_; lean_object* v_updates_1520_; lean_object* v___x_1521_; uint8_t v___x_1522_; 
v_children_1518_ = lean_ctor_get(v_val_1513_, 1);
lean_inc_ref(v_children_1518_);
lean_dec_ref_known(v_val_1513_, 2);
v_base_1519_ = lean_ctor_get(v_children_1518_, 0);
lean_inc_ref(v_base_1519_);
v_updates_1520_ = lean_ctor_get(v_children_1518_, 1);
lean_inc(v_updates_1520_);
lean_dec_ref(v_children_1518_);
v___x_1521_ = lean_array_get_size(v_base_1519_);
lean_dec_ref(v_base_1519_);
v___x_1522_ = lean_nat_dec_eq(v___x_1521_, v___x_1491_);
if (v___x_1522_ == 0)
{
lean_dec(v_updates_1520_);
goto v___jp_1498_;
}
else
{
if (!lean_is_scalar(v_updates_1520_))
{
lean_dec_ref_known(v_updates_1520_, 5);
goto v___jp_1498_;
}
else
{
uint8_t v_tag_1523_; 
lean_dec_ref(v_c_1368_);
lean_dec_ref(v_todo_1367_);
v_tag_1523_ = 0;
struct lean_results_1 _res = {v_result_1369_, v_tag_1523_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec_ref(v_todo_1367_);
switch(lean_ptr_tag(v_c_1368_))
{
case 2:
{
lean_object* v___x_1526_; 
v___x_1526_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v_val_1493_ = v___x_1526_;
goto v___jp_1492_;
}
case 3:
{
lean_object* v___x_1527_; 
v___x_1527_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v_val_1493_ = v___x_1527_;
goto v___jp_1492_;
}
default: 
{
v_val_1493_ = v_c_1368_;
goto v___jp_1492_;
}
}
}
v___jp_1492_:
{
if (lean_ptr_tag(v_val_1493_) == 0)
{
lean_object* v___x_1494_; 
lean_dec_ref_known(v_val_1493_, 2);
v___x_1494_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_1376_ = v___x_1494_;
goto v___jp_1375_;
}
else
{
lean_object* v_vs_1495_; 
v_vs_1495_ = lean_ctor_get(v_val_1493_, 0);
lean_inc_ref(v_vs_1495_);
lean_dec_ref(v_val_1493_);
v___y_1376_ = v_vs_1495_;
goto v___jp_1375_;
}
}
}
v___jp_1375_:
{
lean_object* v___x_1377_; uint8_t v_tag_1378_; 
v___x_1377_ = l_Array_append___redArg(v_result_1369_, v___y_1376_);
lean_dec_ref(v___y_1376_);
v_tag_1378_ = 0;
struct lean_results_1 _res = {v___x_1377_, v_tag_1378_};
return _res;
}
v___jp_1379_:
{
lean_object* v___x_1388_; 
v___x_1388_ = l_Array_append___redArg(v___y_1382_, v___y_1383_);
lean_dec_ref(v___y_1383_);
v_todo_1367_ = v___x_1388_;
v_c_1368_ = v_val_1387_;
v_result_1369_ = v___y_1386_;
v___y_1370_ = v___y_1385_;
v___y_1371_ = v___y_1384_;
v___y_1372_ = v___y_1381_;
v___y_1373_ = v___y_1380_;
goto _start;
}
v___jp_1391_:
{
switch(lean_ptr_tag(v_val_1402_))
{
case 0:
{
lean_object* v_key_1403_; lean_object* v_child_1404_; uint8_t v___x_1405_; 
v_key_1403_ = lean_ctor_get(v_val_1402_, 0);
lean_inc(v_key_1403_);
v_child_1404_ = lean_ctor_get(v_val_1402_, 1);
lean_inc_ref(v_child_1404_);
lean_dec_ref_known(v_val_1402_, 2);
v___x_1405_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1403_, v___y_1393_);
lean_dec(v___y_1393_);
lean_dec(v_key_1403_);
if (v___x_1405_ == 0)
{
uint8_t v_tag_1406_; 
lean_dec_ref(v_child_1404_);
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1394_);
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___y_1400_, v_tag_1406_};
return _res;
}
else
{
v___y_1380_ = v___y_1396_;
v___y_1381_ = v___y_1395_;
v___y_1382_ = v___y_1394_;
v___y_1383_ = v___y_1397_;
v___y_1384_ = v___y_1398_;
v___y_1385_ = v___y_1399_;
v___y_1386_ = v___y_1400_;
v_val_1387_ = v_child_1404_;
goto v___jp_1379_;
}
}
case 1:
{
lean_object* v_children_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1426_; 
v_children_1407_ = lean_ctor_get(v_val_1402_, 1);
v_isSharedCheck_1426_ = !lean_is_exclusive(v_val_1402_);
if (v_isSharedCheck_1426_ == 0)
{
lean_object* v_unused_1427_; 
v_unused_1427_ = lean_ctor_get(v_val_1402_, 0);
lean_dec(v_unused_1427_);
v___x_1409_ = v_val_1402_;
v_isShared_1410_ = v_isSharedCheck_1426_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_children_1407_);
lean_dec(v_val_1402_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1426_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; uint8_t v___x_1413_; 
v___x_1411_ = lean_unsigned_to_nat(0u);
v___x_1412_ = lean_array_get_size(v_children_1407_);
v___x_1413_ = lean_nat_dec_lt(v___x_1411_, v___x_1412_);
if (v___x_1413_ == 0)
{
uint8_t v_tag_1414_; 
lean_del_object(v___x_1409_);
lean_dec_ref(v_children_1407_);
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
v_tag_1414_ = 0;
struct lean_results_1 _res = {v___y_1400_, v_tag_1414_};
return _res;
}
else
{
lean_object* v___x_1415_; uint8_t v___x_1416_; 
v___x_1415_ = lean_nat_sub(v___x_1412_, v___y_1392_);
v___x_1416_ = lean_nat_dec_le(v___x_1411_, v___x_1415_);
if (v___x_1416_ == 0)
{
uint8_t v_tag_1417_; 
lean_dec(v___x_1415_);
lean_del_object(v___x_1409_);
lean_dec_ref(v_children_1407_);
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
v_tag_1417_ = 0;
struct lean_results_1 _res = {v___y_1400_, v_tag_1417_};
return _res;
}
else
{
lean_object* v___x_1418_; lean_object* v___x_1420_; 
v___x_1418_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_1410_ == 0)
{
lean_ctor_set_tag(v___x_1409_, 0);
lean_ctor_set(v___x_1409_, 1, v___x_1418_);
lean_ctor_set(v___x_1409_, 0, v___y_1393_);
v___x_1420_ = v___x_1409_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___y_1393_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v___x_1418_);
v___x_1420_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
lean_object* v___x_1421_; 
v___x_1421_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_1407_, v___x_1420_, v___x_1411_, v___x_1415_);
lean_dec_ref(v___x_1420_);
lean_dec_ref(v_children_1407_);
if (!lean_is_scalar(v___x_1421_))
{
lean_object* v_val_1423_; lean_object* v_snd_1424_; 
v_val_1423_ = lean_ctor_get(v___x_1421_, 0);
lean_inc(v_val_1423_);
lean_dec_ref_known(v___x_1421_, 1);
v_snd_1424_ = lean_ctor_get(v_val_1423_, 1);
lean_inc(v_snd_1424_);
lean_dec(v_val_1423_);
v___y_1380_ = v___y_1396_;
v___y_1381_ = v___y_1395_;
v___y_1382_ = v___y_1394_;
v___y_1383_ = v___y_1397_;
v___y_1384_ = v___y_1398_;
v___y_1385_ = v___y_1399_;
v___y_1386_ = v___y_1400_;
v_val_1387_ = v_snd_1424_;
goto v___jp_1379_;
}
else
{
uint8_t v_tag_1422_; 
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1394_);
v_tag_1422_ = 0;
struct lean_results_1 _res = {v___y_1400_, v_tag_1422_};
return _res;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_1428_; lean_object* v___x_1429_; 
v_children_1428_ = lean_ctor_get(v_val_1402_, 1);
lean_inc_ref(v_children_1428_);
lean_dec_ref_known(v_val_1402_, 2);
lean_inc_ref(v___y_1401_);
v___x_1429_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_1401_, v_children_1428_, v___y_1393_);
if (!lean_is_scalar(v___x_1429_))
{
lean_object* v_val_1431_; 
v_val_1431_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_val_1431_);
lean_dec_ref_known(v___x_1429_, 1);
v___y_1380_ = v___y_1396_;
v___y_1381_ = v___y_1395_;
v___y_1382_ = v___y_1394_;
v___y_1383_ = v___y_1397_;
v___y_1384_ = v___y_1398_;
v___y_1385_ = v___y_1399_;
v___y_1386_ = v___y_1400_;
v_val_1387_ = v_val_1431_;
goto v___jp_1379_;
}
else
{
uint8_t v_tag_1430_; 
lean_dec_ref(v___y_1397_);
lean_dec_ref(v___y_1394_);
v_tag_1430_ = 0;
struct lean_results_1 _res = {v___y_1400_, v_tag_1430_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1432_:
{
lean_object* v___x_1442_; uint8_t v___x_1443_; 
v___x_1442_ = lean_box(0);
v___x_1443_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___y_1434_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_1368_))
{
case 2:
{
lean_object* v___x_1445_; 
v___x_1445_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v___y_1392_ = v___y_1433_;
v___y_1393_ = v___y_1434_;
v___y_1394_ = v___y_1435_;
v___y_1395_ = v___y_1440_;
v___y_1396_ = v___y_1441_;
v___y_1397_ = v___y_1436_;
v___y_1398_ = v___y_1439_;
v___y_1399_ = v___y_1438_;
v___y_1400_ = v_result_1437_;
v___y_1401_ = v___x_1444_;
v_val_1402_ = v___x_1445_;
goto v___jp_1391_;
}
case 3:
{
lean_object* v___x_1446_; 
v___x_1446_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1368_);
v___y_1392_ = v___y_1433_;
v___y_1393_ = v___y_1434_;
v___y_1394_ = v___y_1435_;
v___y_1395_ = v___y_1440_;
v___y_1396_ = v___y_1441_;
v___y_1397_ = v___y_1436_;
v___y_1398_ = v___y_1439_;
v___y_1399_ = v___y_1438_;
v___y_1400_ = v_result_1437_;
v___y_1401_ = v___x_1444_;
v_val_1402_ = v___x_1446_;
goto v___jp_1391_;
}
default: 
{
v___y_1392_ = v___y_1433_;
v___y_1393_ = v___y_1434_;
v___y_1394_ = v___y_1435_;
v___y_1395_ = v___y_1440_;
v___y_1396_ = v___y_1441_;
v___y_1397_ = v___y_1436_;
v___y_1398_ = v___y_1439_;
v___y_1399_ = v___y_1438_;
v___y_1400_ = v_result_1437_;
v___y_1401_ = v___x_1444_;
v_val_1402_ = v_c_1368_;
goto v___jp_1391_;
}
}
}
else
{
uint8_t v_tag_1447_; 
lean_dec_ref(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v_c_1368_);
v_tag_1447_ = 0;
struct lean_results_1 _res = {v_result_1437_, v_tag_1447_};
return _res;
}
}
v___jp_1448_:
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_inc_ref(v___y_1451_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v___y_1451_, v_val_1453_, v_result_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
v___y_1433_ = v___y_1450_;
v___y_1434_ = v___y_1449_;
v___y_1435_ = v___y_1451_;
v___y_1436_ = v___y_1452_;
v_result_1437_ = v___y_1454_;
v___y_1438_ = v___y_1370_;
v___y_1439_ = v___y_1371_;
v___y_1440_ = v___y_1372_;
v___y_1441_ = v___y_1373_;
goto v___jp_1432_;
}
else
{
lean_dec_ref(v___y_1452_);
lean_dec_ref(v___y_1451_);
lean_dec(v___y_1449_);
lean_dec_ref(v_c_1368_);
struct lean_results_1 _res = {v___y_1454_, v___y_1455_};
return _res;
}
}
v___jp_1456_:
{
switch(lean_ptr_tag(v_val_1462_))
{
case 0:
{
lean_object* v_key_1463_; lean_object* v_child_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; 
v_key_1463_ = lean_ctor_get(v_val_1462_, 0);
lean_inc(v_key_1463_);
v_child_1464_ = lean_ctor_get(v_val_1462_, 1);
lean_inc_ref(v_child_1464_);
lean_dec_ref_known(v_val_1462_, 2);
v___x_1465_ = lean_box(0);
v___x_1466_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1463_, v___x_1465_);
lean_dec(v_key_1463_);
if (v___x_1466_ == 0)
{
lean_dec_ref(v_child_1464_);
v___y_1433_ = v___y_1459_;
v___y_1434_ = v___y_1458_;
v___y_1435_ = v___y_1460_;
v___y_1436_ = v___y_1461_;
v_result_1437_ = v_result_1369_;
v___y_1438_ = v___y_1370_;
v___y_1439_ = v___y_1371_;
v___y_1440_ = v___y_1372_;
v___y_1441_ = v___y_1373_;
goto v___jp_1432_;
}
else
{
v___y_1449_ = v___y_1458_;
v___y_1450_ = v___y_1459_;
v___y_1451_ = v___y_1460_;
v___y_1452_ = v___y_1461_;
v_val_1453_ = v_child_1464_;
goto v___jp_1448_;
}
}
case 1:
{
lean_object* v_children_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; uint8_t v___x_1470_; 
v_children_1467_ = lean_ctor_get(v_val_1462_, 1);
lean_inc_ref(v_children_1467_);
lean_dec_ref_known(v_val_1462_, 2);
v___x_1468_ = lean_unsigned_to_nat(0u);
v___x_1469_ = lean_array_get_size(v_children_1467_);
v___x_1470_ = lean_nat_dec_lt(v___x_1468_, v___x_1469_);
if (v___x_1470_ == 0)
{
lean_dec_ref(v_children_1467_);
v___y_1433_ = v___y_1459_;
v___y_1434_ = v___y_1458_;
v___y_1435_ = v___y_1460_;
v___y_1436_ = v___y_1461_;
v_result_1437_ = v_result_1369_;
v___y_1438_ = v___y_1370_;
v___y_1439_ = v___y_1371_;
v___y_1440_ = v___y_1372_;
v___y_1441_ = v___y_1373_;
goto v___jp_1432_;
}
else
{
lean_object* v___x_1471_; lean_object* v_fst_1472_; lean_object* v_snd_1473_; lean_object* v___x_1474_; uint8_t v___x_1475_; 
v___x_1471_ = lean_array_fget(v_children_1467_, v___x_1468_);
lean_dec_ref(v_children_1467_);
v_fst_1472_ = lean_ctor_get(v___x_1471_, 0);
lean_inc(v_fst_1472_);
v_snd_1473_ = lean_ctor_get(v___x_1471_, 1);
lean_inc(v_snd_1473_);
lean_dec(v___x_1471_);
v___x_1474_ = lean_box(0);
v___x_1475_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_1472_, v___x_1474_);
lean_dec(v_fst_1472_);
if (v___x_1475_ == 0)
{
lean_dec(v_snd_1473_);
v___y_1433_ = v___y_1459_;
v___y_1434_ = v___y_1458_;
v___y_1435_ = v___y_1460_;
v___y_1436_ = v___y_1461_;
v_result_1437_ = v_result_1369_;
v___y_1438_ = v___y_1370_;
v___y_1439_ = v___y_1371_;
v___y_1440_ = v___y_1372_;
v___y_1441_ = v___y_1373_;
goto v___jp_1432_;
}
else
{
v___y_1449_ = v___y_1458_;
v___y_1450_ = v___y_1459_;
v___y_1451_ = v___y_1460_;
v___y_1452_ = v___y_1461_;
v_val_1453_ = v_snd_1473_;
goto v___jp_1448_;
}
}
}
case 4:
{
lean_object* v_children_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v_children_1476_ = lean_ctor_get(v_val_1462_, 1);
lean_inc_ref(v_children_1476_);
lean_dec_ref_known(v_val_1462_, 2);
v___x_1477_ = lean_box(0);
lean_inc_ref(v___y_1457_);
v___x_1478_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_1457_, v_children_1476_, v___x_1477_);
if (!lean_is_scalar(v___x_1478_))
{
lean_object* v_val_1479_; 
v_val_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc(v_val_1479_);
lean_dec_ref_known(v___x_1478_, 1);
v___y_1449_ = v___y_1458_;
v___y_1450_ = v___y_1459_;
v___y_1451_ = v___y_1460_;
v___y_1452_ = v___y_1461_;
v_val_1453_ = v_val_1479_;
goto v___jp_1448_;
}
else
{
v___y_1433_ = v___y_1459_;
v___y_1434_ = v___y_1458_;
v___y_1435_ = v___y_1460_;
v___y_1436_ = v___y_1461_;
v_result_1437_ = v_result_1369_;
v___y_1438_ = v___y_1370_;
v___y_1439_ = v___y_1371_;
v___y_1440_ = v___y_1372_;
v___y_1441_ = v___y_1373_;
goto v___jp_1432_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___boxed(lean_object* v_todo_1528_, lean_object* v_c_1529_, lean_object* v_result_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_){
_start:
{
lean_object* v_res_1536_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1528_, v_c_1529_, v_result_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
v_res_1536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1536_, 0, _res.v0);
}
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
lean_dec(v___y_1532_);
lean_dec_ref(v___y_1531_);
return v_res_1536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(lean_object* v_todo_1537_, lean_object* v_c_1538_, lean_object* v_result_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_){
_start:
{
return l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1537_, v_c_1538_, v_result_1539_, v_a_1540_, v_a_1541_, v_a_1542_, v_a_1543_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___boxed(lean_object* v_todo_1547_, lean_object* v_c_1548_, lean_object* v_result_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_){
_start:
{
lean_object* v_res_1555_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(v_todo_1547_, v_c_1548_, v_result_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec(v_a_1553_);
lean_dec_ref(v_a_1552_);
lean_dec(v_a_1551_);
lean_dec_ref(v_a_1550_);
return v_res_1555_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(lean_object* v_00_u03b1_1556_, lean_object* v_todo_1557_, lean_object* v_c_1558_, lean_object* v_result_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_){
_start:
{
return l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1557_, v_c_1558_, v_result_1559_, v_a_1560_, v_a_1561_, v_a_1562_, v_a_1563_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_1567_, lean_object* v_todo_1568_, lean_object* v_c_1569_, lean_object* v_result_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_){
_start:
{
lean_object* v_res_1576_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(v_00_u03b1_1567_, v_todo_1568_, v_c_1569_, v_result_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_);
v_res_1576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1576_, 0, _res.v0);
}
lean_dec(v_a_1574_);
lean_dec_ref(v_a_1573_);
lean_dec(v_a_1572_);
lean_dec_ref(v_a_1571_);
return v_res_1576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(lean_object* v_00_u03b1_1577_, lean_object* v_todo_1578_, lean_object* v_c_1579_, lean_object* v_result_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
return l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1578_, v_c_1579_, v_result_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___boxed(lean_object* v_00_u03b1_1588_, lean_object* v_todo_1589_, lean_object* v_c_1590_, lean_object* v_result_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
lean_object* v_res_1597_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(v_00_u03b1_1588_, v_todo_1589_, v_c_1590_, v_result_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(lean_object* v_00_u03b1_1598_, lean_object* v_as_1599_, lean_object* v_k_1600_, lean_object* v_x_1601_, lean_object* v_x_1602_, lean_object* v_x_1603_){
_start:
{
lean_object* v___x_1604_; 
v___x_1604_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1599_, v_k_1600_, v_x_1601_, v_x_1602_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1605_, lean_object* v_as_1606_, lean_object* v_k_1607_, lean_object* v_x_1608_, lean_object* v_x_1609_, lean_object* v_x_1610_){
_start:
{
lean_object* v_res_1611_; 
v_res_1611_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(v_00_u03b1_1605_, v_as_1606_, v_k_1607_, v_x_1608_, v_x_1609_, v_x_1610_);
lean_dec_ref(v_k_1607_);
lean_dec_ref(v_as_1606_);
return v_res_1611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(lean_object* v_d_1612_, lean_object* v_k_1613_, lean_object* v_args_1614_, lean_object* v_result_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
lean_object* v___x_1621_; 
v___x_1621_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1612_, v_k_1613_);
if (!lean_is_scalar(v___x_1621_))
{
lean_object* v_val_1623_; 
v_val_1623_ = lean_ctor_get(v___x_1621_, 0);
lean_inc(v_val_1623_);
lean_dec_ref_known(v___x_1621_, 1);
return l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_args_1614_, v_val_1623_, v_result_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
}
else
{
uint8_t v_tag_1622_; 
lean_dec_ref(v_args_1614_);
v_tag_1622_ = 0;
struct lean_results_1 _res = {v_result_1615_, v_tag_1622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg___boxed(lean_object* v_d_1626_, lean_object* v_k_1627_, lean_object* v_args_1628_, lean_object* v_result_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
lean_object* v_res_1635_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1626_, v_k_1627_, v_args_1628_, v_result_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_);
v_res_1635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1635_, 0, _res.v0);
}
lean_dec(v_a_1633_);
lean_dec_ref(v_a_1632_);
lean_dec(v_a_1631_);
lean_dec_ref(v_a_1630_);
lean_dec(v_k_1627_);
lean_dec_ref(v_d_1626_);
return v_res_1635_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(lean_object* v_00_u03b1_1636_, lean_object* v_d_1637_, lean_object* v_k_1638_, lean_object* v_args_1639_, lean_object* v_result_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1637_, v_k_1638_, v_args_1639_, v_result_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___boxed(lean_object* v_00_u03b1_1648_, lean_object* v_d_1649_, lean_object* v_k_1650_, lean_object* v_args_1651_, lean_object* v_result_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_){
_start:
{
lean_object* v_res_1658_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(v_00_u03b1_1648_, v_d_1649_, v_k_1650_, v_args_1651_, v_result_1652_, v_a_1653_, v_a_1654_, v_a_1655_, v_a_1656_);
v_res_1658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1658_, 0, _res.v0);
}
lean_dec(v_a_1656_);
lean_dec_ref(v_a_1655_);
lean_dec(v_a_1654_);
lean_dec_ref(v_a_1653_);
lean_dec(v_k_1650_);
lean_dec_ref(v_d_1649_);
return v_res_1658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(lean_object* v_e_1659_, uint8_t v___x_1660_, lean_object* v_result_1661_, lean_object* v_d_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v___y_1668_; uint8_t v___y_1669_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1659_, v___x_1660_, v___x_1660_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
lean_object* v_fst_1670_; 
v_fst_1670_ = lean_ctor_get(v___y_1668_, 0);
lean_inc(v_fst_1670_);
if (lean_obj_tag(v_fst_1670_) == 0)
{
lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1678_; 
v_isSharedCheck_1678_ = !lean_is_exclusive(v___y_1668_);
if (v_isSharedCheck_1678_ == 0)
{
lean_object* v_unused_1679_; lean_object* v_unused_1680_; 
v_unused_1679_ = lean_ctor_get(v___y_1668_, 1);
lean_dec(v_unused_1679_);
v_unused_1680_ = lean_ctor_get(v___y_1668_, 0);
lean_dec(v_unused_1680_);
v___x_1672_ = v___y_1668_;
v_isShared_1673_ = v_isSharedCheck_1678_;
goto v_resetjp_1671_;
}
else
{
lean_dec(v___y_1668_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1678_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1675_; 
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 1, v_result_1661_);
v___x_1675_ = v___x_1672_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v_fst_1670_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v_result_1661_);
v___x_1675_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
uint8_t v_tag_1676_; 
v_tag_1676_ = 0;
struct lean_results_1 _res = {v___x_1675_, v_tag_1676_};
return _res;
}
}
}
else
{
lean_object* v_snd_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1692_; 
v_snd_1681_ = lean_ctor_get(v___y_1668_, 1);
v_isSharedCheck_1692_ = !lean_is_exclusive(v___y_1668_);
if (v_isSharedCheck_1692_ == 0)
{
lean_object* v_unused_1693_; 
v_unused_1693_ = lean_ctor_get(v___y_1668_, 0);
lean_dec(v_unused_1693_);
v___x_1683_ = v___y_1668_;
v_isShared_1684_ = v_isSharedCheck_1692_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_snd_1681_);
lean_dec(v___y_1668_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1692_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___y_1685_; uint8_t v___y_1686_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1662_, v_fst_1670_, v_snd_1681_, v_result_1661_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
if (v___y_1686_ == 0)
{
lean_object* v___x_1688_; 
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 1, v___y_1685_);
v___x_1688_ = v___x_1683_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v_fst_1670_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v___y_1685_);
v___x_1688_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
uint8_t v_tag_1689_; 
v_tag_1689_ = 0;
struct lean_results_1 _res = {v___x_1688_, v_tag_1689_};
return _res;
}
}
else
{
uint8_t v_tag_1691_; 
lean_del_object(v___x_1683_);
lean_dec(v_fst_1670_);
v_tag_1691_ = 1;
struct lean_results_1 _res = {v___y_1685_, v_tag_1691_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1694_; 
lean_dec_ref(v_result_1661_);
v_tag_1694_ = 1;
struct lean_results_1 _res = {v___y_1668_, v_tag_1694_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0___boxed(lean_object* v_e_1695_, lean_object* v___x_1696_, lean_object* v_result_1697_, lean_object* v_d_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
uint8_t v___x_549__boxed_1704_; lean_object* v_res_1705_; 
v___x_549__boxed_1704_ = lean_unbox(v___x_1696_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1695_, v___x_549__boxed_1704_, v_result_1697_, v_d_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
v_res_1705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1705_, 0, _res.v0);
}
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec_ref(v_d_1698_);
return v_res_1705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(lean_object* v_d_1706_, lean_object* v_e_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v___y_1714_; lean_object* v___x_1719_; uint8_t v_transparency_1720_; lean_object* v_result_1721_; uint8_t v___x_1722_; uint8_t v___x_1723_; uint8_t v___x_1724_; 
v___x_1719_ = l_Lean_Meta_Context_config(v_a_1708_);
v_transparency_1720_ = lean_ctor_get_uint8(v___x_1719_, 9);
lean_dec_ref(v___x_1719_);
v_result_1721_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1706_);
v___x_1722_ = 1;
v___x_1723_ = 2;
v___x_1724_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1720_, v___x_1723_);
if (v___x_1724_ == 0)
{
lean_object* v_keyedConfig_1725_; uint8_t v_trackZetaDelta_1726_; lean_object* v_zetaDeltaSet_1727_; lean_object* v_lctx_1728_; lean_object* v_localInstances_1729_; lean_object* v_defEqCtx_x3f_1730_; lean_object* v_synthPendingDepth_1731_; lean_object* v_customCanUnfoldPredicate_x3f_1732_; uint8_t v_univApprox_1733_; uint8_t v_inTypeClassResolution_1734_; uint8_t v_cacheInferType_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v_keyedConfig_1725_ = lean_ctor_get(v_a_1708_, 0);
v_trackZetaDelta_1726_ = lean_ctor_get_uint8(v_a_1708_, sizeof(void*)*7);
v_zetaDeltaSet_1727_ = lean_ctor_get(v_a_1708_, 1);
v_lctx_1728_ = lean_ctor_get(v_a_1708_, 2);
v_localInstances_1729_ = lean_ctor_get(v_a_1708_, 3);
v_defEqCtx_x3f_1730_ = lean_ctor_get(v_a_1708_, 4);
v_synthPendingDepth_1731_ = lean_ctor_get(v_a_1708_, 5);
v_customCanUnfoldPredicate_x3f_1732_ = lean_ctor_get(v_a_1708_, 6);
v_univApprox_1733_ = lean_ctor_get_uint8(v_a_1708_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1734_ = lean_ctor_get_uint8(v_a_1708_, sizeof(void*)*7 + 2);
v_cacheInferType_1735_ = lean_ctor_get_uint8(v_a_1708_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1725_);
v___x_1736_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1723_, v_keyedConfig_1725_);
lean_inc(v_customCanUnfoldPredicate_x3f_1732_);
lean_inc(v_synthPendingDepth_1731_);
lean_inc(v_defEqCtx_x3f_1730_);
lean_inc_ref(v_localInstances_1729_);
lean_inc_ref(v_lctx_1728_);
lean_inc(v_zetaDeltaSet_1727_);
v___x_1737_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1737_, 0, v___x_1736_);
lean_ctor_set(v___x_1737_, 1, v_zetaDeltaSet_1727_);
lean_ctor_set(v___x_1737_, 2, v_lctx_1728_);
lean_ctor_set(v___x_1737_, 3, v_localInstances_1729_);
lean_ctor_set(v___x_1737_, 4, v_defEqCtx_x3f_1730_);
lean_ctor_set(v___x_1737_, 5, v_synthPendingDepth_1731_);
lean_ctor_set(v___x_1737_, 6, v_customCanUnfoldPredicate_x3f_1732_);
lean_ctor_set_uint8(v___x_1737_, sizeof(void*)*7, v_trackZetaDelta_1726_);
lean_ctor_set_uint8(v___x_1737_, sizeof(void*)*7 + 1, v_univApprox_1733_);
lean_ctor_set_uint8(v___x_1737_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1734_);
lean_ctor_set_uint8(v___x_1737_, sizeof(void*)*7 + 3, v_cacheInferType_1735_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1707_, v___x_1722_, v_result_1721_, v_d_1706_, v___x_1737_, v_a_1709_, v_a_1710_, v_a_1711_);
v___x_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1738_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1737_, 7);
v___y_1714_ = v___x_1738_;
goto v___jp_1713_;
}
else
{
lean_object* v___x_1739_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1707_, v___x_1722_, v_result_1721_, v_d_1706_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_);
v___x_1739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1739_, 0, _res.v0);
}
v___y_1714_ = v___x_1739_;
goto v___jp_1713_;
}
v___jp_1713_:
{
if (lean_ptr_tag(v___y_1714_) == 0)
{
lean_object* v_a_1715_; uint8_t v_tag_1716_; 
v_a_1715_ = lean_ctor_get(v___y_1714_, 0);
lean_inc(v_a_1715_);
lean_dec_ref_known(v___y_1714_, 1);
v_tag_1716_ = 0;
struct lean_results_1 _res = {v_a_1715_, v_tag_1716_};
return _res;
}
else
{
lean_object* v_a_1717_; uint8_t v_tag_1718_; 
v_a_1717_ = lean_ctor_get(v___y_1714_, 0);
lean_inc(v_a_1717_);
lean_dec_ref_known(v___y_1714_, 1);
v_tag_1718_ = 1;
struct lean_results_1 _res = {v_a_1717_, v_tag_1718_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___boxed(lean_object* v_d_1740_, lean_object* v_e_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_){
_start:
{
lean_object* v_res_1747_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1740_, v_e_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_);
v_res_1747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1747_, 0, _res.v0);
}
lean_dec(v_a_1745_);
lean_dec_ref(v_a_1744_);
lean_dec(v_a_1743_);
lean_dec_ref(v_a_1742_);
lean_dec_ref(v_d_1740_);
return v_res_1747_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(lean_object* v_00_u03b1_1748_, lean_object* v_d_1749_, lean_object* v_e_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1749_, v_e_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_1758_, lean_object* v_d_1759_, lean_object* v_e_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_){
_start:
{
lean_object* v_res_1766_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(v_00_u03b1_1758_, v_d_1759_, v_e_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_);
v_res_1766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1766_, 0, _res.v0);
}
lean_dec(v_a_1764_);
lean_dec_ref(v_a_1763_);
lean_dec(v_a_1762_);
lean_dec_ref(v_a_1761_);
lean_dec_ref(v_d_1759_);
return v_res_1766_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatch___redArg(lean_object* v_d_1767_, lean_object* v_e_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_){
_start:
{
lean_object* v___y_1774_; uint8_t v___y_1775_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1767_, v_e_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
v___y_1774_ = _res.v0;
v___y_1775_ = _res.v1;
}
if (v___y_1775_ == 0)
{
lean_object* v_snd_1776_; uint8_t v_tag_1777_; 
v_snd_1776_ = lean_ctor_get(v___y_1774_, 1);
lean_inc(v_snd_1776_);
lean_dec(v___y_1774_);
v_tag_1777_ = 0;
struct lean_results_1 _res = {v_snd_1776_, v_tag_1777_};
return _res;
}
else
{
uint8_t v_tag_1778_; 
v_tag_1778_ = 1;
struct lean_results_1 _res = {v___y_1774_, v_tag_1778_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg___boxed(lean_object* v_d_1779_, lean_object* v_e_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_){
_start:
{
lean_object* v_res_1786_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_1779_, v_e_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_);
v_res_1786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1786_, 0, _res.v0);
}
lean_dec(v_a_1784_);
lean_dec_ref(v_a_1783_);
lean_dec(v_a_1782_);
lean_dec_ref(v_a_1781_);
lean_dec_ref(v_d_1779_);
return v_res_1786_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatch(lean_object* v_00_u03b1_1787_, lean_object* v_d_1788_, lean_object* v_e_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_){
_start:
{
return l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_1788_, v_e_1789_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___boxed(lean_object* v_00_u03b1_1797_, lean_object* v_d_1798_, lean_object* v_e_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_){
_start:
{
lean_object* v_res_1805_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatch(v_00_u03b1_1797_, v_d_1798_, v_e_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
v_res_1805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1805_, 0, _res.v0);
}
lean_dec(v_a_1803_);
lean_dec_ref(v_a_1802_);
lean_dec(v_a_1801_);
lean_dec_ref(v_a_1800_);
lean_dec_ref(v_d_1798_);
return v_res_1805_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(lean_object* v_d_1806_, lean_object* v_k_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v_k_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; 
switch(lean_obj_tag(v_k_1807_))
{
case 4:
{
lean_object* v_a_1829_; lean_object* v_a_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1841_; 
v_a_1829_ = lean_ctor_get(v_k_1807_, 0);
v_a_1830_ = lean_ctor_get(v_k_1807_, 1);
v_isSharedCheck_1841_ = !lean_is_exclusive(v_k_1807_);
if (v_isSharedCheck_1841_ == 0)
{
v___x_1832_ = v_k_1807_;
v_isShared_1833_ = v_isSharedCheck_1841_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_a_1830_);
lean_inc(v_a_1829_);
lean_dec(v_k_1807_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1841_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v_zero_1834_; uint8_t v_isZero_1835_; 
v_zero_1834_ = lean_unsigned_to_nat(0u);
v_isZero_1835_ = lean_nat_dec_eq(v_a_1830_, v_zero_1834_);
if (v_isZero_1835_ == 0)
{
lean_object* v_one_1836_; lean_object* v_n_1837_; lean_object* v___x_1839_; 
v_one_1836_ = lean_unsigned_to_nat(1u);
v_n_1837_ = lean_nat_sub(v_a_1830_, v_one_1836_);
lean_dec(v_a_1830_);
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 1, v_n_1837_);
v___x_1839_ = v___x_1832_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v_a_1829_);
lean_ctor_set(v_reuseFailAlloc_1840_, 1, v_n_1837_);
v___x_1839_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
v_k_1818_ = v___x_1839_;
v___y_1819_ = v_a_1808_;
v___y_1820_ = v_a_1809_;
v___y_1821_ = v_a_1810_;
v___y_1822_ = v_a_1811_;
goto v___jp_1817_;
}
}
else
{
lean_del_object(v___x_1832_);
lean_dec(v_a_1830_);
lean_dec(v_a_1829_);
goto v___jp_1813_;
}
}
}
case 3:
{
lean_object* v_a_1842_; lean_object* v_a_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1854_; 
v_a_1842_ = lean_ctor_get(v_k_1807_, 0);
v_a_1843_ = lean_ctor_get(v_k_1807_, 1);
v_isSharedCheck_1854_ = !lean_is_exclusive(v_k_1807_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1845_ = v_k_1807_;
v_isShared_1846_ = v_isSharedCheck_1854_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_a_1843_);
lean_inc(v_a_1842_);
lean_dec(v_k_1807_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1854_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v_zero_1847_; uint8_t v_isZero_1848_; 
v_zero_1847_ = lean_unsigned_to_nat(0u);
v_isZero_1848_ = lean_nat_dec_eq(v_a_1843_, v_zero_1847_);
if (v_isZero_1848_ == 0)
{
lean_object* v_one_1849_; lean_object* v_n_1850_; lean_object* v___x_1852_; 
v_one_1849_ = lean_unsigned_to_nat(1u);
v_n_1850_ = lean_nat_sub(v_a_1843_, v_one_1849_);
lean_dec(v_a_1843_);
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 1, v_n_1850_);
v___x_1852_ = v___x_1845_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1842_);
lean_ctor_set(v_reuseFailAlloc_1853_, 1, v_n_1850_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
v_k_1818_ = v___x_1852_;
v___y_1819_ = v_a_1808_;
v___y_1820_ = v_a_1809_;
v___y_1821_ = v_a_1810_;
v___y_1822_ = v_a_1811_;
goto v___jp_1817_;
}
}
else
{
lean_del_object(v___x_1845_);
lean_dec(v_a_1843_);
lean_dec(v_a_1842_);
goto v___jp_1813_;
}
}
}
case 6:
{
lean_object* v_a_1855_; lean_object* v_a_1856_; lean_object* v_a_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1868_; 
v_a_1855_ = lean_ctor_get(v_k_1807_, 0);
v_a_1856_ = lean_ctor_get(v_k_1807_, 1);
v_a_1857_ = lean_ctor_get(v_k_1807_, 2);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_k_1807_);
if (v_isSharedCheck_1868_ == 0)
{
v___x_1859_ = v_k_1807_;
v_isShared_1860_ = v_isSharedCheck_1868_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_a_1857_);
lean_inc(v_a_1856_);
lean_inc(v_a_1855_);
lean_dec(v_k_1807_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1868_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v_zero_1861_; uint8_t v_isZero_1862_; 
v_zero_1861_ = lean_unsigned_to_nat(0u);
v_isZero_1862_ = lean_nat_dec_eq(v_a_1857_, v_zero_1861_);
if (v_isZero_1862_ == 0)
{
lean_object* v_one_1863_; lean_object* v_n_1864_; lean_object* v___x_1866_; 
v_one_1863_ = lean_unsigned_to_nat(1u);
v_n_1864_ = lean_nat_sub(v_a_1857_, v_one_1863_);
lean_dec(v_a_1857_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 2, v_n_1864_);
v___x_1866_ = v___x_1859_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v_a_1855_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_a_1856_);
lean_ctor_set(v_reuseFailAlloc_1867_, 2, v_n_1864_);
v___x_1866_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
v_k_1818_ = v___x_1866_;
v___y_1819_ = v_a_1808_;
v___y_1820_ = v_a_1809_;
v___y_1821_ = v_a_1810_;
v___y_1822_ = v_a_1811_;
goto v___jp_1817_;
}
}
else
{
lean_del_object(v___x_1859_);
lean_dec(v_a_1857_);
lean_dec(v_a_1856_);
lean_dec(v_a_1855_);
goto v___jp_1813_;
}
}
}
default: 
{
lean_dec(v_k_1807_);
goto v___jp_1813_;
}
}
v___jp_1813_:
{
uint8_t v___x_1814_; uint8_t v_tag_1815_; lean_object* v___x_1816_; 
v___x_1814_ = 0;
v_tag_1815_ = 0;
v___x_1816_ = lean_box(v___x_1814_);
struct lean_results_1 _res = {v___x_1816_, v_tag_1815_};
return _res;
}
v___jp_1817_:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1806_, v_k_1818_);
if (!lean_is_scalar(v___x_1823_))
{
uint8_t v___x_1826_; uint8_t v_tag_1827_; lean_object* v___x_1828_; 
lean_dec_ref_known(v___x_1823_, 1);
lean_dec(v_k_1818_);
v___x_1826_ = 1;
v_tag_1827_ = 0;
v___x_1828_ = lean_box(v___x_1826_);
struct lean_results_1 _res = {v___x_1828_, v_tag_1827_};
return _res;
}
else
{
v_k_1807_ = v_k_1818_;
v_a_1808_ = v___y_1819_;
v_a_1809_ = v___y_1820_;
v_a_1810_ = v___y_1821_;
v_a_1811_ = v___y_1822_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object* v_d_1869_, lean_object* v_k_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
lean_object* v_res_1876_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_1869_, v_k_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_);
v_res_1876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1876_, 0, _res.v0);
}
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec_ref(v_d_1869_);
return v_res_1876_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(lean_object* v_00_u03b1_1877_, lean_object* v_d_1878_, lean_object* v_k_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_1878_, v_k_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___boxed(lean_object* v_00_u03b1_1887_, lean_object* v_d_1888_, lean_object* v_k_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_){
_start:
{
lean_object* v_res_1895_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(v_00_u03b1_1887_, v_d_1888_, v_k_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_);
v_res_1895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1895_, 0, _res.v0);
}
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
lean_dec(v_a_1891_);
lean_dec_ref(v_a_1890_);
lean_dec_ref(v_d_1888_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(lean_object* v_numExtra_1896_, size_t v_sz_1897_, size_t v_i_1898_, lean_object* v_bs_1899_){
_start:
{
uint8_t v___x_1900_; 
v___x_1900_ = lean_usize_dec_lt(v_i_1898_, v_sz_1897_);
if (v___x_1900_ == 0)
{
lean_dec(v_numExtra_1896_);
return v_bs_1899_;
}
else
{
lean_object* v_v_1901_; lean_object* v___x_1902_; lean_object* v_bs_x27_1903_; lean_object* v___x_1904_; size_t v___x_1905_; size_t v___x_1906_; lean_object* v___x_1907_; 
v_v_1901_ = lean_array_uget(v_bs_1899_, v_i_1898_);
v___x_1902_ = lean_unsigned_to_nat(0u);
v_bs_x27_1903_ = lean_array_uset(v_bs_1899_, v_i_1898_, v___x_1902_);
lean_inc(v_numExtra_1896_);
v___x_1904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1904_, 0, v_v_1901_);
lean_ctor_set(v___x_1904_, 1, v_numExtra_1896_);
v___x_1905_ = ((size_t)1ULL);
v___x_1906_ = lean_usize_add(v_i_1898_, v___x_1905_);
v___x_1907_ = lean_array_uset(v_bs_x27_1903_, v_i_1898_, v___x_1904_);
v_i_1898_ = v___x_1906_;
v_bs_1899_ = v___x_1907_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object* v_numExtra_1909_, lean_object* v_sz_1910_, lean_object* v_i_1911_, lean_object* v_bs_1912_){
_start:
{
size_t v_sz_boxed_1913_; size_t v_i_boxed_1914_; lean_object* v_res_1915_; 
v_sz_boxed_1913_ = lean_unbox_usize(v_sz_1910_);
lean_dec(v_sz_1910_);
v_i_boxed_1914_ = lean_unbox_usize(v_i_1911_);
lean_dec(v_i_1911_);
v_res_1915_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_1909_, v_sz_boxed_1913_, v_i_boxed_1914_, v_bs_1912_);
return v_res_1915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(lean_object* v_d_1916_, lean_object* v_e_1917_, lean_object* v_numExtra_1918_, lean_object* v_result_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_){
_start:
{
lean_object* v___y_1925_; uint8_t v___y_1926_; 
lean_inc_ref(v_e_1917_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1916_, v_e_1917_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_);
v___y_1925_ = _res.v0;
v___y_1926_ = _res.v1;
}
if (v___y_1926_ == 0)
{
lean_object* v_snd_1927_; size_t v_sz_1928_; size_t v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; uint8_t v___x_1932_; 
v_snd_1927_ = lean_ctor_get(v___y_1925_, 1);
lean_inc(v_snd_1927_);
lean_dec(v___y_1925_);
v_sz_1928_ = lean_array_size(v_snd_1927_);
v___x_1929_ = ((size_t)0ULL);
lean_inc(v_numExtra_1918_);
v___x_1930_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_1918_, v_sz_1928_, v___x_1929_, v_snd_1927_);
v___x_1931_ = l_Array_append___redArg(v_result_1919_, v___x_1930_);
lean_dec_ref(v___x_1930_);
v___x_1932_ = l_Lean_Expr_isApp(v_e_1917_);
if (v___x_1932_ == 0)
{
uint8_t v_tag_1933_; 
lean_dec(v_numExtra_1918_);
lean_dec_ref(v_e_1917_);
v_tag_1933_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1933_};
return _res;
}
else
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = l_Lean_Expr_appFn_x21(v_e_1917_);
lean_dec_ref(v_e_1917_);
v___x_1935_ = lean_unsigned_to_nat(1u);
v___x_1936_ = lean_nat_add(v_numExtra_1918_, v___x_1935_);
lean_dec(v_numExtra_1918_);
v_e_1917_ = v___x_1934_;
v_numExtra_1918_ = v___x_1936_;
v_result_1919_ = v___x_1931_;
goto _start;
}
}
else
{
uint8_t v_tag_1939_; 
lean_dec_ref(v_result_1919_);
lean_dec(v_numExtra_1918_);
lean_dec_ref(v_e_1917_);
v_tag_1939_ = 1;
struct lean_results_1 _res = {v___y_1925_, v_tag_1939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg___boxed(lean_object* v_d_1940_, lean_object* v_e_1941_, lean_object* v_numExtra_1942_, lean_object* v_result_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v_res_1949_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_1940_, v_e_1941_, v_numExtra_1942_, v_result_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
v_res_1949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1949_, 0, _res.v0);
}
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
lean_dec(v_a_1945_);
lean_dec_ref(v_a_1944_);
lean_dec_ref(v_d_1940_);
return v_res_1949_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(lean_object* v_00_u03b1_1950_, lean_object* v_d_1951_, lean_object* v_e_1952_, lean_object* v_numExtra_1953_, lean_object* v_result_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_1951_, v_e_1952_, v_numExtra_1953_, v_result_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___boxed(lean_object* v_00_u03b1_1962_, lean_object* v_d_1963_, lean_object* v_e_1964_, lean_object* v_numExtra_1965_, lean_object* v_result_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_){
_start:
{
lean_object* v_res_1972_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(v_00_u03b1_1962_, v_d_1963_, v_e_1964_, v_numExtra_1965_, v_result_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_);
v_res_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1972_, 0, _res.v0);
}
lean_dec(v_a_1970_);
lean_dec_ref(v_a_1969_);
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec_ref(v_d_1963_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(lean_object* v_00_u03b1_1973_, lean_object* v_numExtra_1974_, size_t v_sz_1975_, size_t v_i_1976_, lean_object* v_bs_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_1974_, v_sz_1975_, v_i_1976_, v_bs_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___boxed(lean_object* v_00_u03b1_1979_, lean_object* v_numExtra_1980_, lean_object* v_sz_1981_, lean_object* v_i_1982_, lean_object* v_bs_1983_){
_start:
{
size_t v_sz_boxed_1984_; size_t v_i_boxed_1985_; lean_object* v_res_1986_; 
v_sz_boxed_1984_ = lean_unbox_usize(v_sz_1981_);
lean_dec(v_sz_1981_);
v_i_boxed_1985_ = lean_unbox_usize(v_i_1982_);
lean_dec(v_i_1982_);
v_res_1986_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(v_00_u03b1_1979_, v_numExtra_1980_, v_sz_boxed_1984_, v_i_boxed_1985_, v_bs_1983_);
return v_res_1986_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(lean_object* v_x_1987_){
_start:
{
uint8_t v___x_1988_; 
v___x_1988_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1987_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg___boxed(lean_object* v_x_1989_){
_start:
{
uint8_t v_res_1990_; lean_object* v_r_1991_; 
v_res_1990_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(v_x_1989_);
lean_dec_ref(v_x_1989_);
v_r_1991_ = lean_box(v_res_1990_);
return v_r_1991_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(lean_object* v_00_u03b2_1992_, lean_object* v_x_1993_){
_start:
{
uint8_t v___x_1994_; 
v___x_1994_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1993_);
return v___x_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___boxed(lean_object* v_00_u03b2_1995_, lean_object* v_x_1996_){
_start:
{
uint8_t v_res_1997_; lean_object* v_r_1998_; 
v_res_1997_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(v_00_u03b2_1995_, v_x_1996_);
lean_dec_ref(v_x_1996_);
v_r_1998_ = lean_box(v_res_1997_);
return v_r_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(size_t v_sz_1999_, size_t v_i_2000_, lean_object* v_bs_2001_){
_start:
{
uint8_t v___x_2002_; 
v___x_2002_ = lean_usize_dec_lt(v_i_2000_, v_sz_1999_);
if (v___x_2002_ == 0)
{
return v_bs_2001_;
}
else
{
lean_object* v_v_2003_; lean_object* v___x_2004_; lean_object* v_bs_x27_2005_; lean_object* v___x_2006_; size_t v___x_2007_; size_t v___x_2008_; lean_object* v___x_2009_; 
v_v_2003_ = lean_array_uget(v_bs_2001_, v_i_2000_);
v___x_2004_ = lean_unsigned_to_nat(0u);
v_bs_x27_2005_ = lean_array_uset(v_bs_2001_, v_i_2000_, v___x_2004_);
v___x_2006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2006_, 0, v_v_2003_);
lean_ctor_set(v___x_2006_, 1, v___x_2004_);
v___x_2007_ = ((size_t)1ULL);
v___x_2008_ = lean_usize_add(v_i_2000_, v___x_2007_);
v___x_2009_ = lean_array_uset(v_bs_x27_2005_, v_i_2000_, v___x_2006_);
v_i_2000_ = v___x_2008_;
v_bs_2001_ = v___x_2009_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg___boxed(lean_object* v_sz_2011_, lean_object* v_i_2012_, lean_object* v_bs_2013_){
_start:
{
size_t v_sz_boxed_2014_; size_t v_i_boxed_2015_; lean_object* v_res_2016_; 
v_sz_boxed_2014_ = lean_unbox_usize(v_sz_2011_);
lean_dec(v_sz_2011_);
v_i_boxed_2015_ = lean_unbox_usize(v_i_2012_);
lean_dec(v_i_2012_);
v_res_2016_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_boxed_2014_, v_i_boxed_2015_, v_bs_2013_);
return v_res_2016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object* v_d_2019_, lean_object* v_e_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_){
_start:
{
uint8_t v___x_2026_; 
v___x_2026_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_d_2019_);
if (v___x_2026_ == 0)
{
lean_object* v___y_2027_; uint8_t v___y_2028_; 
lean_inc_ref(v_e_2020_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2019_, v_e_2020_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_);
v___y_2027_ = _res.v0;
v___y_2028_ = _res.v1;
}
if (v___y_2028_ == 0)
{
lean_object* v_fst_2029_; lean_object* v_snd_2030_; size_t v_sz_2031_; size_t v___x_2032_; lean_object* v___x_2033_; uint8_t v___x_2034_; 
v_fst_2029_ = lean_ctor_get(v___y_2027_, 0);
lean_inc(v_fst_2029_);
v_snd_2030_ = lean_ctor_get(v___y_2027_, 1);
lean_inc(v_snd_2030_);
lean_dec(v___y_2027_);
v_sz_2031_ = lean_array_size(v_snd_2030_);
v___x_2032_ = ((size_t)0ULL);
v___x_2033_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_2031_, v___x_2032_, v_snd_2030_);
v___x_2034_ = l_Lean_Expr_isApp(v_e_2020_);
if (v___x_2034_ == 0)
{
uint8_t v_tag_2035_; 
lean_dec(v_fst_2029_);
lean_dec_ref(v_e_2020_);
v_tag_2035_ = 0;
struct lean_results_1 _res = {v___x_2033_, v_tag_2035_};
return _res;
}
else
{
lean_object* v___y_2036_; uint8_t v___y_2037_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2019_, v_fst_2029_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_);
v___y_2036_ = _res.v0;
v___y_2037_ = _res.v1;
}
if (v___y_2037_ == 0)
{
uint8_t v___x_2038_; 
v___x_2038_ = lean_unbox(v___y_2036_);
lean_dec(v___y_2036_);
if (v___x_2038_ == 0)
{
uint8_t v_tag_2039_; 
lean_dec_ref(v_e_2020_);
v_tag_2039_ = 0;
struct lean_results_1 _res = {v___x_2033_, v_tag_2039_};
return _res;
}
else
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2040_ = l_Lean_Expr_appFn_x21(v_e_2020_);
lean_dec_ref(v_e_2020_);
v___x_2041_ = lean_unsigned_to_nat(1u);
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2019_, v___x_2040_, v___x_2041_, v___x_2033_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_);
}
}
else
{
uint8_t v_tag_2044_; 
lean_dec_ref(v___x_2033_);
lean_dec_ref(v_e_2020_);
v_tag_2044_ = 1;
struct lean_results_1 _res = {v___y_2036_, v_tag_2044_};
return _res;
}
}
}
else
{
uint8_t v_tag_2045_; 
lean_dec_ref(v_e_2020_);
v_tag_2045_ = 1;
struct lean_results_1 _res = {v___y_2027_, v_tag_2045_};
return _res;
}
}
else
{
lean_object* v___x_2046_; uint8_t v_tag_2047_; 
lean_dec_ref(v_e_2020_);
v___x_2046_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___closed__0));
v_tag_2047_ = 0;
struct lean_results_1 _res = {v___x_2046_, v_tag_2047_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object* v_d_2048_, lean_object* v_e_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2048_, v_e_2049_, v_a_2050_, v_a_2051_, v_a_2052_, v_a_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v_a_2053_);
lean_dec_ref(v_a_2052_);
lean_dec(v_a_2051_);
lean_dec_ref(v_a_2050_);
lean_dec_ref(v_d_2048_);
return v_res_2055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object* v_00_u03b1_2056_, lean_object* v_d_2057_, lean_object* v_e_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_){
_start:
{
return l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2057_, v_e_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object* v_00_u03b1_2066_, lean_object* v_d_2067_, lean_object* v_e_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_, lean_object* v_a_2073_){
_start:
{
lean_object* v_res_2074_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchWithExtra(v_00_u03b1_2066_, v_d_2067_, v_e_2068_, v_a_2069_, v_a_2070_, v_a_2071_, v_a_2072_);
v_res_2074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2074_, 0, _res.v0);
}
lean_dec(v_a_2072_);
lean_dec_ref(v_a_2071_);
lean_dec(v_a_2070_);
lean_dec_ref(v_a_2069_);
lean_dec_ref(v_d_2067_);
return v_res_2074_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(lean_object* v_00_u03b1_2075_, size_t v_sz_2076_, size_t v_i_2077_, lean_object* v_bs_2078_){
_start:
{
lean_object* v___x_2079_; 
v___x_2079_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_2076_, v_i_2077_, v_bs_2078_);
return v___x_2079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___boxed(lean_object* v_00_u03b1_2080_, lean_object* v_sz_2081_, lean_object* v_i_2082_, lean_object* v_bs_2083_){
_start:
{
size_t v_sz_boxed_2084_; size_t v_i_boxed_2085_; lean_object* v_res_2086_; 
v_sz_boxed_2084_ = lean_unbox_usize(v_sz_2081_);
lean_dec(v_sz_2081_);
v_i_boxed_2085_ = lean_unbox_usize(v_i_2082_);
lean_dec(v_i_2082_);
v_res_2086_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(v_00_u03b1_2080_, v_sz_boxed_2084_, v_i_boxed_2085_, v_bs_2083_);
return v_res_2086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object* v_e_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_){
_start:
{
uint8_t v___x_2093_; lean_object* v___y_2094_; uint8_t v___y_2095_; 
v___x_2093_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduceDT(v_e_2087_, v___x_2093_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_);
v___y_2094_ = _res.v0;
v___y_2095_ = _res.v1;
}
if (v___y_2095_ == 0)
{
lean_object* v___x_2096_; lean_object* v___y_2098_; lean_object* v___x_2101_; 
v___x_2096_ = l_Lean_Expr_getAppNumArgs(v___y_2094_);
v___x_2101_ = l_Lean_Expr_getAppFn(v___y_2094_);
lean_dec(v___y_2094_);
switch(lean_ptr_tag(v___x_2101_))
{
case 9:
{
lean_object* v_a_2102_; lean_object* v___x_2103_; 
v_a_2102_ = lean_ctor_get(v___x_2101_, 0);
lean_inc_ref(v_a_2102_);
lean_dec_ref_known(v___x_2101_, 1);
v___x_2103_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2103_, 0, v_a_2102_);
v___y_2098_ = v___x_2103_;
goto v___jp_2097_;
}
case 1:
{
lean_object* v_fvarId_2104_; lean_object* v___x_2105_; 
v_fvarId_2104_ = lean_ctor_get(v___x_2101_, 0);
lean_inc(v_fvarId_2104_);
lean_dec_ref_known(v___x_2101_, 1);
lean_inc(v___x_2096_);
v___x_2105_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2105_, 0, v_fvarId_2104_);
lean_ctor_set(v___x_2105_, 1, v___x_2096_);
v___y_2098_ = v___x_2105_;
goto v___jp_2097_;
}
case 11:
{
lean_object* v_typeName_2106_; lean_object* v_idx_2107_; lean_object* v___x_2108_; 
v_typeName_2106_ = lean_ctor_get(v___x_2101_, 0);
lean_inc(v_typeName_2106_);
v_idx_2107_ = lean_ctor_get(v___x_2101_, 1);
lean_inc(v_idx_2107_);
lean_dec_ref_known(v___x_2101_, 3);
lean_inc(v___x_2096_);
v___x_2108_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2108_, 0, v_typeName_2106_);
lean_ctor_set(v___x_2108_, 1, v_idx_2107_);
lean_ctor_set(v___x_2108_, 2, v___x_2096_);
v___y_2098_ = v___x_2108_;
goto v___jp_2097_;
}
case 7:
{
lean_object* v___x_2109_; 
lean_dec_ref_known(v___x_2101_, 3);
v___x_2109_ = lean_box(5);
v___y_2098_ = v___x_2109_;
goto v___jp_2097_;
}
case 4:
{
lean_object* v_declName_2110_; lean_object* v___x_2111_; 
v_declName_2110_ = lean_ctor_get(v___x_2101_, 0);
lean_inc(v_declName_2110_);
lean_dec_ref_known(v___x_2101_, 2);
lean_inc(v___x_2096_);
v___x_2111_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2111_, 0, v_declName_2110_);
lean_ctor_set(v___x_2111_, 1, v___x_2096_);
v___y_2098_ = v___x_2111_;
goto v___jp_2097_;
}
default: 
{
lean_object* v___x_2112_; 
lean_dec_ref(v___x_2101_);
v___x_2112_ = lean_box(1);
v___y_2098_ = v___x_2112_;
goto v___jp_2097_;
}
}
v___jp_2097_:
{
lean_object* v___x_2099_; uint8_t v_tag_2100_; 
v___x_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___y_2098_);
lean_ctor_set(v___x_2099_, 1, v___x_2096_);
v_tag_2100_ = 0;
struct lean_results_1 _res = {v___x_2099_, v_tag_2100_};
return _res;
}
}
else
{
uint8_t v_tag_2113_; 
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_2094_, v_tag_2113_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed(lean_object* v_e_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
lean_object* v_res_2120_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2114_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
v_res_2120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2120_, 0, _res.v0);
}
lean_dec(v_a_2118_);
lean_dec_ref(v_a_2117_);
lean_dec(v_a_2116_);
lean_dec_ref(v_a_2115_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(lean_object* v___x_2121_, lean_object* v_k_2122_, lean_object* v_range_2123_, lean_object* v_b_2124_, lean_object* v_i_2125_){
_start:
{
lean_object* v_stop_2126_; lean_object* v_step_2127_; uint8_t v___x_2128_; 
v_stop_2126_ = lean_ctor_get(v_range_2123_, 1);
v_step_2127_ = lean_ctor_get(v_range_2123_, 2);
v___x_2128_ = lean_nat_dec_lt(v_i_2125_, v_stop_2126_);
if (v___x_2128_ == 0)
{
lean_dec(v_i_2125_);
return v_b_2124_;
}
else
{
lean_object* v___x_2129_; lean_object* v_fst_2130_; lean_object* v_snd_2131_; lean_object* v_fst_2132_; lean_object* v_snd_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2153_; 
v___x_2129_ = lean_array_fget_borrowed(v___x_2121_, v_i_2125_);
v_fst_2130_ = lean_ctor_get(v___x_2129_, 0);
v_snd_2131_ = lean_ctor_get(v___x_2129_, 1);
v_fst_2132_ = lean_ctor_get(v_b_2124_, 0);
v_snd_2133_ = lean_ctor_get(v_b_2124_, 1);
v_isSharedCheck_2153_ = !lean_is_exclusive(v_b_2124_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2135_ = v_b_2124_;
v_isShared_2136_ = v_isSharedCheck_2153_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_snd_2133_);
lean_inc(v_fst_2132_);
lean_dec(v_b_2124_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2153_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
uint8_t v___x_2137_; 
v___x_2137_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2122_, v_fst_2130_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2138_; lean_object* v_i_2139_; uint8_t v___x_2140_; 
lean_dec(v_fst_2132_);
v___x_2138_ = lean_unsigned_to_nat(1u);
v_i_2139_ = lean_nat_add(v_i_2125_, v___x_2138_);
v___x_2140_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2122_, v_fst_2130_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2143_; 
lean_inc(v_snd_2131_);
v___x_2141_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2131_, v_snd_2133_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 1, v___x_2141_);
lean_ctor_set(v___x_2135_, 0, v_i_2139_);
v___x_2143_ = v___x_2135_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_i_2139_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_object* v___x_2144_; 
v___x_2144_ = lean_nat_add(v_i_2125_, v_step_2127_);
lean_dec(v_i_2125_);
v_b_2124_ = v___x_2143_;
v_i_2125_ = v___x_2144_;
goto _start;
}
}
else
{
lean_object* v___x_2148_; 
lean_dec(v_i_2125_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 0, v_i_2139_);
v___x_2148_ = v___x_2135_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_i_2139_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v_snd_2133_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
else
{
lean_object* v___x_2151_; 
lean_dec(v_i_2125_);
if (v_isShared_2136_ == 0)
{
v___x_2151_ = v___x_2135_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_fst_2132_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v_snd_2133_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(lean_object* v_cs_2154_, lean_object* v_init_2155_, lean_object* v_x_2156_){
_start:
{
if (!lean_is_scalar(v_x_2156_))
{
lean_object* v_k_2157_; lean_object* v_v_2158_; lean_object* v_l_2159_; lean_object* v_r_2160_; lean_object* v___x_2161_; lean_object* v_fst_2162_; lean_object* v_base_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v_fst_2168_; lean_object* v_snd_2169_; lean_object* v___x_2171_; uint8_t v_isShared_2172_; uint8_t v_isSharedCheck_2178_; 
v_k_2157_ = lean_ctor_get(v_x_2156_, 1);
lean_inc(v_k_2157_);
v_v_2158_ = lean_ctor_get(v_x_2156_, 2);
lean_inc(v_v_2158_);
v_l_2159_ = lean_ctor_get(v_x_2156_, 3);
lean_inc(v_l_2159_);
v_r_2160_ = lean_ctor_get(v_x_2156_, 4);
lean_inc(v_r_2160_);
lean_dec_ref_known(v_x_2156_, 5);
v___x_2161_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2154_, v_init_2155_, v_l_2159_);
v_fst_2162_ = lean_ctor_get(v___x_2161_, 0);
lean_inc_n(v_fst_2162_, 2);
v_base_2163_ = lean_ctor_get(v_cs_2154_, 0);
v___x_2164_ = lean_array_get_size(v_base_2163_);
v___x_2165_ = lean_unsigned_to_nat(1u);
v___x_2166_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2166_, 0, v_fst_2162_);
lean_ctor_set(v___x_2166_, 1, v___x_2164_);
lean_ctor_set(v___x_2166_, 2, v___x_2165_);
v___x_2167_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v_base_2163_, v_k_2157_, v___x_2166_, v___x_2161_, v_fst_2162_);
lean_dec_ref_known(v___x_2166_, 3);
lean_dec(v_k_2157_);
v_fst_2168_ = lean_ctor_get(v___x_2167_, 0);
v_snd_2169_ = lean_ctor_get(v___x_2167_, 1);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2167_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2171_ = v___x_2167_;
v_isShared_2172_ = v_isSharedCheck_2178_;
goto v_resetjp_2170_;
}
else
{
lean_inc(v_snd_2169_);
lean_inc(v_fst_2168_);
lean_dec(v___x_2167_);
v___x_2171_ = lean_box(0);
v_isShared_2172_ = v_isSharedCheck_2178_;
goto v_resetjp_2170_;
}
v_resetjp_2170_:
{
lean_object* v___x_2173_; lean_object* v___x_2175_; 
v___x_2173_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_v_2158_, v_snd_2169_);
if (v_isShared_2172_ == 0)
{
lean_ctor_set(v___x_2171_, 1, v___x_2173_);
v___x_2175_ = v___x_2171_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_fst_2168_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v___x_2173_);
v___x_2175_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
v_init_2155_ = v___x_2175_;
v_x_2156_ = v_r_2160_;
goto _start;
}
}
}
else
{
return v_init_2155_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(lean_object* v_init_2179_, lean_object* v_cs_2180_){
_start:
{
lean_object* v_base_2181_; lean_object* v_updates_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v_fst_2186_; lean_object* v_snd_2187_; lean_object* v___x_2188_; uint8_t v___x_2189_; 
v_base_2181_ = lean_ctor_get(v_cs_2180_, 0);
lean_inc_ref(v_base_2181_);
v_updates_2182_ = lean_ctor_get(v_cs_2180_, 1);
lean_inc(v_updates_2182_);
v___x_2183_ = lean_unsigned_to_nat(0u);
v___x_2184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2183_);
lean_ctor_set(v___x_2184_, 1, v_init_2179_);
v___x_2185_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2180_, v___x_2184_, v_updates_2182_);
lean_dec_ref(v_cs_2180_);
v_fst_2186_ = lean_ctor_get(v___x_2185_, 0);
lean_inc(v_fst_2186_);
v_snd_2187_ = lean_ctor_get(v___x_2185_, 1);
lean_inc(v_snd_2187_);
lean_dec_ref(v___x_2185_);
v___x_2188_ = lean_array_get_size(v_base_2181_);
v___x_2189_ = lean_nat_dec_lt(v_fst_2186_, v___x_2188_);
if (v___x_2189_ == 0)
{
lean_dec(v_fst_2186_);
lean_dec_ref(v_base_2181_);
return v_snd_2187_;
}
else
{
size_t v___x_2190_; size_t v___x_2191_; lean_object* v___x_2192_; 
v___x_2190_ = lean_usize_of_nat(v_fst_2186_);
lean_dec(v_fst_2186_);
v___x_2191_ = lean_usize_of_nat(v___x_2188_);
v___x_2192_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_base_2181_, v___x_2190_, v___x_2191_, v_snd_2187_);
lean_dec_ref(v_base_2181_);
return v___x_2192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(lean_object* v_trie_2193_, lean_object* v_result_2194_){
_start:
{
lean_object* v___y_2196_; lean_object* v_val_2197_; lean_object* v___y_2210_; lean_object* v_val_2215_; 
if (lean_ptr_tag(v_trie_2193_) == 3)
{
lean_object* v_v_2218_; lean_object* v___x_2219_; 
v_v_2218_ = lean_ctor_get(v_trie_2193_, 2);
lean_inc(v_v_2218_);
lean_dec_ref_known(v_trie_2193_, 3);
v___x_2219_ = lean_array_push(v_result_2194_, v_v_2218_);
return v___x_2219_;
}
else
{
switch(lean_ptr_tag(v_trie_2193_))
{
case 2:
{
lean_object* v___x_2220_; 
lean_inc_ref(v_trie_2193_);
v___x_2220_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2193_);
v_val_2215_ = v___x_2220_;
goto v___jp_2214_;
}
case 3:
{
lean_object* v___x_2221_; 
lean_inc_ref(v_trie_2193_);
v___x_2221_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2193_);
v_val_2215_ = v___x_2221_;
goto v___jp_2214_;
}
default: 
{
lean_inc_ref(v_trie_2193_);
v_val_2215_ = v_trie_2193_;
goto v___jp_2214_;
}
}
}
v___jp_2195_:
{
switch(lean_ptr_tag(v_val_2197_))
{
case 0:
{
lean_object* v_child_2198_; 
v_child_2198_ = lean_ctor_get(v_val_2197_, 1);
lean_inc_ref(v_child_2198_);
lean_dec_ref_known(v_val_2197_, 2);
v_trie_2193_ = v_child_2198_;
v_result_2194_ = v___y_2196_;
goto _start;
}
case 1:
{
lean_object* v_children_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; uint8_t v___x_2203_; 
v_children_2200_ = lean_ctor_get(v_val_2197_, 1);
lean_inc_ref(v_children_2200_);
lean_dec_ref_known(v_val_2197_, 2);
v___x_2201_ = lean_unsigned_to_nat(0u);
v___x_2202_ = lean_array_get_size(v_children_2200_);
v___x_2203_ = lean_nat_dec_lt(v___x_2201_, v___x_2202_);
if (v___x_2203_ == 0)
{
lean_dec_ref(v_children_2200_);
return v___y_2196_;
}
else
{
size_t v___x_2204_; size_t v___x_2205_; lean_object* v___x_2206_; 
v___x_2204_ = ((size_t)0ULL);
v___x_2205_ = lean_usize_of_nat(v___x_2202_);
v___x_2206_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_children_2200_, v___x_2204_, v___x_2205_, v___y_2196_);
lean_dec_ref(v_children_2200_);
return v___x_2206_;
}
}
case 4:
{
lean_object* v_children_2207_; lean_object* v___x_2208_; 
v_children_2207_ = lean_ctor_get(v_val_2197_, 1);
lean_inc_ref(v_children_2207_);
lean_dec_ref_known(v_val_2197_, 2);
v___x_2208_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(v___y_2196_, v_children_2207_);
return v___x_2208_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2209_:
{
lean_object* v___x_2211_; 
v___x_2211_ = l_Array_append___redArg(v_result_2194_, v___y_2210_);
lean_dec_ref(v___y_2210_);
switch(lean_ptr_tag(v_trie_2193_))
{
case 2:
{
lean_object* v___x_2212_; 
v___x_2212_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2193_);
v___y_2196_ = v___x_2211_;
v_val_2197_ = v___x_2212_;
goto v___jp_2195_;
}
case 3:
{
lean_object* v___x_2213_; 
v___x_2213_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2193_);
v___y_2196_ = v___x_2211_;
v_val_2197_ = v___x_2213_;
goto v___jp_2195_;
}
default: 
{
v___y_2196_ = v___x_2211_;
v_val_2197_ = v_trie_2193_;
goto v___jp_2195_;
}
}
}
v___jp_2214_:
{
if (lean_ptr_tag(v_val_2215_) == 0)
{
lean_object* v___x_2216_; 
lean_dec_ref_known(v_val_2215_, 2);
v___x_2216_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_2210_ = v___x_2216_;
goto v___jp_2209_;
}
else
{
lean_object* v_vs_2217_; 
v_vs_2217_ = lean_ctor_get(v_val_2215_, 0);
lean_inc_ref(v_vs_2217_);
lean_dec_ref(v_val_2215_);
v___y_2210_ = v_vs_2217_;
goto v___jp_2209_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(lean_object* v_as_2222_, size_t v_i_2223_, size_t v_stop_2224_, lean_object* v_b_2225_){
_start:
{
uint8_t v___x_2226_; 
v___x_2226_ = lean_usize_dec_eq(v_i_2223_, v_stop_2224_);
if (v___x_2226_ == 0)
{
lean_object* v___x_2227_; lean_object* v_snd_2228_; lean_object* v___x_2229_; size_t v___x_2230_; size_t v___x_2231_; 
v___x_2227_ = lean_array_uget_borrowed(v_as_2222_, v_i_2223_);
v_snd_2228_ = lean_ctor_get(v___x_2227_, 1);
lean_inc(v_snd_2228_);
v___x_2229_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2228_, v_b_2225_);
v___x_2230_ = ((size_t)1ULL);
v___x_2231_ = lean_usize_add(v_i_2223_, v___x_2230_);
v_i_2223_ = v___x_2231_;
v_b_2225_ = v___x_2229_;
goto _start;
}
else
{
return v_b_2225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg___boxed(lean_object* v_as_2233_, lean_object* v_i_2234_, lean_object* v_stop_2235_, lean_object* v_b_2236_){
_start:
{
size_t v_i_boxed_2237_; size_t v_stop_boxed_2238_; lean_object* v_res_2239_; 
v_i_boxed_2237_ = lean_unbox_usize(v_i_2234_);
lean_dec(v_i_2234_);
v_stop_boxed_2238_ = lean_unbox_usize(v_stop_2235_);
lean_dec(v_stop_2235_);
v_res_2239_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2233_, v_i_boxed_2237_, v_stop_boxed_2238_, v_b_2236_);
lean_dec_ref(v_as_2233_);
return v_res_2239_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg___boxed(lean_object* v_cs_2240_, lean_object* v_init_2241_, lean_object* v_x_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2240_, v_init_2241_, v_x_2242_);
lean_dec_ref(v_cs_2240_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg___boxed(lean_object* v___x_2244_, lean_object* v_k_2245_, lean_object* v_range_2246_, lean_object* v_b_2247_, lean_object* v_i_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v___x_2244_, v_k_2245_, v_range_2246_, v_b_2247_, v_i_2248_);
lean_dec_ref(v_range_2246_);
lean_dec(v_k_2245_);
lean_dec_ref(v___x_2244_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go(lean_object* v_00_u03b1_2250_, lean_object* v_trie_2251_, lean_object* v_result_2252_){
_start:
{
lean_object* v___x_2253_; 
v___x_2253_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_trie_2251_, v_result_2252_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(lean_object* v_00_u03b1_2254_, lean_object* v_as_2255_, size_t v_i_2256_, size_t v_stop_2257_, lean_object* v_b_2258_){
_start:
{
lean_object* v___x_2259_; 
v___x_2259_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2255_, v_i_2256_, v_stop_2257_, v_b_2258_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___boxed(lean_object* v_00_u03b1_2260_, lean_object* v_as_2261_, lean_object* v_i_2262_, lean_object* v_stop_2263_, lean_object* v_b_2264_){
_start:
{
size_t v_i_boxed_2265_; size_t v_stop_boxed_2266_; lean_object* v_res_2267_; 
v_i_boxed_2265_ = lean_unbox_usize(v_i_2262_);
lean_dec(v_i_2262_);
v_stop_boxed_2266_ = lean_unbox_usize(v_stop_2263_);
lean_dec(v_stop_2263_);
v_res_2267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(v_00_u03b1_2260_, v_as_2261_, v_i_boxed_2265_, v_stop_boxed_2266_, v_b_2264_);
lean_dec_ref(v_as_2261_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1(lean_object* v_00_u03b1_2268_, lean_object* v_init_2269_, lean_object* v_cs_2270_){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(v_init_2269_, v_cs_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(lean_object* v_00_u03b1_2272_, lean_object* v___x_2273_, lean_object* v_k_2274_, lean_object* v_range_2275_, lean_object* v_b_2276_, lean_object* v_i_2277_, lean_object* v_hs_2278_, lean_object* v_hl_2279_){
_start:
{
lean_object* v___x_2280_; 
v___x_2280_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v___x_2273_, v_k_2274_, v_range_2275_, v_b_2276_, v_i_2277_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2281_, lean_object* v___x_2282_, lean_object* v_k_2283_, lean_object* v_range_2284_, lean_object* v_b_2285_, lean_object* v_i_2286_, lean_object* v_hs_2287_, lean_object* v_hl_2288_){
_start:
{
lean_object* v_res_2289_; 
v_res_2289_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(v_00_u03b1_2281_, v___x_2282_, v_k_2283_, v_range_2284_, v_b_2285_, v_i_2286_, v_hs_2287_, v_hl_2288_);
lean_dec_ref(v_range_2284_);
lean_dec(v_k_2283_);
lean_dec_ref(v___x_2282_);
return v_res_2289_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(lean_object* v_00_u03b1_2290_, lean_object* v_cs_2291_, lean_object* v_init_2292_, lean_object* v_x_2293_){
_start:
{
lean_object* v___x_2294_; 
v___x_2294_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2291_, v_init_2292_, v_x_2293_);
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2295_, lean_object* v_cs_2296_, lean_object* v_init_2297_, lean_object* v_x_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(v_00_u03b1_2295_, v_cs_2296_, v_init_2297_, v_x_2298_);
lean_dec_ref(v_cs_2296_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(lean_object* v_d_2300_, lean_object* v_k_2301_, lean_object* v_result_2302_){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2300_, v_k_2301_);
if (!lean_is_scalar(v___x_2303_))
{
lean_object* v_val_2304_; lean_object* v___x_2305_; 
v_val_2304_ = lean_ctor_get(v___x_2303_, 0);
lean_inc(v_val_2304_);
lean_dec_ref_known(v___x_2303_, 1);
v___x_2305_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_val_2304_, v_result_2302_);
return v___x_2305_;
}
else
{
return v_result_2302_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg___boxed(lean_object* v_d_2306_, lean_object* v_k_2307_, lean_object* v_result_2308_){
_start:
{
lean_object* v_res_2309_; 
v_res_2309_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2306_, v_k_2307_, v_result_2308_);
lean_dec(v_k_2307_);
lean_dec_ref(v_d_2306_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(lean_object* v_00_u03b1_2310_, lean_object* v_d_2311_, lean_object* v_k_2312_, lean_object* v_result_2313_){
_start:
{
lean_object* v___x_2314_; 
v___x_2314_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2311_, v_k_2312_, v_result_2313_);
return v___x_2314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___boxed(lean_object* v_00_u03b1_2315_, lean_object* v_d_2316_, lean_object* v_k_2317_, lean_object* v_result_2318_){
_start:
{
lean_object* v_res_2319_; 
v_res_2319_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(v_00_u03b1_2315_, v_d_2316_, v_k_2317_, v_result_2318_);
lean_dec(v_k_2317_);
lean_dec_ref(v_d_2316_);
return v_res_2319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(lean_object* v_e_2320_, lean_object* v_result_2321_, lean_object* v_d_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_){
_start:
{
lean_object* v___y_2328_; uint8_t v___y_2329_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2320_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_);
v___y_2328_ = _res.v0;
v___y_2329_ = _res.v1;
}
if (v___y_2329_ == 0)
{
lean_object* v_fst_2330_; lean_object* v_snd_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2340_; 
v_fst_2330_ = lean_ctor_get(v___y_2328_, 0);
v_snd_2331_ = lean_ctor_get(v___y_2328_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v___y_2328_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2333_ = v___y_2328_;
v_isShared_2334_ = v_isSharedCheck_2340_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_snd_2331_);
lean_inc(v_fst_2330_);
lean_dec(v___y_2328_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2340_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2335_; lean_object* v___x_2337_; 
v___x_2335_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2322_, v_fst_2330_, v_result_2321_);
lean_dec(v_fst_2330_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 0, v___x_2335_);
v___x_2337_ = v___x_2333_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2335_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_snd_2331_);
v___x_2337_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
uint8_t v_tag_2338_; 
v_tag_2338_ = 0;
struct lean_results_1 _res = {v___x_2337_, v_tag_2338_};
return _res;
}
}
}
else
{
uint8_t v_tag_2341_; 
lean_dec_ref(v_result_2321_);
v_tag_2341_ = 1;
struct lean_results_1 _res = {v___y_2328_, v_tag_2341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0___boxed(lean_object* v_e_2342_, lean_object* v_result_2343_, lean_object* v_d_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_){
_start:
{
lean_object* v_res_2350_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2342_, v_result_2343_, v_d_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_);
v_res_2350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2350_, 0, _res.v0);
}
lean_dec(v___y_2348_);
lean_dec_ref(v___y_2347_);
lean_dec(v___y_2346_);
lean_dec_ref(v___y_2345_);
lean_dec_ref(v_d_2344_);
return v_res_2350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(lean_object* v_d_2351_, lean_object* v_e_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_){
_start:
{
lean_object* v___y_2359_; lean_object* v___x_2364_; uint8_t v_transparency_2365_; lean_object* v_result_2366_; uint8_t v___x_2367_; uint8_t v___x_2368_; 
v___x_2364_ = l_Lean_Meta_Context_config(v_a_2353_);
v_transparency_2365_ = lean_ctor_get_uint8(v___x_2364_, 9);
lean_dec_ref(v___x_2364_);
v_result_2366_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_2351_);
v___x_2367_ = 2;
v___x_2368_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2365_, v___x_2367_);
if (v___x_2368_ == 0)
{
lean_object* v_keyedConfig_2369_; uint8_t v_trackZetaDelta_2370_; lean_object* v_zetaDeltaSet_2371_; lean_object* v_lctx_2372_; lean_object* v_localInstances_2373_; lean_object* v_defEqCtx_x3f_2374_; lean_object* v_synthPendingDepth_2375_; lean_object* v_customCanUnfoldPredicate_x3f_2376_; uint8_t v_univApprox_2377_; uint8_t v_inTypeClassResolution_2378_; uint8_t v_cacheInferType_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; 
v_keyedConfig_2369_ = lean_ctor_get(v_a_2353_, 0);
v_trackZetaDelta_2370_ = lean_ctor_get_uint8(v_a_2353_, sizeof(void*)*7);
v_zetaDeltaSet_2371_ = lean_ctor_get(v_a_2353_, 1);
v_lctx_2372_ = lean_ctor_get(v_a_2353_, 2);
v_localInstances_2373_ = lean_ctor_get(v_a_2353_, 3);
v_defEqCtx_x3f_2374_ = lean_ctor_get(v_a_2353_, 4);
v_synthPendingDepth_2375_ = lean_ctor_get(v_a_2353_, 5);
v_customCanUnfoldPredicate_x3f_2376_ = lean_ctor_get(v_a_2353_, 6);
v_univApprox_2377_ = lean_ctor_get_uint8(v_a_2353_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2378_ = lean_ctor_get_uint8(v_a_2353_, sizeof(void*)*7 + 2);
v_cacheInferType_2379_ = lean_ctor_get_uint8(v_a_2353_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2369_);
v___x_2380_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2367_, v_keyedConfig_2369_);
lean_inc(v_customCanUnfoldPredicate_x3f_2376_);
lean_inc(v_synthPendingDepth_2375_);
lean_inc(v_defEqCtx_x3f_2374_);
lean_inc_ref(v_localInstances_2373_);
lean_inc_ref(v_lctx_2372_);
lean_inc(v_zetaDeltaSet_2371_);
v___x_2381_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
lean_ctor_set(v___x_2381_, 1, v_zetaDeltaSet_2371_);
lean_ctor_set(v___x_2381_, 2, v_lctx_2372_);
lean_ctor_set(v___x_2381_, 3, v_localInstances_2373_);
lean_ctor_set(v___x_2381_, 4, v_defEqCtx_x3f_2374_);
lean_ctor_set(v___x_2381_, 5, v_synthPendingDepth_2375_);
lean_ctor_set(v___x_2381_, 6, v_customCanUnfoldPredicate_x3f_2376_);
lean_ctor_set_uint8(v___x_2381_, sizeof(void*)*7, v_trackZetaDelta_2370_);
lean_ctor_set_uint8(v___x_2381_, sizeof(void*)*7 + 1, v_univApprox_2377_);
lean_ctor_set_uint8(v___x_2381_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2378_);
lean_ctor_set_uint8(v___x_2381_, sizeof(void*)*7 + 3, v_cacheInferType_2379_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2352_, v_result_2366_, v_d_2351_, v___x_2381_, v_a_2354_, v_a_2355_, v_a_2356_);
v___x_2382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2382_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2381_, 7);
v___y_2359_ = v___x_2382_;
goto v___jp_2358_;
}
else
{
lean_object* v___x_2383_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2352_, v_result_2366_, v_d_2351_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_);
v___x_2383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2383_, 0, _res.v0);
}
v___y_2359_ = v___x_2383_;
goto v___jp_2358_;
}
v___jp_2358_:
{
if (lean_ptr_tag(v___y_2359_) == 0)
{
lean_object* v_a_2360_; uint8_t v_tag_2361_; 
v_a_2360_ = lean_ctor_get(v___y_2359_, 0);
lean_inc(v_a_2360_);
lean_dec_ref_known(v___y_2359_, 1);
v_tag_2361_ = 0;
struct lean_results_1 _res = {v_a_2360_, v_tag_2361_};
return _res;
}
else
{
lean_object* v_a_2362_; uint8_t v_tag_2363_; 
v_a_2362_ = lean_ctor_get(v___y_2359_, 0);
lean_inc(v_a_2362_);
lean_dec_ref_known(v___y_2359_, 1);
v_tag_2363_ = 1;
struct lean_results_1 _res = {v_a_2362_, v_tag_2363_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___boxed(lean_object* v_d_2384_, lean_object* v_e_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_){
_start:
{
lean_object* v_res_2391_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_2384_, v_e_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_);
v_res_2391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2391_, 0, _res.v0);
}
lean_dec(v_a_2389_);
lean_dec_ref(v_a_2388_);
lean_dec(v_a_2387_);
lean_dec_ref(v_a_2386_);
lean_dec_ref(v_d_2384_);
return v_res_2391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getMatchLiberal(lean_object* v_00_u03b1_2392_, lean_object* v_d_2393_, lean_object* v_e_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_){
_start:
{
return l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_2393_, v_e_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___boxed(lean_object* v_00_u03b1_2402_, lean_object* v_d_2403_, lean_object* v_e_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
lean_object* v_res_2410_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getMatchLiberal(v_00_u03b1_2402_, v_d_2403_, v_e_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_);
v_res_2410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2410_, 0, _res.v0);
}
lean_dec(v_a_2408_);
lean_dec_ref(v_a_2407_);
lean_dec(v_a_2406_);
lean_dec_ref(v_a_2405_);
lean_dec_ref(v_d_2403_);
return v_res_2410_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(lean_object* v_skip_2411_, lean_object* v_todo_2412_, lean_object* v_ks_2413_, lean_object* v_i_2414_, lean_object* v_v_2415_, lean_object* v_result_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_){
_start:
{
lean_object* v___x_2422_; uint8_t v___x_2423_; 
v___x_2422_ = lean_array_get_size(v_ks_2413_);
v___x_2423_ = lean_nat_dec_lt(v_i_2414_, v___x_2422_);
if (v___x_2423_ == 0)
{
lean_object* v___x_2424_; uint8_t v___x_2425_; 
lean_dec(v_i_2414_);
v___x_2424_ = lean_unsigned_to_nat(0u);
v___x_2425_ = lean_nat_dec_eq(v_skip_2411_, v___x_2424_);
lean_dec(v_skip_2411_);
if (v___x_2425_ == 0)
{
uint8_t v_tag_2426_; 
lean_dec(v_v_2415_);
lean_dec_ref(v_todo_2412_);
v_tag_2426_ = 0;
struct lean_results_1 _res = {v_result_2416_, v_tag_2426_};
return _res;
}
else
{
lean_object* v___x_2427_; uint8_t v___x_2428_; 
v___x_2427_ = lean_array_get_size(v_todo_2412_);
lean_dec_ref(v_todo_2412_);
v___x_2428_ = lean_nat_dec_eq(v___x_2427_, v___x_2424_);
if (v___x_2428_ == 0)
{
uint8_t v_tag_2429_; 
lean_dec(v_v_2415_);
v_tag_2429_ = 0;
struct lean_results_1 _res = {v_result_2416_, v_tag_2429_};
return _res;
}
else
{
lean_object* v___x_2430_; uint8_t v_tag_2431_; 
v___x_2430_ = lean_array_push(v_result_2416_, v_v_2415_);
v_tag_2431_ = 0;
struct lean_results_1 _res = {v___x_2430_, v_tag_2431_};
return _res;
}
}
}
else
{
lean_object* v_key_2432_; lean_object* v_zero_2433_; uint8_t v_isZero_2434_; 
v_key_2432_ = lean_array_fget_borrowed(v_ks_2413_, v_i_2414_);
v_zero_2433_ = lean_unsigned_to_nat(0u);
v_isZero_2434_ = lean_nat_dec_eq(v_skip_2411_, v_zero_2433_);
if (v_isZero_2434_ == 1)
{
lean_object* v___x_2435_; uint8_t v___x_2436_; 
lean_dec(v_skip_2411_);
v___x_2435_ = lean_array_get_size(v_todo_2412_);
v___x_2436_ = lean_nat_dec_eq(v___x_2435_, v_zero_2433_);
if (v___x_2436_ == 0)
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v_e_2440_; lean_object* v_todo_2441_; lean_object* v___y_2442_; uint8_t v___y_2443_; 
v___x_2437_ = l_Lean_instInhabitedExpr;
v___x_2438_ = lean_unsigned_to_nat(1u);
v___x_2439_ = lean_nat_sub(v___x_2435_, v___x_2438_);
v_e_2440_ = lean_array_get(v___x_2437_, v_todo_2412_, v___x_2439_);
lean_dec(v___x_2439_);
v_todo_2441_ = lean_array_pop(v_todo_2412_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_2440_, v___x_2436_, v___x_2436_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_);
v___y_2442_ = _res.v0;
v___y_2443_ = _res.v1;
}
if (v___y_2443_ == 0)
{
lean_object* v_fst_2444_; lean_object* v_snd_2445_; lean_object* v_result_2447_; lean_object* v___y_2448_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; 
v_fst_2444_ = lean_ctor_get(v___y_2442_, 0);
lean_inc(v_fst_2444_);
v_snd_2445_ = lean_ctor_get(v___y_2442_, 1);
lean_inc(v_snd_2445_);
lean_dec(v___y_2442_);
if (lean_obj_tag(v_fst_2444_) == 0)
{
lean_object* v___x_2458_; lean_object* v___x_2459_; 
lean_dec(v_snd_2445_);
v___x_2458_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2432_);
v___x_2459_ = lean_nat_add(v_i_2414_, v___x_2438_);
lean_dec(v_i_2414_);
v_skip_2411_ = v___x_2458_;
v_todo_2412_ = v_todo_2441_;
v_i_2414_ = v___x_2459_;
goto _start;
}
else
{
lean_object* v___x_2462_; uint8_t v___x_2463_; 
v___x_2462_ = lean_box(0);
v___x_2463_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2432_, v___x_2462_);
if (v___x_2463_ == 0)
{
v_result_2447_ = v_result_2416_;
v___y_2448_ = v_a_2417_;
v___y_2449_ = v_a_2418_;
v___y_2450_ = v_a_2419_;
v___y_2451_ = v_a_2420_;
goto v___jp_2446_;
}
else
{
lean_object* v___x_2464_; lean_object* v___y_2465_; uint8_t v___y_2466_; 
v___x_2464_ = lean_nat_add(v_i_2414_, v___x_2438_);
lean_inc(v_v_2415_);
lean_inc_ref(v_todo_2441_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_zero_2433_, v_todo_2441_, v_ks_2413_, v___x_2464_, v_v_2415_, v_result_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_);
v___y_2465_ = _res.v0;
v___y_2466_ = _res.v1;
}
if (v___y_2466_ == 0)
{
v_result_2447_ = v___y_2465_;
v___y_2448_ = v_a_2417_;
v___y_2449_ = v_a_2418_;
v___y_2450_ = v_a_2419_;
v___y_2451_ = v_a_2420_;
goto v___jp_2446_;
}
else
{
lean_dec(v_snd_2445_);
lean_dec(v_fst_2444_);
lean_dec_ref(v_todo_2441_);
lean_dec(v_v_2415_);
lean_dec(v_i_2414_);
struct lean_results_1 _res = {v___y_2465_, v___y_2466_};
return _res;
}
}
}
v___jp_2446_:
{
uint8_t v___x_2452_; 
v___x_2452_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2432_, v_fst_2444_);
lean_dec(v_fst_2444_);
if (v___x_2452_ == 0)
{
uint8_t v_tag_2453_; 
lean_dec(v_snd_2445_);
lean_dec_ref(v_todo_2441_);
lean_dec(v_v_2415_);
lean_dec(v_i_2414_);
v_tag_2453_ = 0;
struct lean_results_1 _res = {v_result_2447_, v_tag_2453_};
return _res;
}
else
{
lean_object* v___x_2454_; lean_object* v___x_2455_; 
v___x_2454_ = l_Array_append___redArg(v_todo_2441_, v_snd_2445_);
lean_dec(v_snd_2445_);
v___x_2455_ = lean_nat_add(v_i_2414_, v___x_2438_);
lean_dec(v_i_2414_);
v_skip_2411_ = v_zero_2433_;
v_todo_2412_ = v___x_2454_;
v_i_2414_ = v___x_2455_;
v_result_2416_ = v_result_2447_;
v_a_2417_ = v___y_2448_;
v_a_2418_ = v___y_2449_;
v_a_2419_ = v___y_2450_;
v_a_2420_ = v___y_2451_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2467_; 
lean_dec_ref(v_todo_2441_);
lean_dec_ref(v_result_2416_);
lean_dec(v_v_2415_);
lean_dec(v_i_2414_);
v_tag_2467_ = 1;
struct lean_results_1 _res = {v___y_2442_, v_tag_2467_};
return _res;
}
}
else
{
uint8_t v_tag_2468_; 
lean_dec(v_v_2415_);
lean_dec(v_i_2414_);
lean_dec_ref(v_todo_2412_);
v_tag_2468_ = 0;
struct lean_results_1 _res = {v_result_2416_, v_tag_2468_};
return _res;
}
}
else
{
lean_object* v_one_2469_; lean_object* v_n_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; 
v_one_2469_ = lean_unsigned_to_nat(1u);
v_n_2470_ = lean_nat_sub(v_skip_2411_, v_one_2469_);
lean_dec(v_skip_2411_);
v___x_2471_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2432_);
v___x_2472_ = lean_nat_add(v_n_2470_, v___x_2471_);
lean_dec(v___x_2471_);
lean_dec(v_n_2470_);
v___x_2473_ = lean_nat_add(v_i_2414_, v_one_2469_);
lean_dec(v_i_2414_);
v_skip_2411_ = v___x_2472_;
v_i_2414_ = v___x_2473_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg___boxed(lean_object* v_skip_2476_, lean_object* v_todo_2477_, lean_object* v_ks_2478_, lean_object* v_i_2479_, lean_object* v_v_2480_, lean_object* v_result_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_){
_start:
{
lean_object* v_res_2487_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2476_, v_todo_2477_, v_ks_2478_, v_i_2479_, v_v_2480_, v_result_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_);
v_res_2487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2487_, 0, _res.v0);
}
lean_dec(v_a_2485_);
lean_dec_ref(v_a_2484_);
lean_dec(v_a_2483_);
lean_dec_ref(v_a_2482_);
lean_dec_ref(v_ks_2478_);
return v_res_2487_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(lean_object* v_00_u03b1_2488_, lean_object* v_skip_2489_, lean_object* v_todo_2490_, lean_object* v_ks_2491_, lean_object* v_i_2492_, lean_object* v_v_2493_, lean_object* v_result_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2489_, v_todo_2490_, v_ks_2491_, v_i_2492_, v_v_2493_, v_result_2494_, v_a_2495_, v_a_2496_, v_a_2497_, v_a_2498_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___boxed(lean_object* v_00_u03b1_2502_, lean_object* v_skip_2503_, lean_object* v_todo_2504_, lean_object* v_ks_2505_, lean_object* v_i_2506_, lean_object* v_v_2507_, lean_object* v_result_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_){
_start:
{
lean_object* v_res_2514_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(v_00_u03b1_2502_, v_skip_2503_, v_todo_2504_, v_ks_2505_, v_i_2506_, v_v_2507_, v_result_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_);
v_res_2514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2514_, 0, _res.v0);
}
lean_dec(v_a_2512_);
lean_dec_ref(v_a_2511_);
lean_dec(v_a_2510_);
lean_dec_ref(v_a_2509_);
lean_dec_ref(v_ks_2505_);
return v_res_2514_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(lean_object* v_todo_2515_, lean_object* v_as_2516_, size_t v_i_2517_, size_t v_stop_2518_, lean_object* v_b_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_){
_start:
{
uint8_t v___x_2525_; 
v___x_2525_ = lean_usize_dec_eq(v_i_2517_, v_stop_2518_);
if (v___x_2525_ == 0)
{
lean_object* v___x_2526_; lean_object* v_fst_2527_; lean_object* v_snd_2528_; lean_object* v___x_2529_; lean_object* v___y_2530_; uint8_t v___y_2531_; 
v___x_2526_ = lean_array_uget_borrowed(v_as_2516_, v_i_2517_);
v_fst_2527_ = lean_ctor_get(v___x_2526_, 0);
v_snd_2528_ = lean_ctor_get(v___x_2526_, 1);
v___x_2529_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2527_);
lean_inc(v_snd_2528_);
lean_inc_ref(v_todo_2515_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2529_, v_todo_2515_, v_snd_2528_, v_b_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
v___y_2530_ = _res.v0;
v___y_2531_ = _res.v1;
}
if (v___y_2531_ == 0)
{
size_t v___x_2532_; size_t v___x_2533_; 
v___x_2532_ = ((size_t)1ULL);
v___x_2533_ = lean_usize_add(v_i_2517_, v___x_2532_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_2515_, v_as_2516_, v___x_2533_, v_stop_2518_, v___y_2530_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
}
else
{
lean_dec_ref(v_todo_2515_);
struct lean_results_1 _res = {v___y_2530_, v___y_2531_};
return _res;
}
}
else
{
uint8_t v_tag_2536_; 
lean_dec_ref(v_todo_2515_);
v_tag_2536_ = 0;
struct lean_results_1 _res = {v_b_2519_, v_tag_2536_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(lean_object* v___x_2537_, lean_object* v_k_2538_, lean_object* v_todo_2539_, lean_object* v_range_2540_, lean_object* v_b_2541_, lean_object* v_i_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_){
_start:
{
lean_object* v_stop_2548_; lean_object* v_step_2549_; uint8_t v___x_2550_; 
v_stop_2548_ = lean_ctor_get(v_range_2540_, 1);
v_step_2549_ = lean_ctor_get(v_range_2540_, 2);
v___x_2550_ = lean_nat_dec_lt(v_i_2542_, v_stop_2548_);
if (v___x_2550_ == 0)
{
uint8_t v_tag_2551_; 
lean_dec(v_i_2542_);
lean_dec_ref(v_todo_2539_);
v_tag_2551_ = 0;
struct lean_results_1 _res = {v_b_2541_, v_tag_2551_};
return _res;
}
else
{
lean_object* v___x_2552_; lean_object* v_fst_2553_; lean_object* v_snd_2554_; lean_object* v_fst_2555_; lean_object* v_snd_2556_; lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2582_; 
v___x_2552_ = lean_array_fget_borrowed(v___x_2537_, v_i_2542_);
v_fst_2553_ = lean_ctor_get(v___x_2552_, 0);
v_snd_2554_ = lean_ctor_get(v___x_2552_, 1);
v_fst_2555_ = lean_ctor_get(v_b_2541_, 0);
v_snd_2556_ = lean_ctor_get(v_b_2541_, 1);
v_isSharedCheck_2582_ = !lean_is_exclusive(v_b_2541_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2558_ = v_b_2541_;
v_isShared_2559_ = v_isSharedCheck_2582_;
goto v_resetjp_2557_;
}
else
{
lean_inc(v_snd_2556_);
lean_inc(v_fst_2555_);
lean_dec(v_b_2541_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2582_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
uint8_t v___x_2560_; 
v___x_2560_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2538_, v_fst_2553_);
if (v___x_2560_ == 0)
{
lean_object* v___x_2561_; lean_object* v_i_2562_; uint8_t v___x_2563_; 
lean_dec(v_fst_2555_);
v___x_2561_ = lean_unsigned_to_nat(1u);
v_i_2562_ = lean_nat_add(v_i_2542_, v___x_2561_);
v___x_2563_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2538_, v_fst_2553_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; lean_object* v___y_2565_; uint8_t v___y_2566_; 
v___x_2564_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2553_);
lean_inc(v_snd_2554_);
lean_inc_ref(v_todo_2539_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2564_, v_todo_2539_, v_snd_2554_, v_snd_2556_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
v___y_2565_ = _res.v0;
v___y_2566_ = _res.v1;
}
if (v___y_2566_ == 0)
{
lean_object* v___x_2568_; 
if (v_isShared_2559_ == 0)
{
lean_ctor_set(v___x_2558_, 1, v___y_2565_);
lean_ctor_set(v___x_2558_, 0, v_i_2562_);
v___x_2568_ = v___x_2558_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v_i_2562_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v___y_2565_);
v___x_2568_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
lean_object* v___x_2569_; 
v___x_2569_ = lean_nat_add(v_i_2542_, v_step_2549_);
lean_dec(v_i_2542_);
v_b_2541_ = v___x_2568_;
v_i_2542_ = v___x_2569_;
goto _start;
}
}
else
{
uint8_t v_tag_2573_; 
lean_dec(v_i_2562_);
lean_del_object(v___x_2558_);
lean_dec(v_i_2542_);
lean_dec_ref(v_todo_2539_);
v_tag_2573_ = 1;
struct lean_results_1 _res = {v___y_2565_, v_tag_2573_};
return _res;
}
}
else
{
lean_object* v___x_2575_; 
lean_dec(v_i_2542_);
lean_dec_ref(v_todo_2539_);
if (v_isShared_2559_ == 0)
{
lean_ctor_set(v___x_2558_, 0, v_i_2562_);
v___x_2575_ = v___x_2558_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_i_2562_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v_snd_2556_);
v___x_2575_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
uint8_t v_tag_2576_; 
v_tag_2576_ = 0;
struct lean_results_1 _res = {v___x_2575_, v_tag_2576_};
return _res;
}
}
}
else
{
lean_object* v___x_2579_; 
lean_dec(v_i_2542_);
lean_dec_ref(v_todo_2539_);
if (v_isShared_2559_ == 0)
{
v___x_2579_ = v___x_2558_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v_fst_2555_);
lean_ctor_set(v_reuseFailAlloc_2581_, 1, v_snd_2556_);
v___x_2579_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
uint8_t v_tag_2580_; 
v_tag_2580_ = 0;
struct lean_results_1 _res = {v___x_2579_, v_tag_2580_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object* v___x_2583_, lean_object* v_k_2584_, lean_object* v_todo_2585_, lean_object* v_range_2586_, lean_object* v_b_2587_, lean_object* v_i_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_){
_start:
{
lean_object* v_stop_2594_; lean_object* v_step_2595_; uint8_t v___x_2596_; 
v_stop_2594_ = lean_ctor_get(v_range_2586_, 1);
v_step_2595_ = lean_ctor_get(v_range_2586_, 2);
v___x_2596_ = lean_nat_dec_lt(v_i_2588_, v_stop_2594_);
if (v___x_2596_ == 0)
{
uint8_t v_tag_2597_; 
lean_dec_ref(v_todo_2585_);
v_tag_2597_ = 0;
struct lean_results_1 _res = {v_b_2587_, v_tag_2597_};
return _res;
}
else
{
lean_object* v___x_2598_; lean_object* v_fst_2599_; lean_object* v_snd_2600_; lean_object* v_fst_2601_; lean_object* v_snd_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2628_; 
v___x_2598_ = lean_array_fget_borrowed(v___x_2583_, v_i_2588_);
v_fst_2599_ = lean_ctor_get(v___x_2598_, 0);
v_snd_2600_ = lean_ctor_get(v___x_2598_, 1);
v_fst_2601_ = lean_ctor_get(v_b_2587_, 0);
v_snd_2602_ = lean_ctor_get(v_b_2587_, 1);
v_isSharedCheck_2628_ = !lean_is_exclusive(v_b_2587_);
if (v_isSharedCheck_2628_ == 0)
{
v___x_2604_ = v_b_2587_;
v_isShared_2605_ = v_isSharedCheck_2628_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_snd_2602_);
lean_inc(v_fst_2601_);
lean_dec(v_b_2587_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2628_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
uint8_t v___x_2606_; 
v___x_2606_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2584_, v_fst_2599_);
if (v___x_2606_ == 0)
{
lean_object* v___x_2607_; lean_object* v_i_2608_; uint8_t v___x_2609_; 
lean_dec(v_fst_2601_);
v___x_2607_ = lean_unsigned_to_nat(1u);
v_i_2608_ = lean_nat_add(v_i_2588_, v___x_2607_);
v___x_2609_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2584_, v_fst_2599_);
if (v___x_2609_ == 0)
{
lean_object* v___x_2610_; lean_object* v___y_2611_; uint8_t v___y_2612_; 
v___x_2610_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2599_);
lean_inc(v_snd_2600_);
lean_inc_ref(v_todo_2585_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2610_, v_todo_2585_, v_snd_2600_, v_snd_2602_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
v___y_2611_ = _res.v0;
v___y_2612_ = _res.v1;
}
if (v___y_2612_ == 0)
{
lean_object* v___x_2614_; 
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 1, v___y_2611_);
lean_ctor_set(v___x_2604_, 0, v_i_2608_);
v___x_2614_ = v___x_2604_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_i_2608_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v___y_2611_);
v___x_2614_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
lean_object* v___x_2615_; 
v___x_2615_ = lean_nat_add(v_i_2588_, v_step_2595_);
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_2583_, v_k_2584_, v_todo_2585_, v_range_2586_, v___x_2614_, v___x_2615_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
}
}
else
{
uint8_t v_tag_2619_; 
lean_dec(v_i_2608_);
lean_del_object(v___x_2604_);
lean_dec_ref(v_todo_2585_);
v_tag_2619_ = 1;
struct lean_results_1 _res = {v___y_2611_, v_tag_2619_};
return _res;
}
}
else
{
lean_object* v___x_2621_; 
lean_dec_ref(v_todo_2585_);
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 0, v_i_2608_);
v___x_2621_ = v___x_2604_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v_i_2608_);
lean_ctor_set(v_reuseFailAlloc_2623_, 1, v_snd_2602_);
v___x_2621_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
uint8_t v_tag_2622_; 
v_tag_2622_ = 0;
struct lean_results_1 _res = {v___x_2621_, v_tag_2622_};
return _res;
}
}
}
else
{
lean_object* v___x_2625_; 
lean_dec_ref(v_todo_2585_);
if (v_isShared_2605_ == 0)
{
v___x_2625_ = v___x_2604_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2627_; 
v_reuseFailAlloc_2627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2627_, 0, v_fst_2601_);
lean_ctor_set(v_reuseFailAlloc_2627_, 1, v_snd_2602_);
v___x_2625_ = v_reuseFailAlloc_2627_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
uint8_t v_tag_2626_; 
v_tag_2626_ = 0;
struct lean_results_1 _res = {v___x_2625_, v_tag_2626_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(lean_object* v_cs_2629_, lean_object* v_todo_2630_, lean_object* v_init_2631_, lean_object* v_x_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_){
_start:
{
if (!lean_is_scalar(v_x_2632_))
{
lean_object* v_k_2638_; lean_object* v_v_2639_; lean_object* v_l_2640_; lean_object* v_r_2641_; lean_object* v___y_2642_; uint8_t v___y_2643_; 
v_k_2638_ = lean_ctor_get(v_x_2632_, 1);
lean_inc(v_k_2638_);
v_v_2639_ = lean_ctor_get(v_x_2632_, 2);
lean_inc(v_v_2639_);
v_l_2640_ = lean_ctor_get(v_x_2632_, 3);
lean_inc(v_l_2640_);
v_r_2641_ = lean_ctor_get(v_x_2632_, 4);
lean_inc(v_r_2641_);
lean_dec_ref_known(v_x_2632_, 5);
lean_inc_ref(v_todo_2630_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_2629_, v_todo_2630_, v_init_2631_, v_l_2640_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
v___y_2642_ = _res.v0;
v___y_2643_ = _res.v1;
}
if (v___y_2643_ == 0)
{
lean_object* v_fst_2644_; lean_object* v_base_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___y_2649_; uint8_t v___y_2650_; 
v_fst_2644_ = lean_ctor_get(v___y_2642_, 0);
lean_inc_n(v_fst_2644_, 2);
v_base_2645_ = lean_ctor_get(v_cs_2629_, 0);
v___x_2646_ = lean_array_get_size(v_base_2645_);
v___x_2647_ = lean_unsigned_to_nat(1u);
v___x_2648_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2648_, 0, v_fst_2644_);
lean_ctor_set(v___x_2648_, 1, v___x_2646_);
lean_ctor_set(v___x_2648_, 2, v___x_2647_);
lean_inc_ref(v_todo_2630_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_base_2645_, v_k_2638_, v_todo_2630_, v___x_2648_, v___y_2642_, v_fst_2644_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
v___y_2649_ = _res.v0;
v___y_2650_ = _res.v1;
}
lean_dec(v_fst_2644_);
lean_dec_ref_known(v___x_2648_, 3);
if (v___y_2650_ == 0)
{
lean_object* v_fst_2651_; lean_object* v_snd_2652_; lean_object* v___x_2654_; uint8_t v_isShared_2655_; uint8_t v_isSharedCheck_2665_; 
v_fst_2651_ = lean_ctor_get(v___y_2649_, 0);
v_snd_2652_ = lean_ctor_get(v___y_2649_, 1);
v_isSharedCheck_2665_ = !lean_is_exclusive(v___y_2649_);
if (v_isSharedCheck_2665_ == 0)
{
v___x_2654_ = v___y_2649_;
v_isShared_2655_ = v_isSharedCheck_2665_;
goto v_resetjp_2653_;
}
else
{
lean_inc(v_snd_2652_);
lean_inc(v_fst_2651_);
lean_dec(v___y_2649_);
v___x_2654_ = lean_box(0);
v_isShared_2655_ = v_isSharedCheck_2665_;
goto v_resetjp_2653_;
}
v_resetjp_2653_:
{
lean_object* v___x_2656_; lean_object* v___y_2657_; uint8_t v___y_2658_; 
v___x_2656_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_2638_);
lean_dec(v_k_2638_);
lean_inc_ref(v_todo_2630_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2656_, v_todo_2630_, v_v_2639_, v_snd_2652_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
v___y_2657_ = _res.v0;
v___y_2658_ = _res.v1;
}
if (v___y_2658_ == 0)
{
lean_object* v___x_2660_; 
if (v_isShared_2655_ == 0)
{
lean_ctor_set(v___x_2654_, 1, v___y_2657_);
v___x_2660_ = v___x_2654_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_fst_2651_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v___y_2657_);
v___x_2660_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
v_init_2631_ = v___x_2660_;
v_x_2632_ = v_r_2641_;
goto _start;
}
}
else
{
uint8_t v_tag_2664_; 
lean_del_object(v___x_2654_);
lean_dec(v_fst_2651_);
lean_dec(v_r_2641_);
lean_dec_ref(v_todo_2630_);
v_tag_2664_ = 1;
struct lean_results_1 _res = {v___y_2657_, v_tag_2664_};
return _res;
}
}
}
else
{
lean_dec(v_r_2641_);
lean_dec(v_v_2639_);
lean_dec(v_k_2638_);
lean_dec_ref(v_todo_2630_);
struct lean_results_1 _res = {v___y_2649_, v___y_2650_};
return _res;
}
}
else
{
lean_dec(v_r_2641_);
lean_dec(v_v_2639_);
lean_dec(v_k_2638_);
lean_dec_ref(v_todo_2630_);
struct lean_results_1 _res = {v___y_2642_, v___y_2643_};
return _res;
}
}
else
{
uint8_t v_tag_2666_; 
lean_dec_ref(v_todo_2630_);
v_tag_2666_ = 0;
struct lean_results_1 _res = {v_init_2631_, v_tag_2666_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(lean_object* v_cs_2667_, lean_object* v_todo_2668_, lean_object* v_init_2669_, lean_object* v_x_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
if (!lean_is_scalar(v_x_2670_))
{
lean_object* v_k_2676_; lean_object* v_v_2677_; lean_object* v_l_2678_; lean_object* v_r_2679_; lean_object* v___y_2680_; uint8_t v___y_2681_; 
v_k_2676_ = lean_ctor_get(v_x_2670_, 1);
lean_inc(v_k_2676_);
v_v_2677_ = lean_ctor_get(v_x_2670_, 2);
lean_inc(v_v_2677_);
v_l_2678_ = lean_ctor_get(v_x_2670_, 3);
lean_inc(v_l_2678_);
v_r_2679_ = lean_ctor_get(v_x_2670_, 4);
lean_inc(v_r_2679_);
lean_dec_ref_known(v_x_2670_, 5);
lean_inc_ref(v_todo_2668_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_2667_, v_todo_2668_, v_init_2669_, v_l_2678_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
v___y_2680_ = _res.v0;
v___y_2681_ = _res.v1;
}
if (v___y_2681_ == 0)
{
lean_object* v_fst_2682_; lean_object* v_base_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___y_2687_; uint8_t v___y_2688_; 
v_fst_2682_ = lean_ctor_get(v___y_2680_, 0);
lean_inc_n(v_fst_2682_, 2);
v_base_2683_ = lean_ctor_get(v_cs_2667_, 0);
v___x_2684_ = lean_array_get_size(v_base_2683_);
v___x_2685_ = lean_unsigned_to_nat(1u);
v___x_2686_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2686_, 0, v_fst_2682_);
lean_ctor_set(v___x_2686_, 1, v___x_2684_);
lean_ctor_set(v___x_2686_, 2, v___x_2685_);
lean_inc_ref(v_todo_2668_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_base_2683_, v_k_2676_, v_todo_2668_, v___x_2686_, v___y_2680_, v_fst_2682_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
v___y_2687_ = _res.v0;
v___y_2688_ = _res.v1;
}
lean_dec(v_fst_2682_);
lean_dec_ref_known(v___x_2686_, 3);
if (v___y_2688_ == 0)
{
lean_object* v_fst_2689_; lean_object* v_snd_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2703_; 
v_fst_2689_ = lean_ctor_get(v___y_2687_, 0);
v_snd_2690_ = lean_ctor_get(v___y_2687_, 1);
v_isSharedCheck_2703_ = !lean_is_exclusive(v___y_2687_);
if (v_isSharedCheck_2703_ == 0)
{
v___x_2692_ = v___y_2687_;
v_isShared_2693_ = v_isSharedCheck_2703_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_snd_2690_);
lean_inc(v_fst_2689_);
lean_dec(v___y_2687_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2703_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; 
v___x_2694_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_2676_);
lean_dec(v_k_2676_);
lean_inc_ref(v_todo_2668_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2694_, v_todo_2668_, v_v_2677_, v_snd_2690_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
if (v___y_2696_ == 0)
{
lean_object* v___x_2698_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 1, v___y_2695_);
v___x_2698_ = v___x_2692_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_fst_2689_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v___y_2695_);
v___x_2698_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_2667_, v_todo_2668_, v___x_2698_, v_r_2679_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
}
}
else
{
uint8_t v_tag_2702_; 
lean_del_object(v___x_2692_);
lean_dec(v_fst_2689_);
lean_dec(v_r_2679_);
lean_dec_ref(v_todo_2668_);
v_tag_2702_ = 1;
struct lean_results_1 _res = {v___y_2695_, v_tag_2702_};
return _res;
}
}
}
else
{
lean_dec(v_r_2679_);
lean_dec(v_v_2677_);
lean_dec(v_k_2676_);
lean_dec_ref(v_todo_2668_);
struct lean_results_1 _res = {v___y_2687_, v___y_2688_};
return _res;
}
}
else
{
lean_dec(v_r_2679_);
lean_dec(v_v_2677_);
lean_dec(v_k_2676_);
lean_dec_ref(v_todo_2668_);
struct lean_results_1 _res = {v___y_2680_, v___y_2681_};
return _res;
}
}
else
{
uint8_t v_tag_2704_; 
lean_dec_ref(v_todo_2668_);
v_tag_2704_ = 0;
struct lean_results_1 _res = {v_init_2669_, v_tag_2704_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object* v_todo_2705_, lean_object* v_init_2706_, lean_object* v_cs_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v_base_2713_; lean_object* v_updates_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___y_2717_; uint8_t v___y_2718_; 
v_base_2713_ = lean_ctor_get(v_cs_2707_, 0);
lean_inc_ref(v_base_2713_);
v_updates_2714_ = lean_ctor_get(v_cs_2707_, 1);
lean_inc(v_updates_2714_);
v___x_2715_ = lean_unsigned_to_nat(0u);
v___x_2716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2715_);
lean_ctor_set(v___x_2716_, 1, v_init_2706_);
lean_inc_ref(v_todo_2705_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_2707_, v_todo_2705_, v___x_2716_, v_updates_2714_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2717_ = _res.v0;
v___y_2718_ = _res.v1;
}
lean_dec_ref(v_cs_2707_);
if (v___y_2718_ == 0)
{
lean_object* v_fst_2719_; lean_object* v_snd_2720_; lean_object* v___x_2721_; uint8_t v___x_2722_; 
v_fst_2719_ = lean_ctor_get(v___y_2717_, 0);
lean_inc(v_fst_2719_);
v_snd_2720_ = lean_ctor_get(v___y_2717_, 1);
lean_inc(v_snd_2720_);
lean_dec(v___y_2717_);
v___x_2721_ = lean_array_get_size(v_base_2713_);
v___x_2722_ = lean_nat_dec_lt(v_fst_2719_, v___x_2721_);
if (v___x_2722_ == 0)
{
uint8_t v_tag_2723_; 
lean_dec(v_fst_2719_);
lean_dec_ref(v_base_2713_);
lean_dec_ref(v_todo_2705_);
v_tag_2723_ = 0;
struct lean_results_1 _res = {v_snd_2720_, v_tag_2723_};
return _res;
}
else
{
size_t v___x_2724_; size_t v___x_2725_; lean_object* v___y_2726_; uint8_t v___y_2727_; 
v___x_2724_ = lean_usize_of_nat(v_fst_2719_);
lean_dec(v_fst_2719_);
v___x_2725_ = lean_usize_of_nat(v___x_2721_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_2705_, v_base_2713_, v___x_2724_, v___x_2725_, v_snd_2720_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_);
v___y_2726_ = _res.v0;
v___y_2727_ = _res.v1;
}
lean_dec_ref(v_base_2713_);
struct lean_results_1 _res = {v___y_2726_, v___y_2727_};
return _res;
}
}
else
{
uint8_t v_tag_2728_; 
lean_dec_ref(v_base_2713_);
lean_dec_ref(v_todo_2705_);
v_tag_2728_ = 1;
struct lean_results_1 _res = {v___y_2717_, v_tag_2728_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(lean_object* v_n_2729_, lean_object* v_todo_2730_, lean_object* v_as_2731_, size_t v_i_2732_, size_t v_stop_2733_, lean_object* v_b_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_){
_start:
{
uint8_t v___x_2740_; 
v___x_2740_ = lean_usize_dec_eq(v_i_2732_, v_stop_2733_);
if (v___x_2740_ == 0)
{
lean_object* v___x_2741_; lean_object* v_fst_2742_; lean_object* v_snd_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___y_2746_; uint8_t v___y_2747_; 
v___x_2741_ = lean_array_uget_borrowed(v_as_2731_, v_i_2732_);
v_fst_2742_ = lean_ctor_get(v___x_2741_, 0);
v_snd_2743_ = lean_ctor_get(v___x_2741_, 1);
v___x_2744_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2742_);
v___x_2745_ = lean_nat_add(v_n_2729_, v___x_2744_);
lean_dec(v___x_2744_);
lean_inc(v_snd_2743_);
lean_inc_ref(v_todo_2730_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2745_, v_todo_2730_, v_snd_2743_, v_b_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_);
v___y_2746_ = _res.v0;
v___y_2747_ = _res.v1;
}
if (v___y_2747_ == 0)
{
size_t v___x_2748_; size_t v___x_2749_; 
v___x_2748_ = ((size_t)1ULL);
v___x_2749_ = lean_usize_add(v_i_2732_, v___x_2748_);
v_i_2732_ = v___x_2749_;
v_b_2734_ = v___y_2746_;
goto _start;
}
else
{
lean_dec_ref(v_todo_2730_);
struct lean_results_1 _res = {v___y_2746_, v___y_2747_};
return _res;
}
}
else
{
uint8_t v_tag_2752_; 
lean_dec_ref(v_todo_2730_);
v_tag_2752_ = 0;
struct lean_results_1 _res = {v_b_2734_, v_tag_2752_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(lean_object* v_n_2753_, lean_object* v_todo_2754_, lean_object* v_as_2755_, size_t v_i_2756_, size_t v_stop_2757_, lean_object* v_b_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_){
_start:
{
uint8_t v___x_2764_; 
v___x_2764_ = lean_usize_dec_eq(v_i_2756_, v_stop_2757_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2765_; lean_object* v_fst_2766_; lean_object* v_snd_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___y_2770_; uint8_t v___y_2771_; 
v___x_2765_ = lean_array_uget_borrowed(v_as_2755_, v_i_2756_);
v_fst_2766_ = lean_ctor_get(v___x_2765_, 0);
v_snd_2767_ = lean_ctor_get(v___x_2765_, 1);
v___x_2768_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2766_);
v___x_2769_ = lean_nat_add(v_n_2753_, v___x_2768_);
lean_dec(v___x_2768_);
lean_inc(v_snd_2767_);
lean_inc_ref(v_todo_2754_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2769_, v_todo_2754_, v_snd_2767_, v_b_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
v___y_2770_ = _res.v0;
v___y_2771_ = _res.v1;
}
if (v___y_2771_ == 0)
{
size_t v___x_2772_; size_t v___x_2773_; 
v___x_2772_ = ((size_t)1ULL);
v___x_2773_ = lean_usize_add(v_i_2756_, v___x_2772_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_2753_, v_todo_2754_, v_as_2755_, v___x_2773_, v_stop_2757_, v___y_2770_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
}
else
{
lean_dec_ref(v_todo_2754_);
struct lean_results_1 _res = {v___y_2770_, v___y_2771_};
return _res;
}
}
else
{
uint8_t v_tag_2776_; 
lean_dec_ref(v_todo_2754_);
v_tag_2776_ = 0;
struct lean_results_1 _res = {v_b_2758_, v_tag_2776_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(lean_object* v___x_2777_, lean_object* v_k_2778_, lean_object* v_n_2779_, lean_object* v_todo_2780_, lean_object* v_range_2781_, lean_object* v_b_2782_, lean_object* v_i_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
lean_object* v_stop_2789_; lean_object* v_step_2790_; uint8_t v___x_2791_; 
v_stop_2789_ = lean_ctor_get(v_range_2781_, 1);
v_step_2790_ = lean_ctor_get(v_range_2781_, 2);
v___x_2791_ = lean_nat_dec_lt(v_i_2783_, v_stop_2789_);
if (v___x_2791_ == 0)
{
uint8_t v_tag_2792_; 
lean_dec(v_i_2783_);
lean_dec_ref(v_todo_2780_);
v_tag_2792_ = 0;
struct lean_results_1 _res = {v_b_2782_, v_tag_2792_};
return _res;
}
else
{
lean_object* v___x_2793_; lean_object* v_fst_2794_; lean_object* v_snd_2795_; lean_object* v_fst_2796_; lean_object* v_snd_2797_; lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2824_; 
v___x_2793_ = lean_array_fget_borrowed(v___x_2777_, v_i_2783_);
v_fst_2794_ = lean_ctor_get(v___x_2793_, 0);
v_snd_2795_ = lean_ctor_get(v___x_2793_, 1);
v_fst_2796_ = lean_ctor_get(v_b_2782_, 0);
v_snd_2797_ = lean_ctor_get(v_b_2782_, 1);
v_isSharedCheck_2824_ = !lean_is_exclusive(v_b_2782_);
if (v_isSharedCheck_2824_ == 0)
{
v___x_2799_ = v_b_2782_;
v_isShared_2800_ = v_isSharedCheck_2824_;
goto v_resetjp_2798_;
}
else
{
lean_inc(v_snd_2797_);
lean_inc(v_fst_2796_);
lean_dec(v_b_2782_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2824_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
uint8_t v___x_2801_; 
v___x_2801_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2778_, v_fst_2794_);
if (v___x_2801_ == 0)
{
lean_object* v___x_2802_; lean_object* v_i_2803_; uint8_t v___x_2804_; 
lean_dec(v_fst_2796_);
v___x_2802_ = lean_unsigned_to_nat(1u);
v_i_2803_ = lean_nat_add(v_i_2783_, v___x_2802_);
v___x_2804_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2778_, v_fst_2794_);
if (v___x_2804_ == 0)
{
lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___y_2807_; uint8_t v___y_2808_; 
v___x_2805_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2794_);
v___x_2806_ = lean_nat_add(v_n_2779_, v___x_2805_);
lean_dec(v___x_2805_);
lean_inc(v_snd_2795_);
lean_inc_ref(v_todo_2780_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2806_, v_todo_2780_, v_snd_2795_, v_snd_2797_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_);
v___y_2807_ = _res.v0;
v___y_2808_ = _res.v1;
}
if (v___y_2808_ == 0)
{
lean_object* v___x_2810_; 
if (v_isShared_2800_ == 0)
{
lean_ctor_set(v___x_2799_, 1, v___y_2807_);
lean_ctor_set(v___x_2799_, 0, v_i_2803_);
v___x_2810_ = v___x_2799_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2814_; 
v_reuseFailAlloc_2814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2814_, 0, v_i_2803_);
lean_ctor_set(v_reuseFailAlloc_2814_, 1, v___y_2807_);
v___x_2810_ = v_reuseFailAlloc_2814_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
lean_object* v___x_2811_; 
v___x_2811_ = lean_nat_add(v_i_2783_, v_step_2790_);
lean_dec(v_i_2783_);
v_b_2782_ = v___x_2810_;
v_i_2783_ = v___x_2811_;
goto _start;
}
}
else
{
uint8_t v_tag_2815_; 
lean_dec(v_i_2803_);
lean_del_object(v___x_2799_);
lean_dec(v_i_2783_);
lean_dec_ref(v_todo_2780_);
v_tag_2815_ = 1;
struct lean_results_1 _res = {v___y_2807_, v_tag_2815_};
return _res;
}
}
else
{
lean_object* v___x_2817_; 
lean_dec(v_i_2783_);
lean_dec_ref(v_todo_2780_);
if (v_isShared_2800_ == 0)
{
lean_ctor_set(v___x_2799_, 0, v_i_2803_);
v___x_2817_ = v___x_2799_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_i_2803_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v_snd_2797_);
v___x_2817_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
uint8_t v_tag_2818_; 
v_tag_2818_ = 0;
struct lean_results_1 _res = {v___x_2817_, v_tag_2818_};
return _res;
}
}
}
else
{
lean_object* v___x_2821_; 
lean_dec(v_i_2783_);
lean_dec_ref(v_todo_2780_);
if (v_isShared_2800_ == 0)
{
v___x_2821_ = v___x_2799_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v_fst_2796_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_snd_2797_);
v___x_2821_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
uint8_t v_tag_2822_; 
v_tag_2822_ = 0;
struct lean_results_1 _res = {v___x_2821_, v_tag_2822_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(lean_object* v___x_2825_, lean_object* v_k_2826_, lean_object* v_n_2827_, lean_object* v_todo_2828_, lean_object* v_range_2829_, lean_object* v_b_2830_, lean_object* v_i_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_){
_start:
{
lean_object* v_stop_2837_; lean_object* v_step_2838_; uint8_t v___x_2839_; 
v_stop_2837_ = lean_ctor_get(v_range_2829_, 1);
v_step_2838_ = lean_ctor_get(v_range_2829_, 2);
v___x_2839_ = lean_nat_dec_lt(v_i_2831_, v_stop_2837_);
if (v___x_2839_ == 0)
{
uint8_t v_tag_2840_; 
lean_dec_ref(v_todo_2828_);
v_tag_2840_ = 0;
struct lean_results_1 _res = {v_b_2830_, v_tag_2840_};
return _res;
}
else
{
lean_object* v___x_2841_; lean_object* v_fst_2842_; lean_object* v_snd_2843_; lean_object* v_fst_2844_; lean_object* v_snd_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2872_; 
v___x_2841_ = lean_array_fget_borrowed(v___x_2825_, v_i_2831_);
v_fst_2842_ = lean_ctor_get(v___x_2841_, 0);
v_snd_2843_ = lean_ctor_get(v___x_2841_, 1);
v_fst_2844_ = lean_ctor_get(v_b_2830_, 0);
v_snd_2845_ = lean_ctor_get(v_b_2830_, 1);
v_isSharedCheck_2872_ = !lean_is_exclusive(v_b_2830_);
if (v_isSharedCheck_2872_ == 0)
{
v___x_2847_ = v_b_2830_;
v_isShared_2848_ = v_isSharedCheck_2872_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_snd_2845_);
lean_inc(v_fst_2844_);
lean_dec(v_b_2830_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2872_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
uint8_t v___x_2849_; 
v___x_2849_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2826_, v_fst_2842_);
if (v___x_2849_ == 0)
{
lean_object* v___x_2850_; lean_object* v_i_2851_; uint8_t v___x_2852_; 
lean_dec(v_fst_2844_);
v___x_2850_ = lean_unsigned_to_nat(1u);
v_i_2851_ = lean_nat_add(v_i_2831_, v___x_2850_);
v___x_2852_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2826_, v_fst_2842_);
if (v___x_2852_ == 0)
{
lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___y_2855_; uint8_t v___y_2856_; 
v___x_2853_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2842_);
v___x_2854_ = lean_nat_add(v_n_2827_, v___x_2853_);
lean_dec(v___x_2853_);
lean_inc(v_snd_2843_);
lean_inc_ref(v_todo_2828_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2854_, v_todo_2828_, v_snd_2843_, v_snd_2845_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_);
v___y_2855_ = _res.v0;
v___y_2856_ = _res.v1;
}
if (v___y_2856_ == 0)
{
lean_object* v___x_2858_; 
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 1, v___y_2855_);
lean_ctor_set(v___x_2847_, 0, v_i_2851_);
v___x_2858_ = v___x_2847_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_i_2851_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v___y_2855_);
v___x_2858_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
lean_object* v___x_2859_; 
v___x_2859_ = lean_nat_add(v_i_2831_, v_step_2838_);
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_2825_, v_k_2826_, v_n_2827_, v_todo_2828_, v_range_2829_, v___x_2858_, v___x_2859_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_);
}
}
else
{
uint8_t v_tag_2863_; 
lean_dec(v_i_2851_);
lean_del_object(v___x_2847_);
lean_dec_ref(v_todo_2828_);
v_tag_2863_ = 1;
struct lean_results_1 _res = {v___y_2855_, v_tag_2863_};
return _res;
}
}
else
{
lean_object* v___x_2865_; 
lean_dec_ref(v_todo_2828_);
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 0, v_i_2851_);
v___x_2865_ = v___x_2847_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v_i_2851_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_snd_2845_);
v___x_2865_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
uint8_t v_tag_2866_; 
v_tag_2866_ = 0;
struct lean_results_1 _res = {v___x_2865_, v_tag_2866_};
return _res;
}
}
}
else
{
lean_object* v___x_2869_; 
lean_dec_ref(v_todo_2828_);
if (v_isShared_2848_ == 0)
{
v___x_2869_ = v___x_2847_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v_fst_2844_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v_snd_2845_);
v___x_2869_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
uint8_t v_tag_2870_; 
v_tag_2870_ = 0;
struct lean_results_1 _res = {v___x_2869_, v_tag_2870_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(lean_object* v_cs_2873_, lean_object* v_n_2874_, lean_object* v_todo_2875_, lean_object* v_init_2876_, lean_object* v_x_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_){
_start:
{
if (!lean_is_scalar(v_x_2877_))
{
lean_object* v_k_2883_; lean_object* v_v_2884_; lean_object* v_l_2885_; lean_object* v_r_2886_; lean_object* v___y_2887_; uint8_t v___y_2888_; 
v_k_2883_ = lean_ctor_get(v_x_2877_, 1);
lean_inc(v_k_2883_);
v_v_2884_ = lean_ctor_get(v_x_2877_, 2);
lean_inc(v_v_2884_);
v_l_2885_ = lean_ctor_get(v_x_2877_, 3);
lean_inc(v_l_2885_);
v_r_2886_ = lean_ctor_get(v_x_2877_, 4);
lean_inc(v_r_2886_);
lean_dec_ref_known(v_x_2877_, 5);
lean_inc_ref(v_todo_2875_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_2873_, v_n_2874_, v_todo_2875_, v_init_2876_, v_l_2885_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_);
v___y_2887_ = _res.v0;
v___y_2888_ = _res.v1;
}
if (v___y_2888_ == 0)
{
lean_object* v_fst_2889_; lean_object* v_base_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___y_2894_; uint8_t v___y_2895_; 
v_fst_2889_ = lean_ctor_get(v___y_2887_, 0);
lean_inc_n(v_fst_2889_, 2);
v_base_2890_ = lean_ctor_get(v_cs_2873_, 0);
v___x_2891_ = lean_array_get_size(v_base_2890_);
v___x_2892_ = lean_unsigned_to_nat(1u);
v___x_2893_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2893_, 0, v_fst_2889_);
lean_ctor_set(v___x_2893_, 1, v___x_2891_);
lean_ctor_set(v___x_2893_, 2, v___x_2892_);
lean_inc_ref(v_todo_2875_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v_base_2890_, v_k_2883_, v_n_2874_, v_todo_2875_, v___x_2893_, v___y_2887_, v_fst_2889_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_);
v___y_2894_ = _res.v0;
v___y_2895_ = _res.v1;
}
lean_dec(v_fst_2889_);
lean_dec_ref_known(v___x_2893_, 3);
if (v___y_2895_ == 0)
{
lean_object* v_fst_2896_; lean_object* v_snd_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2911_; 
v_fst_2896_ = lean_ctor_get(v___y_2894_, 0);
v_snd_2897_ = lean_ctor_get(v___y_2894_, 1);
v_isSharedCheck_2911_ = !lean_is_exclusive(v___y_2894_);
if (v_isSharedCheck_2911_ == 0)
{
v___x_2899_ = v___y_2894_;
v_isShared_2900_ = v_isSharedCheck_2911_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_snd_2897_);
lean_inc(v_fst_2896_);
lean_dec(v___y_2894_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2911_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; 
v___x_2901_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_2883_);
lean_dec(v_k_2883_);
v___x_2902_ = lean_nat_add(v_n_2874_, v___x_2901_);
lean_dec(v___x_2901_);
lean_inc_ref(v_todo_2875_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2902_, v_todo_2875_, v_v_2884_, v_snd_2897_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
if (v___y_2904_ == 0)
{
lean_object* v___x_2906_; 
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 1, v___y_2903_);
v___x_2906_ = v___x_2899_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_fst_2896_);
lean_ctor_set(v_reuseFailAlloc_2909_, 1, v___y_2903_);
v___x_2906_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
v_init_2876_ = v___x_2906_;
v_x_2877_ = v_r_2886_;
goto _start;
}
}
else
{
uint8_t v_tag_2910_; 
lean_del_object(v___x_2899_);
lean_dec(v_fst_2896_);
lean_dec(v_r_2886_);
lean_dec_ref(v_todo_2875_);
v_tag_2910_ = 1;
struct lean_results_1 _res = {v___y_2903_, v_tag_2910_};
return _res;
}
}
}
else
{
lean_dec(v_r_2886_);
lean_dec(v_v_2884_);
lean_dec(v_k_2883_);
lean_dec_ref(v_todo_2875_);
struct lean_results_1 _res = {v___y_2894_, v___y_2895_};
return _res;
}
}
else
{
lean_dec(v_r_2886_);
lean_dec(v_v_2884_);
lean_dec(v_k_2883_);
lean_dec_ref(v_todo_2875_);
struct lean_results_1 _res = {v___y_2887_, v___y_2888_};
return _res;
}
}
else
{
uint8_t v_tag_2912_; 
lean_dec_ref(v_todo_2875_);
v_tag_2912_ = 0;
struct lean_results_1 _res = {v_init_2876_, v_tag_2912_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(lean_object* v_cs_2913_, lean_object* v_n_2914_, lean_object* v_todo_2915_, lean_object* v_init_2916_, lean_object* v_x_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_){
_start:
{
if (!lean_is_scalar(v_x_2917_))
{
lean_object* v_k_2923_; lean_object* v_v_2924_; lean_object* v_l_2925_; lean_object* v_r_2926_; lean_object* v___y_2927_; uint8_t v___y_2928_; 
v_k_2923_ = lean_ctor_get(v_x_2917_, 1);
lean_inc(v_k_2923_);
v_v_2924_ = lean_ctor_get(v_x_2917_, 2);
lean_inc(v_v_2924_);
v_l_2925_ = lean_ctor_get(v_x_2917_, 3);
lean_inc(v_l_2925_);
v_r_2926_ = lean_ctor_get(v_x_2917_, 4);
lean_inc(v_r_2926_);
lean_dec_ref_known(v_x_2917_, 5);
lean_inc_ref(v_todo_2915_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_2913_, v_n_2914_, v_todo_2915_, v_init_2916_, v_l_2925_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
v___y_2927_ = _res.v0;
v___y_2928_ = _res.v1;
}
if (v___y_2928_ == 0)
{
lean_object* v_fst_2929_; lean_object* v_base_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___y_2934_; uint8_t v___y_2935_; 
v_fst_2929_ = lean_ctor_get(v___y_2927_, 0);
lean_inc_n(v_fst_2929_, 2);
v_base_2930_ = lean_ctor_get(v_cs_2913_, 0);
v___x_2931_ = lean_array_get_size(v_base_2930_);
v___x_2932_ = lean_unsigned_to_nat(1u);
v___x_2933_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2933_, 0, v_fst_2929_);
lean_ctor_set(v___x_2933_, 1, v___x_2931_);
lean_ctor_set(v___x_2933_, 2, v___x_2932_);
lean_inc_ref(v_todo_2915_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v_base_2930_, v_k_2923_, v_n_2914_, v_todo_2915_, v___x_2933_, v___y_2927_, v_fst_2929_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
v___y_2934_ = _res.v0;
v___y_2935_ = _res.v1;
}
lean_dec(v_fst_2929_);
lean_dec_ref_known(v___x_2933_, 3);
if (v___y_2935_ == 0)
{
lean_object* v_fst_2936_; lean_object* v_snd_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_2951_; 
v_fst_2936_ = lean_ctor_get(v___y_2934_, 0);
v_snd_2937_ = lean_ctor_get(v___y_2934_, 1);
v_isSharedCheck_2951_ = !lean_is_exclusive(v___y_2934_);
if (v_isSharedCheck_2951_ == 0)
{
v___x_2939_ = v___y_2934_;
v_isShared_2940_ = v_isSharedCheck_2951_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_snd_2937_);
lean_inc(v_fst_2936_);
lean_dec(v___y_2934_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_2951_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___y_2943_; uint8_t v___y_2944_; 
v___x_2941_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_2923_);
lean_dec(v_k_2923_);
v___x_2942_ = lean_nat_add(v_n_2914_, v___x_2941_);
lean_dec(v___x_2941_);
lean_inc_ref(v_todo_2915_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2942_, v_todo_2915_, v_v_2924_, v_snd_2937_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
v___y_2943_ = _res.v0;
v___y_2944_ = _res.v1;
}
if (v___y_2944_ == 0)
{
lean_object* v___x_2946_; 
if (v_isShared_2940_ == 0)
{
lean_ctor_set(v___x_2939_, 1, v___y_2943_);
v___x_2946_ = v___x_2939_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_fst_2936_);
lean_ctor_set(v_reuseFailAlloc_2949_, 1, v___y_2943_);
v___x_2946_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_2913_, v_n_2914_, v_todo_2915_, v___x_2946_, v_r_2926_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_);
}
}
else
{
uint8_t v_tag_2950_; 
lean_del_object(v___x_2939_);
lean_dec(v_fst_2936_);
lean_dec(v_r_2926_);
lean_dec_ref(v_todo_2915_);
v_tag_2950_ = 1;
struct lean_results_1 _res = {v___y_2943_, v_tag_2950_};
return _res;
}
}
}
else
{
lean_dec(v_r_2926_);
lean_dec(v_v_2924_);
lean_dec(v_k_2923_);
lean_dec_ref(v_todo_2915_);
struct lean_results_1 _res = {v___y_2934_, v___y_2935_};
return _res;
}
}
else
{
lean_dec(v_r_2926_);
lean_dec(v_v_2924_);
lean_dec(v_k_2923_);
lean_dec_ref(v_todo_2915_);
struct lean_results_1 _res = {v___y_2927_, v___y_2928_};
return _res;
}
}
else
{
uint8_t v_tag_2952_; 
lean_dec_ref(v_todo_2915_);
v_tag_2952_ = 0;
struct lean_results_1 _res = {v_init_2916_, v_tag_2952_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(lean_object* v_n_2953_, lean_object* v_todo_2954_, lean_object* v_init_2955_, lean_object* v_cs_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
lean_object* v_base_2962_; lean_object* v_updates_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___y_2966_; uint8_t v___y_2967_; 
v_base_2962_ = lean_ctor_get(v_cs_2956_, 0);
lean_inc_ref(v_base_2962_);
v_updates_2963_ = lean_ctor_get(v_cs_2956_, 1);
lean_inc(v_updates_2963_);
v___x_2964_ = lean_unsigned_to_nat(0u);
v___x_2965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2965_, 0, v___x_2964_);
lean_ctor_set(v___x_2965_, 1, v_init_2955_);
lean_inc_ref(v_todo_2954_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_2956_, v_n_2953_, v_todo_2954_, v___x_2965_, v_updates_2963_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2966_ = _res.v0;
v___y_2967_ = _res.v1;
}
lean_dec_ref(v_cs_2956_);
if (v___y_2967_ == 0)
{
lean_object* v_fst_2968_; lean_object* v_snd_2969_; lean_object* v___x_2970_; uint8_t v___x_2971_; 
v_fst_2968_ = lean_ctor_get(v___y_2966_, 0);
lean_inc(v_fst_2968_);
v_snd_2969_ = lean_ctor_get(v___y_2966_, 1);
lean_inc(v_snd_2969_);
lean_dec(v___y_2966_);
v___x_2970_ = lean_array_get_size(v_base_2962_);
v___x_2971_ = lean_nat_dec_lt(v_fst_2968_, v___x_2970_);
if (v___x_2971_ == 0)
{
uint8_t v_tag_2972_; 
lean_dec(v_fst_2968_);
lean_dec_ref(v_base_2962_);
lean_dec_ref(v_todo_2954_);
v_tag_2972_ = 0;
struct lean_results_1 _res = {v_snd_2969_, v_tag_2972_};
return _res;
}
else
{
size_t v___x_2973_; size_t v___x_2974_; lean_object* v___y_2975_; uint8_t v___y_2976_; 
v___x_2973_ = lean_usize_of_nat(v_fst_2968_);
lean_dec(v_fst_2968_);
v___x_2974_ = lean_usize_of_nat(v___x_2970_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_2953_, v_todo_2954_, v_base_2962_, v___x_2973_, v___x_2974_, v_snd_2969_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v___y_2975_ = _res.v0;
v___y_2976_ = _res.v1;
}
lean_dec_ref(v_base_2962_);
struct lean_results_1 _res = {v___y_2975_, v___y_2976_};
return _res;
}
}
else
{
uint8_t v_tag_2977_; 
lean_dec_ref(v_base_2962_);
lean_dec_ref(v_todo_2954_);
v_tag_2977_ = 1;
struct lean_results_1 _res = {v___y_2966_, v_tag_2977_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object* v_skip_2978_, lean_object* v_todo_2979_, lean_object* v_c_2980_, lean_object* v_result_2981_, lean_object* v_a_2982_, lean_object* v_a_2983_, lean_object* v_a_2984_, lean_object* v_a_2985_){
_start:
{
lean_object* v___y_2988_; lean_object* v_val_2992_; 
if (lean_ptr_tag(v_c_2980_) == 3)
{
lean_object* v_keys_2995_; lean_object* v_i_2996_; lean_object* v_v_2997_; lean_object* v___y_2998_; uint8_t v___y_2999_; 
v_keys_2995_ = lean_ctor_get(v_c_2980_, 0);
lean_inc_ref(v_keys_2995_);
v_i_2996_ = lean_ctor_get(v_c_2980_, 1);
lean_inc(v_i_2996_);
v_v_2997_ = lean_ctor_get(v_c_2980_, 2);
lean_inc(v_v_2997_);
lean_dec_ref_known(v_c_2980_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2978_, v_todo_2979_, v_keys_2995_, v_i_2996_, v_v_2997_, v_result_2981_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v___y_2998_ = _res.v0;
v___y_2999_ = _res.v1;
}
lean_dec_ref(v_keys_2995_);
struct lean_results_1 _res = {v___y_2998_, v___y_2999_};
return _res;
}
else
{
lean_object* v_zero_3000_; uint8_t v_isZero_3001_; 
v_zero_3000_ = lean_unsigned_to_nat(0u);
v_isZero_3001_ = lean_nat_dec_eq(v_skip_2978_, v_zero_3000_);
if (v_isZero_3001_ == 1)
{
lean_object* v___x_3002_; lean_object* v___y_3004_; lean_object* v_val_3005_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v_val_3030_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v_val_3045_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v_result_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v_val_3092_; lean_object* v___y_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v___y_3100_; lean_object* v_val_3101_; uint8_t v___x_3118_; 
lean_dec(v_skip_2978_);
v___x_3002_ = lean_array_get_size(v_todo_2979_);
v___x_3118_ = lean_nat_dec_eq(v___x_3002_, v_zero_3000_);
if (v___x_3118_ == 0)
{
lean_object* v___x_3119_; lean_object* v_val_3136_; 
v___x_3119_ = l_Lean_instInhabitedExpr;
switch(lean_ptr_tag(v_c_2980_))
{
case 2:
{
lean_object* v___x_3147_; 
lean_inc_ref(v_c_2980_);
v___x_3147_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v_val_3136_ = v___x_3147_;
goto v___jp_3135_;
}
case 3:
{
lean_object* v___x_3148_; 
lean_inc_ref(v_c_2980_);
v___x_3148_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v_val_3136_ = v___x_3148_;
goto v___jp_3135_;
}
default: 
{
lean_inc_ref(v_c_2980_);
v_val_3136_ = v_c_2980_;
goto v___jp_3135_;
}
}
v___jp_3120_:
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v_e_3123_; lean_object* v_todo_3124_; lean_object* v___y_3125_; uint8_t v___y_3126_; 
v___x_3121_ = lean_unsigned_to_nat(1u);
v___x_3122_ = lean_nat_sub(v___x_3002_, v___x_3121_);
v_e_3123_ = lean_array_get(v___x_3119_, v_todo_2979_, v___x_3122_);
lean_dec(v___x_3122_);
v_todo_3124_ = lean_array_pop(v_todo_2979_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_3123_, v___x_3118_, v___x_3118_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v___y_3125_ = _res.v0;
v___y_3126_ = _res.v1;
}
if (v___y_3126_ == 0)
{
lean_object* v_fst_3127_; 
v_fst_3127_ = lean_ctor_get(v___y_3125_, 0);
lean_inc(v_fst_3127_);
if (lean_obj_tag(v_fst_3127_) == 0)
{
lean_dec(v___y_3125_);
switch(lean_ptr_tag(v_c_2980_))
{
case 2:
{
lean_object* v___x_3128_; 
v___x_3128_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v___y_3004_ = v_todo_3124_;
v_val_3005_ = v___x_3128_;
goto v___jp_3003_;
}
case 3:
{
lean_object* v___x_3129_; 
v___x_3129_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v___y_3004_ = v_todo_3124_;
v_val_3005_ = v___x_3129_;
goto v___jp_3003_;
}
default: 
{
v___y_3004_ = v_todo_3124_;
v_val_3005_ = v_c_2980_;
goto v___jp_3003_;
}
}
}
else
{
lean_object* v_snd_3130_; lean_object* v___x_3131_; 
v_snd_3130_ = lean_ctor_get(v___y_3125_, 1);
lean_inc(v_snd_3130_);
lean_dec(v___y_3125_);
v___x_3131_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_2980_))
{
case 2:
{
lean_object* v___x_3132_; 
lean_inc_ref(v_c_2980_);
v___x_3132_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v___y_3096_ = v_fst_3127_;
v___y_3097_ = v___x_3131_;
v___y_3098_ = v_snd_3130_;
v___y_3099_ = v_todo_3124_;
v___y_3100_ = v___x_3121_;
v_val_3101_ = v___x_3132_;
goto v___jp_3095_;
}
case 3:
{
lean_object* v___x_3133_; 
lean_inc_ref(v_c_2980_);
v___x_3133_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v___y_3096_ = v_fst_3127_;
v___y_3097_ = v___x_3131_;
v___y_3098_ = v_snd_3130_;
v___y_3099_ = v_todo_3124_;
v___y_3100_ = v___x_3121_;
v_val_3101_ = v___x_3133_;
goto v___jp_3095_;
}
default: 
{
lean_inc_ref(v_c_2980_);
v___y_3096_ = v_fst_3127_;
v___y_3097_ = v___x_3131_;
v___y_3098_ = v_snd_3130_;
v___y_3099_ = v_todo_3124_;
v___y_3100_ = v___x_3121_;
v_val_3101_ = v_c_2980_;
goto v___jp_3095_;
}
}
}
}
else
{
uint8_t v_tag_3134_; 
lean_dec_ref(v_todo_3124_);
lean_dec_ref(v_result_2981_);
lean_dec_ref(v_c_2980_);
v_tag_3134_ = 1;
struct lean_results_1 _res = {v___y_3125_, v_tag_3134_};
return _res;
}
}
v___jp_3135_:
{
switch(lean_ptr_tag(v_val_3136_))
{
case 0:
{
lean_dec_ref_known(v_val_3136_, 2);
goto v___jp_3120_;
}
case 1:
{
lean_object* v_children_3137_; lean_object* v___x_3138_; uint8_t v___x_3139_; 
v_children_3137_ = lean_ctor_get(v_val_3136_, 1);
lean_inc_ref(v_children_3137_);
lean_dec_ref_known(v_val_3136_, 2);
v___x_3138_ = lean_array_get_size(v_children_3137_);
lean_dec_ref(v_children_3137_);
v___x_3139_ = lean_nat_dec_eq(v___x_3138_, v_zero_3000_);
if (v___x_3139_ == 0)
{
goto v___jp_3120_;
}
else
{
uint8_t v_tag_3140_; 
lean_dec_ref(v_c_2980_);
lean_dec_ref(v_todo_2979_);
v_tag_3140_ = 0;
struct lean_results_1 _res = {v_result_2981_, v_tag_3140_};
return _res;
}
}
case 4:
{
lean_object* v_children_3141_; lean_object* v_base_3142_; lean_object* v_updates_3143_; lean_object* v___x_3144_; uint8_t v___x_3145_; 
v_children_3141_ = lean_ctor_get(v_val_3136_, 1);
lean_inc_ref(v_children_3141_);
lean_dec_ref_known(v_val_3136_, 2);
v_base_3142_ = lean_ctor_get(v_children_3141_, 0);
lean_inc_ref(v_base_3142_);
v_updates_3143_ = lean_ctor_get(v_children_3141_, 1);
lean_inc(v_updates_3143_);
lean_dec_ref(v_children_3141_);
v___x_3144_ = lean_array_get_size(v_base_3142_);
lean_dec_ref(v_base_3142_);
v___x_3145_ = lean_nat_dec_eq(v___x_3144_, v_zero_3000_);
if (v___x_3145_ == 0)
{
lean_dec(v_updates_3143_);
goto v___jp_3120_;
}
else
{
if (!lean_is_scalar(v_updates_3143_))
{
lean_dec_ref_known(v_updates_3143_, 5);
goto v___jp_3120_;
}
else
{
uint8_t v_tag_3146_; 
lean_dec_ref(v_c_2980_);
lean_dec_ref(v_todo_2979_);
v_tag_3146_ = 0;
struct lean_results_1 _res = {v_result_2981_, v_tag_3146_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec_ref(v_todo_2979_);
switch(lean_ptr_tag(v_c_2980_))
{
case 2:
{
lean_object* v___x_3149_; 
v___x_3149_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v_val_2992_ = v___x_3149_;
goto v___jp_2991_;
}
case 3:
{
lean_object* v___x_3150_; 
v___x_3150_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v_val_2992_ = v___x_3150_;
goto v___jp_2991_;
}
default: 
{
v_val_2992_ = v_c_2980_;
goto v___jp_2991_;
}
}
}
v___jp_3003_:
{
switch(lean_ptr_tag(v_val_3005_))
{
case 0:
{
lean_object* v_key_3006_; lean_object* v_child_3007_; lean_object* v___x_3008_; 
v_key_3006_ = lean_ctor_get(v_val_3005_, 0);
lean_inc(v_key_3006_);
v_child_3007_ = lean_ctor_get(v_val_3005_, 1);
lean_inc_ref(v_child_3007_);
lean_dec_ref_known(v_val_3005_, 2);
v___x_3008_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3006_);
lean_dec(v_key_3006_);
v_skip_2978_ = v___x_3008_;
v_todo_2979_ = v___y_3004_;
v_c_2980_ = v_child_3007_;
goto _start;
}
case 1:
{
lean_object* v_children_3011_; lean_object* v___x_3012_; uint8_t v___x_3013_; 
v_children_3011_ = lean_ctor_get(v_val_3005_, 1);
lean_inc_ref(v_children_3011_);
lean_dec_ref_known(v_val_3005_, 2);
v___x_3012_ = lean_array_get_size(v_children_3011_);
v___x_3013_ = lean_nat_dec_lt(v_zero_3000_, v___x_3012_);
if (v___x_3013_ == 0)
{
uint8_t v_tag_3014_; 
lean_dec_ref(v_children_3011_);
lean_dec_ref(v___y_3004_);
v_tag_3014_ = 0;
struct lean_results_1 _res = {v_result_2981_, v_tag_3014_};
return _res;
}
else
{
size_t v___x_3015_; size_t v___x_3016_; lean_object* v___y_3017_; uint8_t v___y_3018_; 
v___x_3015_ = ((size_t)0ULL);
v___x_3016_ = lean_usize_of_nat(v___x_3012_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v___y_3004_, v_children_3011_, v___x_3015_, v___x_3016_, v_result_2981_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v___y_3017_ = _res.v0;
v___y_3018_ = _res.v1;
}
lean_dec_ref(v_children_3011_);
struct lean_results_1 _res = {v___y_3017_, v___y_3018_};
return _res;
}
}
case 4:
{
lean_object* v_children_3019_; 
v_children_3019_ = lean_ctor_get(v_val_3005_, 1);
lean_inc_ref(v_children_3019_);
lean_dec_ref_known(v_val_3005_, 2);
return l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v___y_3004_, v_result_2981_, v_children_3019_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3022_:
{
lean_object* v___x_3031_; 
v___x_3031_ = l_Array_append___redArg(v___y_3027_, v___y_3026_);
lean_dec_ref(v___y_3026_);
v_skip_2978_ = v_zero_3000_;
v_todo_2979_ = v___x_3031_;
v_c_2980_ = v_val_3030_;
v_result_2981_ = v___y_3024_;
v_a_2982_ = v___y_3029_;
v_a_2983_ = v___y_3023_;
v_a_2984_ = v___y_3025_;
v_a_2985_ = v___y_3028_;
goto _start;
}
v___jp_3034_:
{
switch(lean_ptr_tag(v_val_3045_))
{
case 0:
{
lean_object* v_key_3046_; lean_object* v_child_3047_; uint8_t v___x_3048_; 
v_key_3046_ = lean_ctor_get(v_val_3045_, 0);
lean_inc(v_key_3046_);
v_child_3047_ = lean_ctor_get(v_val_3045_, 1);
lean_inc_ref(v_child_3047_);
lean_dec_ref_known(v_val_3045_, 2);
v___x_3048_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3046_, v___y_3035_);
lean_dec(v___y_3035_);
lean_dec(v_key_3046_);
if (v___x_3048_ == 0)
{
uint8_t v_tag_3049_; 
lean_dec_ref(v_child_3047_);
lean_dec_ref(v___y_3041_);
lean_dec_ref(v___y_3038_);
v_tag_3049_ = 0;
struct lean_results_1 _res = {v___y_3037_, v_tag_3049_};
return _res;
}
else
{
v___y_3023_ = v___y_3036_;
v___y_3024_ = v___y_3037_;
v___y_3025_ = v___y_3039_;
v___y_3026_ = v___y_3038_;
v___y_3027_ = v___y_3041_;
v___y_3028_ = v___y_3042_;
v___y_3029_ = v___y_3043_;
v_val_3030_ = v_child_3047_;
goto v___jp_3022_;
}
}
case 1:
{
lean_object* v_children_3050_; lean_object* v___x_3052_; uint8_t v_isShared_3053_; uint8_t v_isSharedCheck_3068_; 
v_children_3050_ = lean_ctor_get(v_val_3045_, 1);
v_isSharedCheck_3068_ = !lean_is_exclusive(v_val_3045_);
if (v_isSharedCheck_3068_ == 0)
{
lean_object* v_unused_3069_; 
v_unused_3069_ = lean_ctor_get(v_val_3045_, 0);
lean_dec(v_unused_3069_);
v___x_3052_ = v_val_3045_;
v_isShared_3053_ = v_isSharedCheck_3068_;
goto v_resetjp_3051_;
}
else
{
lean_inc(v_children_3050_);
lean_dec(v_val_3045_);
v___x_3052_ = lean_box(0);
v_isShared_3053_ = v_isSharedCheck_3068_;
goto v_resetjp_3051_;
}
v_resetjp_3051_:
{
lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3054_ = lean_array_get_size(v_children_3050_);
v___x_3055_ = lean_nat_dec_lt(v_zero_3000_, v___x_3054_);
if (v___x_3055_ == 0)
{
uint8_t v_tag_3056_; 
lean_del_object(v___x_3052_);
lean_dec_ref(v_children_3050_);
lean_dec_ref(v___y_3041_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3035_);
v_tag_3056_ = 0;
struct lean_results_1 _res = {v___y_3037_, v_tag_3056_};
return _res;
}
else
{
lean_object* v___x_3057_; uint8_t v___x_3058_; 
v___x_3057_ = lean_nat_sub(v___x_3054_, v___y_3044_);
v___x_3058_ = lean_nat_dec_le(v_zero_3000_, v___x_3057_);
if (v___x_3058_ == 0)
{
uint8_t v_tag_3059_; 
lean_dec(v___x_3057_);
lean_del_object(v___x_3052_);
lean_dec_ref(v_children_3050_);
lean_dec_ref(v___y_3041_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3035_);
v_tag_3059_ = 0;
struct lean_results_1 _res = {v___y_3037_, v_tag_3059_};
return _res;
}
else
{
lean_object* v___x_3060_; lean_object* v___x_3062_; 
v___x_3060_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_3053_ == 0)
{
lean_ctor_set_tag(v___x_3052_, 0);
lean_ctor_set(v___x_3052_, 1, v___x_3060_);
lean_ctor_set(v___x_3052_, 0, v___y_3035_);
v___x_3062_ = v___x_3052_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v___y_3035_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v___x_3060_);
v___x_3062_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
lean_object* v___x_3063_; 
v___x_3063_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_3050_, v___x_3062_, v_zero_3000_, v___x_3057_);
lean_dec_ref(v___x_3062_);
lean_dec_ref(v_children_3050_);
if (!lean_is_scalar(v___x_3063_))
{
lean_object* v_val_3065_; lean_object* v_snd_3066_; 
v_val_3065_ = lean_ctor_get(v___x_3063_, 0);
lean_inc(v_val_3065_);
lean_dec_ref_known(v___x_3063_, 1);
v_snd_3066_ = lean_ctor_get(v_val_3065_, 1);
lean_inc(v_snd_3066_);
lean_dec(v_val_3065_);
v___y_3023_ = v___y_3036_;
v___y_3024_ = v___y_3037_;
v___y_3025_ = v___y_3039_;
v___y_3026_ = v___y_3038_;
v___y_3027_ = v___y_3041_;
v___y_3028_ = v___y_3042_;
v___y_3029_ = v___y_3043_;
v_val_3030_ = v_snd_3066_;
goto v___jp_3022_;
}
else
{
uint8_t v_tag_3064_; 
lean_dec_ref(v___y_3041_);
lean_dec_ref(v___y_3038_);
v_tag_3064_ = 0;
struct lean_results_1 _res = {v___y_3037_, v_tag_3064_};
return _res;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_3070_; lean_object* v___x_3071_; 
v_children_3070_ = lean_ctor_get(v_val_3045_, 1);
lean_inc_ref(v_children_3070_);
lean_dec_ref_known(v_val_3045_, 2);
lean_inc_ref(v___y_3040_);
v___x_3071_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_3040_, v_children_3070_, v___y_3035_);
if (!lean_is_scalar(v___x_3071_))
{
lean_object* v_val_3073_; 
v_val_3073_ = lean_ctor_get(v___x_3071_, 0);
lean_inc(v_val_3073_);
lean_dec_ref_known(v___x_3071_, 1);
v___y_3023_ = v___y_3036_;
v___y_3024_ = v___y_3037_;
v___y_3025_ = v___y_3039_;
v___y_3026_ = v___y_3038_;
v___y_3027_ = v___y_3041_;
v___y_3028_ = v___y_3042_;
v___y_3029_ = v___y_3043_;
v_val_3030_ = v_val_3073_;
goto v___jp_3022_;
}
else
{
uint8_t v_tag_3072_; 
lean_dec_ref(v___y_3041_);
lean_dec_ref(v___y_3038_);
v_tag_3072_ = 0;
struct lean_results_1 _res = {v___y_3037_, v_tag_3072_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3074_:
{
lean_object* v___x_3084_; 
v___x_3084_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_2980_))
{
case 2:
{
lean_object* v___x_3085_; 
v___x_3085_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v___y_3035_ = v___y_3075_;
v___y_3036_ = v___y_3081_;
v___y_3037_ = v_result_3079_;
v___y_3038_ = v___y_3076_;
v___y_3039_ = v___y_3082_;
v___y_3040_ = v___x_3084_;
v___y_3041_ = v___y_3077_;
v___y_3042_ = v___y_3083_;
v___y_3043_ = v___y_3080_;
v___y_3044_ = v___y_3078_;
v_val_3045_ = v___x_3085_;
goto v___jp_3034_;
}
case 3:
{
lean_object* v___x_3086_; 
v___x_3086_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v___y_3035_ = v___y_3075_;
v___y_3036_ = v___y_3081_;
v___y_3037_ = v_result_3079_;
v___y_3038_ = v___y_3076_;
v___y_3039_ = v___y_3082_;
v___y_3040_ = v___x_3084_;
v___y_3041_ = v___y_3077_;
v___y_3042_ = v___y_3083_;
v___y_3043_ = v___y_3080_;
v___y_3044_ = v___y_3078_;
v_val_3045_ = v___x_3086_;
goto v___jp_3034_;
}
default: 
{
v___y_3035_ = v___y_3075_;
v___y_3036_ = v___y_3081_;
v___y_3037_ = v_result_3079_;
v___y_3038_ = v___y_3076_;
v___y_3039_ = v___y_3082_;
v___y_3040_ = v___x_3084_;
v___y_3041_ = v___y_3077_;
v___y_3042_ = v___y_3083_;
v___y_3043_ = v___y_3080_;
v___y_3044_ = v___y_3078_;
v_val_3045_ = v_c_2980_;
goto v___jp_3034_;
}
}
}
v___jp_3087_:
{
lean_object* v___y_3093_; uint8_t v___y_3094_; 
lean_inc_ref(v___y_3090_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_zero_3000_, v___y_3090_, v_val_3092_, v_result_2981_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v___y_3093_ = _res.v0;
v___y_3094_ = _res.v1;
}
if (v___y_3094_ == 0)
{
v___y_3075_ = v___y_3088_;
v___y_3076_ = v___y_3089_;
v___y_3077_ = v___y_3090_;
v___y_3078_ = v___y_3091_;
v_result_3079_ = v___y_3093_;
v___y_3080_ = v_a_2982_;
v___y_3081_ = v_a_2983_;
v___y_3082_ = v_a_2984_;
v___y_3083_ = v_a_2985_;
goto v___jp_3074_;
}
else
{
lean_dec_ref(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v_c_2980_);
struct lean_results_1 _res = {v___y_3093_, v___y_3094_};
return _res;
}
}
v___jp_3095_:
{
switch(lean_ptr_tag(v_val_3101_))
{
case 0:
{
lean_object* v_key_3102_; lean_object* v_child_3103_; lean_object* v___x_3104_; uint8_t v___x_3105_; 
v_key_3102_ = lean_ctor_get(v_val_3101_, 0);
lean_inc(v_key_3102_);
v_child_3103_ = lean_ctor_get(v_val_3101_, 1);
lean_inc_ref(v_child_3103_);
lean_dec_ref_known(v_val_3101_, 2);
v___x_3104_ = lean_box(0);
v___x_3105_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3102_, v___x_3104_);
lean_dec(v_key_3102_);
if (v___x_3105_ == 0)
{
lean_dec_ref(v_child_3103_);
v___y_3075_ = v___y_3096_;
v___y_3076_ = v___y_3098_;
v___y_3077_ = v___y_3099_;
v___y_3078_ = v___y_3100_;
v_result_3079_ = v_result_2981_;
v___y_3080_ = v_a_2982_;
v___y_3081_ = v_a_2983_;
v___y_3082_ = v_a_2984_;
v___y_3083_ = v_a_2985_;
goto v___jp_3074_;
}
else
{
v___y_3088_ = v___y_3096_;
v___y_3089_ = v___y_3098_;
v___y_3090_ = v___y_3099_;
v___y_3091_ = v___y_3100_;
v_val_3092_ = v_child_3103_;
goto v___jp_3087_;
}
}
case 1:
{
lean_object* v_children_3106_; lean_object* v___x_3107_; uint8_t v___x_3108_; 
v_children_3106_ = lean_ctor_get(v_val_3101_, 1);
lean_inc_ref(v_children_3106_);
lean_dec_ref_known(v_val_3101_, 2);
v___x_3107_ = lean_array_get_size(v_children_3106_);
v___x_3108_ = lean_nat_dec_lt(v_zero_3000_, v___x_3107_);
if (v___x_3108_ == 0)
{
lean_dec_ref(v_children_3106_);
v___y_3075_ = v___y_3096_;
v___y_3076_ = v___y_3098_;
v___y_3077_ = v___y_3099_;
v___y_3078_ = v___y_3100_;
v_result_3079_ = v_result_2981_;
v___y_3080_ = v_a_2982_;
v___y_3081_ = v_a_2983_;
v___y_3082_ = v_a_2984_;
v___y_3083_ = v_a_2985_;
goto v___jp_3074_;
}
else
{
lean_object* v___x_3109_; lean_object* v_fst_3110_; lean_object* v_snd_3111_; lean_object* v___x_3112_; uint8_t v___x_3113_; 
v___x_3109_ = lean_array_fget(v_children_3106_, v_zero_3000_);
lean_dec_ref(v_children_3106_);
v_fst_3110_ = lean_ctor_get(v___x_3109_, 0);
lean_inc(v_fst_3110_);
v_snd_3111_ = lean_ctor_get(v___x_3109_, 1);
lean_inc(v_snd_3111_);
lean_dec(v___x_3109_);
v___x_3112_ = lean_box(0);
v___x_3113_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_3110_, v___x_3112_);
lean_dec(v_fst_3110_);
if (v___x_3113_ == 0)
{
lean_dec(v_snd_3111_);
v___y_3075_ = v___y_3096_;
v___y_3076_ = v___y_3098_;
v___y_3077_ = v___y_3099_;
v___y_3078_ = v___y_3100_;
v_result_3079_ = v_result_2981_;
v___y_3080_ = v_a_2982_;
v___y_3081_ = v_a_2983_;
v___y_3082_ = v_a_2984_;
v___y_3083_ = v_a_2985_;
goto v___jp_3074_;
}
else
{
v___y_3088_ = v___y_3096_;
v___y_3089_ = v___y_3098_;
v___y_3090_ = v___y_3099_;
v___y_3091_ = v___y_3100_;
v_val_3092_ = v_snd_3111_;
goto v___jp_3087_;
}
}
}
case 4:
{
lean_object* v_children_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; 
v_children_3114_ = lean_ctor_get(v_val_3101_, 1);
lean_inc_ref(v_children_3114_);
lean_dec_ref_known(v_val_3101_, 2);
v___x_3115_ = lean_box(0);
lean_inc_ref(v___y_3097_);
v___x_3116_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_3097_, v_children_3114_, v___x_3115_);
if (!lean_is_scalar(v___x_3116_))
{
lean_object* v_val_3117_; 
v_val_3117_ = lean_ctor_get(v___x_3116_, 0);
lean_inc(v_val_3117_);
lean_dec_ref_known(v___x_3116_, 1);
v___y_3088_ = v___y_3096_;
v___y_3089_ = v___y_3098_;
v___y_3090_ = v___y_3099_;
v___y_3091_ = v___y_3100_;
v_val_3092_ = v_val_3117_;
goto v___jp_3087_;
}
else
{
v___y_3075_ = v___y_3096_;
v___y_3076_ = v___y_3098_;
v___y_3077_ = v___y_3099_;
v___y_3078_ = v___y_3100_;
v_result_3079_ = v_result_2981_;
v___y_3080_ = v_a_2982_;
v___y_3081_ = v_a_2983_;
v___y_3082_ = v_a_2984_;
v___y_3083_ = v_a_2985_;
goto v___jp_3074_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_one_3151_; lean_object* v_n_3152_; lean_object* v_val_3154_; 
v_one_3151_ = lean_unsigned_to_nat(1u);
v_n_3152_ = lean_nat_sub(v_skip_2978_, v_one_3151_);
lean_dec(v_skip_2978_);
switch(lean_ptr_tag(v_c_2980_))
{
case 2:
{
lean_object* v___x_3172_; 
v___x_3172_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v_val_3154_ = v___x_3172_;
goto v___jp_3153_;
}
case 3:
{
lean_object* v___x_3173_; 
v___x_3173_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2980_);
v_val_3154_ = v___x_3173_;
goto v___jp_3153_;
}
default: 
{
v_val_3154_ = v_c_2980_;
goto v___jp_3153_;
}
}
v___jp_3153_:
{
switch(lean_ptr_tag(v_val_3154_))
{
case 0:
{
lean_object* v_key_3155_; lean_object* v_child_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
v_key_3155_ = lean_ctor_get(v_val_3154_, 0);
lean_inc(v_key_3155_);
v_child_3156_ = lean_ctor_get(v_val_3154_, 1);
lean_inc_ref(v_child_3156_);
lean_dec_ref_known(v_val_3154_, 2);
v___x_3157_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3155_);
lean_dec(v_key_3155_);
v___x_3158_ = lean_nat_add(v_n_3152_, v___x_3157_);
lean_dec(v___x_3157_);
lean_dec(v_n_3152_);
v_skip_2978_ = v___x_3158_;
v_c_2980_ = v_child_3156_;
goto _start;
}
case 1:
{
lean_object* v_children_3161_; lean_object* v___x_3162_; uint8_t v___x_3163_; 
v_children_3161_ = lean_ctor_get(v_val_3154_, 1);
lean_inc_ref(v_children_3161_);
lean_dec_ref_known(v_val_3154_, 2);
v___x_3162_ = lean_array_get_size(v_children_3161_);
v___x_3163_ = lean_nat_dec_lt(v_zero_3000_, v___x_3162_);
if (v___x_3163_ == 0)
{
uint8_t v_tag_3164_; 
lean_dec_ref(v_children_3161_);
lean_dec(v_n_3152_);
lean_dec_ref(v_todo_2979_);
v_tag_3164_ = 0;
struct lean_results_1 _res = {v_result_2981_, v_tag_3164_};
return _res;
}
else
{
size_t v___x_3165_; size_t v___x_3166_; lean_object* v___y_3167_; uint8_t v___y_3168_; 
v___x_3165_ = ((size_t)0ULL);
v___x_3166_ = lean_usize_of_nat(v___x_3162_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3152_, v_todo_2979_, v_children_3161_, v___x_3165_, v___x_3166_, v_result_2981_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v___y_3167_ = _res.v0;
v___y_3168_ = _res.v1;
}
lean_dec_ref(v_children_3161_);
lean_dec(v_n_3152_);
struct lean_results_1 _res = {v___y_3167_, v___y_3168_};
return _res;
}
}
case 4:
{
lean_object* v_children_3169_; lean_object* v___y_3170_; uint8_t v___y_3171_; 
v_children_3169_ = lean_ctor_get(v_val_3154_, 1);
lean_inc_ref(v_children_3169_);
lean_dec_ref_known(v_val_3154_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3152_, v_todo_2979_, v_result_2981_, v_children_3169_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v___y_3170_ = _res.v0;
v___y_3171_ = _res.v1;
}
lean_dec(v_n_3152_);
struct lean_results_1 _res = {v___y_3170_, v___y_3171_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
}
v___jp_2987_:
{
lean_object* v___x_2989_; uint8_t v_tag_2990_; 
v___x_2989_ = l_Array_append___redArg(v_result_2981_, v___y_2988_);
lean_dec_ref(v___y_2988_);
v_tag_2990_ = 0;
struct lean_results_1 _res = {v___x_2989_, v_tag_2990_};
return _res;
}
v___jp_2991_:
{
if (lean_ptr_tag(v_val_2992_) == 0)
{
lean_object* v___x_2993_; 
lean_dec_ref_known(v_val_2992_, 2);
v___x_2993_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_2988_ = v___x_2993_;
goto v___jp_2987_;
}
else
{
lean_object* v_vs_2994_; 
v_vs_2994_ = lean_ctor_get(v_val_2992_, 0);
lean_inc_ref(v_vs_2994_);
lean_dec_ref(v_val_2992_);
v___y_2988_ = v_vs_2994_;
goto v___jp_2987_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object* v_todo_3174_, lean_object* v_as_3175_, size_t v_i_3176_, size_t v_stop_3177_, lean_object* v_b_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_){
_start:
{
uint8_t v___x_3184_; 
v___x_3184_ = lean_usize_dec_eq(v_i_3176_, v_stop_3177_);
if (v___x_3184_ == 0)
{
lean_object* v___x_3185_; lean_object* v_fst_3186_; lean_object* v_snd_3187_; lean_object* v___x_3188_; lean_object* v___y_3189_; uint8_t v___y_3190_; 
v___x_3185_ = lean_array_uget_borrowed(v_as_3175_, v_i_3176_);
v_fst_3186_ = lean_ctor_get(v___x_3185_, 0);
v_snd_3187_ = lean_ctor_get(v___x_3185_, 1);
v___x_3188_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3186_);
lean_inc(v_snd_3187_);
lean_inc_ref(v_todo_3174_);
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3188_, v_todo_3174_, v_snd_3187_, v_b_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_);
v___y_3189_ = _res.v0;
v___y_3190_ = _res.v1;
}
if (v___y_3190_ == 0)
{
size_t v___x_3191_; size_t v___x_3192_; 
v___x_3191_ = ((size_t)1ULL);
v___x_3192_ = lean_usize_add(v_i_3176_, v___x_3191_);
v_i_3176_ = v___x_3192_;
v_b_3178_ = v___y_3189_;
goto _start;
}
else
{
lean_dec_ref(v_todo_3174_);
struct lean_results_1 _res = {v___y_3189_, v___y_3190_};
return _res;
}
}
else
{
uint8_t v_tag_3195_; 
lean_dec_ref(v_todo_3174_);
v_tag_3195_ = 0;
struct lean_results_1 _res = {v_b_3178_, v_tag_3195_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg___boxed(lean_object* v_todo_3196_, lean_object* v_as_3197_, lean_object* v_i_3198_, lean_object* v_stop_3199_, lean_object* v_b_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_){
_start:
{
size_t v_i_boxed_3206_; size_t v_stop_boxed_3207_; lean_object* v_res_3208_; 
v_i_boxed_3206_ = lean_unbox_usize(v_i_3198_);
lean_dec(v_i_3198_);
v_stop_boxed_3207_ = lean_unbox_usize(v_stop_3199_);
lean_dec(v_stop_3199_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_3196_, v_as_3197_, v_i_boxed_3206_, v_stop_boxed_3207_, v_b_3200_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v_res_3208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3208_, 0, _res.v0);
}
lean_dec(v___y_3204_);
lean_dec_ref(v___y_3203_);
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec_ref(v_as_3197_);
return v_res_3208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg___boxed(lean_object* v_todo_3209_, lean_object* v_as_3210_, lean_object* v_i_3211_, lean_object* v_stop_3212_, lean_object* v_b_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
size_t v_i_boxed_3219_; size_t v_stop_boxed_3220_; lean_object* v_res_3221_; 
v_i_boxed_3219_ = lean_unbox_usize(v_i_3211_);
lean_dec(v_i_3211_);
v_stop_boxed_3220_ = lean_unbox_usize(v_stop_3212_);
lean_dec(v_stop_3212_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3209_, v_as_3210_, v_i_boxed_3219_, v_stop_boxed_3220_, v_b_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
v_res_3221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3221_, 0, _res.v0);
}
lean_dec(v___y_3217_);
lean_dec_ref(v___y_3216_);
lean_dec(v___y_3215_);
lean_dec_ref(v___y_3214_);
lean_dec_ref(v_as_3210_);
return v_res_3221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg___boxed(lean_object* v_n_3222_, lean_object* v_todo_3223_, lean_object* v_as_3224_, lean_object* v_i_3225_, lean_object* v_stop_3226_, lean_object* v_b_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_){
_start:
{
size_t v_i_boxed_3233_; size_t v_stop_boxed_3234_; lean_object* v_res_3235_; 
v_i_boxed_3233_ = lean_unbox_usize(v_i_3225_);
lean_dec(v_i_3225_);
v_stop_boxed_3234_ = lean_unbox_usize(v_stop_3226_);
lean_dec(v_stop_3226_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_3222_, v_todo_3223_, v_as_3224_, v_i_boxed_3233_, v_stop_boxed_3234_, v_b_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_);
v_res_3235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3235_, 0, _res.v0);
}
lean_dec(v___y_3231_);
lean_dec_ref(v___y_3230_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec_ref(v_as_3224_);
lean_dec(v_n_3222_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg___boxed(lean_object* v_n_3236_, lean_object* v_todo_3237_, lean_object* v_as_3238_, lean_object* v_i_3239_, lean_object* v_stop_3240_, lean_object* v_b_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_){
_start:
{
size_t v_i_boxed_3247_; size_t v_stop_boxed_3248_; lean_object* v_res_3249_; 
v_i_boxed_3247_ = lean_unbox_usize(v_i_3239_);
lean_dec(v_i_3239_);
v_stop_boxed_3248_ = lean_unbox_usize(v_stop_3240_);
lean_dec(v_stop_3240_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3236_, v_todo_3237_, v_as_3238_, v_i_boxed_3247_, v_stop_boxed_3248_, v_b_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_);
v_res_3249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3249_, 0, _res.v0);
}
lean_dec(v___y_3245_);
lean_dec_ref(v___y_3244_);
lean_dec(v___y_3243_);
lean_dec_ref(v___y_3242_);
lean_dec_ref(v_as_3238_);
lean_dec(v_n_3236_);
return v_res_3249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg___boxed(lean_object* v_todo_3250_, lean_object* v_init_3251_, lean_object* v_cs_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
lean_object* v_res_3258_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_todo_3250_, v_init_3251_, v_cs_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_);
v_res_3258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3258_, 0, _res.v0);
}
lean_dec(v___y_3256_);
lean_dec_ref(v___y_3255_);
lean_dec(v___y_3254_);
lean_dec_ref(v___y_3253_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg___boxed(lean_object* v_n_3259_, lean_object* v_todo_3260_, lean_object* v_init_3261_, lean_object* v_cs_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_){
_start:
{
lean_object* v_res_3268_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3259_, v_todo_3260_, v_init_3261_, v_cs_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_);
v_res_3268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3268_, 0, _res.v0);
}
lean_dec(v___y_3266_);
lean_dec_ref(v___y_3265_);
lean_dec(v___y_3264_);
lean_dec_ref(v___y_3263_);
lean_dec(v_n_3259_);
return v_res_3268_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg___boxed(lean_object* v_cs_3269_, lean_object* v_todo_3270_, lean_object* v_init_3271_, lean_object* v_x_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_){
_start:
{
lean_object* v_res_3278_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_3269_, v_todo_3270_, v_init_3271_, v_x_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_);
v_res_3278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3278_, 0, _res.v0);
}
lean_dec(v___y_3276_);
lean_dec_ref(v___y_3275_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec_ref(v_cs_3269_);
return v_res_3278_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_cs_3279_, lean_object* v_todo_3280_, lean_object* v_init_3281_, lean_object* v_x_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
lean_object* v_res_3288_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3279_, v_todo_3280_, v_init_3281_, v_x_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_);
v_res_3288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3288_, 0, _res.v0);
}
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec_ref(v_cs_3279_);
return v_res_3288_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg___boxed(lean_object* v_cs_3289_, lean_object* v_n_3290_, lean_object* v_todo_3291_, lean_object* v_init_3292_, lean_object* v_x_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_){
_start:
{
lean_object* v_res_3299_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_3289_, v_n_3290_, v_todo_3291_, v_init_3292_, v_x_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_);
v_res_3299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3299_, 0, _res.v0);
}
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v_n_3290_);
lean_dec_ref(v_cs_3289_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg___boxed(lean_object* v_cs_3300_, lean_object* v_n_3301_, lean_object* v_todo_3302_, lean_object* v_init_3303_, lean_object* v_x_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
lean_object* v_res_3310_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3300_, v_n_3301_, v_todo_3302_, v_init_3303_, v_x_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_);
v_res_3310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3310_, 0, _res.v0);
}
lean_dec(v___y_3308_);
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec(v_n_3301_);
lean_dec_ref(v_cs_3300_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg___boxed(lean_object* v___x_3311_, lean_object* v_k_3312_, lean_object* v_todo_3313_, lean_object* v_range_3314_, lean_object* v_b_3315_, lean_object* v_i_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_){
_start:
{
lean_object* v_res_3322_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v___x_3311_, v_k_3312_, v_todo_3313_, v_range_3314_, v_b_3315_, v_i_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v_res_3322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3322_, 0, _res.v0);
}
lean_dec(v___y_3320_);
lean_dec_ref(v___y_3319_);
lean_dec(v___y_3318_);
lean_dec_ref(v___y_3317_);
lean_dec(v_i_3316_);
lean_dec_ref(v_range_3314_);
lean_dec(v_k_3312_);
lean_dec_ref(v___x_3311_);
return v_res_3322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v___x_3323_, lean_object* v_k_3324_, lean_object* v_todo_3325_, lean_object* v_range_3326_, lean_object* v_b_3327_, lean_object* v_i_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_){
_start:
{
lean_object* v_res_3334_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_3323_, v_k_3324_, v_todo_3325_, v_range_3326_, v_b_3327_, v_i_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_);
v_res_3334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3334_, 0, _res.v0);
}
lean_dec(v___y_3332_);
lean_dec_ref(v___y_3331_);
lean_dec(v___y_3330_);
lean_dec_ref(v___y_3329_);
lean_dec_ref(v_range_3326_);
lean_dec(v_k_3324_);
lean_dec_ref(v___x_3323_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg___boxed(lean_object* v___x_3335_, lean_object* v_k_3336_, lean_object* v_n_3337_, lean_object* v_todo_3338_, lean_object* v_range_3339_, lean_object* v_b_3340_, lean_object* v_i_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_){
_start:
{
lean_object* v_res_3347_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v___x_3335_, v_k_3336_, v_n_3337_, v_todo_3338_, v_range_3339_, v_b_3340_, v_i_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_);
v_res_3347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3347_, 0, _res.v0);
}
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
lean_dec(v_i_3341_);
lean_dec_ref(v_range_3339_);
lean_dec(v_n_3337_);
lean_dec(v_k_3336_);
lean_dec_ref(v___x_3335_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v___x_3348_, lean_object* v_k_3349_, lean_object* v_n_3350_, lean_object* v_todo_3351_, lean_object* v_range_3352_, lean_object* v_b_3353_, lean_object* v_i_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_){
_start:
{
lean_object* v_res_3360_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_3348_, v_k_3349_, v_n_3350_, v_todo_3351_, v_range_3352_, v_b_3353_, v_i_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
v_res_3360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3360_, 0, _res.v0);
}
lean_dec(v___y_3358_);
lean_dec_ref(v___y_3357_);
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec_ref(v_range_3352_);
lean_dec(v_n_3350_);
lean_dec(v_k_3349_);
lean_dec_ref(v___x_3348_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg___boxed(lean_object* v_skip_3361_, lean_object* v_todo_3362_, lean_object* v_c_3363_, lean_object* v_result_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_){
_start:
{
lean_object* v_res_3370_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_3361_, v_todo_3362_, v_c_3363_, v_result_3364_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_);
v_res_3370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3370_, 0, _res.v0);
}
lean_dec(v_a_3368_);
lean_dec_ref(v_a_3367_);
lean_dec(v_a_3366_);
lean_dec_ref(v_a_3365_);
return v_res_3370_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object* v_00_u03b1_3371_, lean_object* v_skip_3372_, lean_object* v_todo_3373_, lean_object* v_c_3374_, lean_object* v_result_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_){
_start:
{
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_3372_, v_todo_3373_, v_c_3374_, v_result_3375_, v_a_3376_, v_a_3377_, v_a_3378_, v_a_3379_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object* v_00_u03b1_3383_, lean_object* v_skip_3384_, lean_object* v_todo_3385_, lean_object* v_c_3386_, lean_object* v_result_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_){
_start:
{
lean_object* v_res_3393_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(v_00_u03b1_3383_, v_skip_3384_, v_todo_3385_, v_c_3386_, v_result_3387_, v_a_3388_, v_a_3389_, v_a_3390_, v_a_3391_);
v_res_3393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3393_, 0, _res.v0);
}
lean_dec(v_a_3391_);
lean_dec_ref(v_a_3390_);
lean_dec(v_a_3389_);
lean_dec_ref(v_a_3388_);
return v_res_3393_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object* v_00_u03b1_3394_, lean_object* v_todo_3395_, lean_object* v_as_3396_, size_t v_i_3397_, size_t v_stop_3398_, lean_object* v_b_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3395_, v_as_3396_, v_i_3397_, v_stop_3398_, v_b_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object* v_00_u03b1_3407_, lean_object* v_todo_3408_, lean_object* v_as_3409_, lean_object* v_i_3410_, lean_object* v_stop_3411_, lean_object* v_b_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
size_t v_i_boxed_3418_; size_t v_stop_boxed_3419_; lean_object* v_res_3420_; 
v_i_boxed_3418_ = lean_unbox_usize(v_i_3410_);
lean_dec(v_i_3410_);
v_stop_boxed_3419_ = lean_unbox_usize(v_stop_3411_);
lean_dec(v_stop_3411_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(v_00_u03b1_3407_, v_todo_3408_, v_as_3409_, v_i_boxed_3418_, v_stop_boxed_3419_, v_b_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
v_res_3420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3420_, 0, _res.v0);
}
lean_dec(v___y_3416_);
lean_dec_ref(v___y_3415_);
lean_dec(v___y_3414_);
lean_dec_ref(v___y_3413_);
lean_dec_ref(v_as_3409_);
return v_res_3420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object* v_00_u03b1_3421_, lean_object* v_todo_3422_, lean_object* v_init_3423_, lean_object* v_cs_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
return l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_todo_3422_, v_init_3423_, v_cs_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object* v_00_u03b1_3432_, lean_object* v_todo_3433_, lean_object* v_init_3434_, lean_object* v_cs_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_){
_start:
{
lean_object* v_res_3441_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(v_00_u03b1_3432_, v_todo_3433_, v_init_3434_, v_cs_3435_, v___y_3436_, v___y_3437_, v___y_3438_, v___y_3439_);
v_res_3441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3441_, 0, _res.v0);
}
lean_dec(v___y_3439_);
lean_dec_ref(v___y_3438_);
lean_dec(v___y_3437_);
lean_dec_ref(v___y_3436_);
return v_res_3441_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(lean_object* v_00_u03b1_3442_, lean_object* v_n_3443_, lean_object* v_todo_3444_, lean_object* v_as_3445_, size_t v_i_3446_, size_t v_stop_3447_, lean_object* v_b_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3443_, v_todo_3444_, v_as_3445_, v_i_3446_, v_stop_3447_, v_b_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___boxed(lean_object* v_00_u03b1_3456_, lean_object* v_n_3457_, lean_object* v_todo_3458_, lean_object* v_as_3459_, lean_object* v_i_3460_, lean_object* v_stop_3461_, lean_object* v_b_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_){
_start:
{
size_t v_i_boxed_3468_; size_t v_stop_boxed_3469_; lean_object* v_res_3470_; 
v_i_boxed_3468_ = lean_unbox_usize(v_i_3460_);
lean_dec(v_i_3460_);
v_stop_boxed_3469_ = lean_unbox_usize(v_stop_3461_);
lean_dec(v_stop_3461_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(v_00_u03b1_3456_, v_n_3457_, v_todo_3458_, v_as_3459_, v_i_boxed_3468_, v_stop_boxed_3469_, v_b_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_);
v_res_3470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3470_, 0, _res.v0);
}
lean_dec(v___y_3466_);
lean_dec_ref(v___y_3465_);
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3463_);
lean_dec_ref(v_as_3459_);
lean_dec(v_n_3457_);
return v_res_3470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(lean_object* v_00_u03b1_3471_, lean_object* v_n_3472_, lean_object* v_todo_3473_, lean_object* v_init_3474_, lean_object* v_cs_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
return l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3472_, v_todo_3473_, v_init_3474_, v_cs_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___boxed(lean_object* v_00_u03b1_3483_, lean_object* v_n_3484_, lean_object* v_todo_3485_, lean_object* v_init_3486_, lean_object* v_cs_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_){
_start:
{
lean_object* v_res_3493_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(v_00_u03b1_3483_, v_n_3484_, v_todo_3485_, v_init_3486_, v_cs_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_);
v_res_3493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3493_, 0, _res.v0);
}
lean_dec(v___y_3491_);
lean_dec_ref(v___y_3490_);
lean_dec(v___y_3489_);
lean_dec_ref(v___y_3488_);
lean_dec(v_n_3484_);
return v_res_3493_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object* v_00_u03b1_3494_, lean_object* v_todo_3495_, lean_object* v_as_3496_, size_t v_i_3497_, size_t v_stop_3498_, lean_object* v_b_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_3495_, v_as_3496_, v_i_3497_, v_stop_3498_, v_b_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3507_, lean_object* v_todo_3508_, lean_object* v_as_3509_, lean_object* v_i_3510_, lean_object* v_stop_3511_, lean_object* v_b_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_){
_start:
{
size_t v_i_boxed_3518_; size_t v_stop_boxed_3519_; lean_object* v_res_3520_; 
v_i_boxed_3518_ = lean_unbox_usize(v_i_3510_);
lean_dec(v_i_3510_);
v_stop_boxed_3519_ = lean_unbox_usize(v_stop_3511_);
lean_dec(v_stop_3511_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(v_00_u03b1_3507_, v_todo_3508_, v_as_3509_, v_i_boxed_3518_, v_stop_boxed_3519_, v_b_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_);
v_res_3520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3520_, 0, _res.v0);
}
lean_dec(v___y_3516_);
lean_dec_ref(v___y_3515_);
lean_dec(v___y_3514_);
lean_dec_ref(v___y_3513_);
lean_dec_ref(v_as_3509_);
return v_res_3520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object* v_00_u03b1_3521_, lean_object* v___x_3522_, lean_object* v_k_3523_, lean_object* v_todo_3524_, lean_object* v_range_3525_, lean_object* v_b_3526_, lean_object* v_i_3527_, lean_object* v_hs_3528_, lean_object* v_hl_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v___x_3522_, v_k_3523_, v_todo_3524_, v_range_3525_, v_b_3526_, v_i_3527_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3537_, lean_object* v___x_3538_, lean_object* v_k_3539_, lean_object* v_todo_3540_, lean_object* v_range_3541_, lean_object* v_b_3542_, lean_object* v_i_3543_, lean_object* v_hs_3544_, lean_object* v_hl_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_){
_start:
{
lean_object* v_res_3551_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(v_00_u03b1_3537_, v___x_3538_, v_k_3539_, v_todo_3540_, v_range_3541_, v_b_3542_, v_i_3543_, v_hs_3544_, v_hl_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_);
v_res_3551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3551_, 0, _res.v0);
}
lean_dec(v___y_3549_);
lean_dec_ref(v___y_3548_);
lean_dec(v___y_3547_);
lean_dec_ref(v___y_3546_);
lean_dec(v_i_3543_);
lean_dec_ref(v_range_3541_);
lean_dec(v_k_3539_);
lean_dec_ref(v___x_3538_);
return v_res_3551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(lean_object* v_00_u03b1_3552_, lean_object* v_cs_3553_, lean_object* v_todo_3554_, lean_object* v_init_3555_, lean_object* v_x_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_3553_, v_todo_3554_, v_init_3555_, v_x_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___boxed(lean_object* v_00_u03b1_3564_, lean_object* v_cs_3565_, lean_object* v_todo_3566_, lean_object* v_init_3567_, lean_object* v_x_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
lean_object* v_res_3574_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(v_00_u03b1_3564_, v_cs_3565_, v_todo_3566_, v_init_3567_, v_x_3568_, v___y_3569_, v___y_3570_, v___y_3571_, v___y_3572_);
v_res_3574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3574_, 0, _res.v0);
}
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec_ref(v_cs_3565_);
return v_res_3574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(lean_object* v_00_u03b1_3575_, lean_object* v_n_3576_, lean_object* v_todo_3577_, lean_object* v_as_3578_, size_t v_i_3579_, size_t v_stop_3580_, lean_object* v_b_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_3576_, v_todo_3577_, v_as_3578_, v_i_3579_, v_stop_3580_, v_b_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___boxed(lean_object* v_00_u03b1_3589_, lean_object* v_n_3590_, lean_object* v_todo_3591_, lean_object* v_as_3592_, lean_object* v_i_3593_, lean_object* v_stop_3594_, lean_object* v_b_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_){
_start:
{
size_t v_i_boxed_3601_; size_t v_stop_boxed_3602_; lean_object* v_res_3603_; 
v_i_boxed_3601_ = lean_unbox_usize(v_i_3593_);
lean_dec(v_i_3593_);
v_stop_boxed_3602_ = lean_unbox_usize(v_stop_3594_);
lean_dec(v_stop_3594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(v_00_u03b1_3589_, v_n_3590_, v_todo_3591_, v_as_3592_, v_i_boxed_3601_, v_stop_boxed_3602_, v_b_3595_, v___y_3596_, v___y_3597_, v___y_3598_, v___y_3599_);
v_res_3603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3603_, 0, _res.v0);
}
lean_dec(v___y_3599_);
lean_dec_ref(v___y_3598_);
lean_dec(v___y_3597_);
lean_dec_ref(v___y_3596_);
lean_dec_ref(v_as_3592_);
lean_dec(v_n_3590_);
return v_res_3603_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(lean_object* v_00_u03b1_3604_, lean_object* v___x_3605_, lean_object* v_k_3606_, lean_object* v_n_3607_, lean_object* v_todo_3608_, lean_object* v_range_3609_, lean_object* v_b_3610_, lean_object* v_i_3611_, lean_object* v_hs_3612_, lean_object* v_hl_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v___x_3605_, v_k_3606_, v_n_3607_, v_todo_3608_, v_range_3609_, v_b_3610_, v_i_3611_, v___y_3614_, v___y_3615_, v___y_3616_, v___y_3617_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___boxed(lean_object* v_00_u03b1_3621_, lean_object* v___x_3622_, lean_object* v_k_3623_, lean_object* v_n_3624_, lean_object* v_todo_3625_, lean_object* v_range_3626_, lean_object* v_b_3627_, lean_object* v_i_3628_, lean_object* v_hs_3629_, lean_object* v_hl_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_){
_start:
{
lean_object* v_res_3636_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(v_00_u03b1_3621_, v___x_3622_, v_k_3623_, v_n_3624_, v_todo_3625_, v_range_3626_, v_b_3627_, v_i_3628_, v_hs_3629_, v_hl_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_);
v_res_3636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3636_, 0, _res.v0);
}
lean_dec(v___y_3634_);
lean_dec_ref(v___y_3633_);
lean_dec(v___y_3632_);
lean_dec_ref(v___y_3631_);
lean_dec(v_i_3628_);
lean_dec_ref(v_range_3626_);
lean_dec(v_n_3624_);
lean_dec(v_k_3623_);
lean_dec_ref(v___x_3622_);
return v_res_3636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(lean_object* v_00_u03b1_3637_, lean_object* v_cs_3638_, lean_object* v_n_3639_, lean_object* v_todo_3640_, lean_object* v_init_3641_, lean_object* v_x_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_3638_, v_n_3639_, v_todo_3640_, v_init_3641_, v_x_3642_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___boxed(lean_object* v_00_u03b1_3650_, lean_object* v_cs_3651_, lean_object* v_n_3652_, lean_object* v_todo_3653_, lean_object* v_init_3654_, lean_object* v_x_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_){
_start:
{
lean_object* v_res_3661_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(v_00_u03b1_3650_, v_cs_3651_, v_n_3652_, v_todo_3653_, v_init_3654_, v_x_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v_res_3661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3661_, 0, _res.v0);
}
lean_dec(v___y_3659_);
lean_dec_ref(v___y_3658_);
lean_dec(v___y_3657_);
lean_dec_ref(v___y_3656_);
lean_dec(v_n_3652_);
lean_dec_ref(v_cs_3651_);
return v_res_3661_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_3662_, lean_object* v___x_3663_, lean_object* v_k_3664_, lean_object* v_todo_3665_, lean_object* v_range_3666_, lean_object* v_b_3667_, lean_object* v_i_3668_, lean_object* v_hs_3669_, lean_object* v_hl_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_3663_, v_k_3664_, v_todo_3665_, v_range_3666_, v_b_3667_, v_i_3668_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_3678_, lean_object* v___x_3679_, lean_object* v_k_3680_, lean_object* v_todo_3681_, lean_object* v_range_3682_, lean_object* v_b_3683_, lean_object* v_i_3684_, lean_object* v_hs_3685_, lean_object* v_hl_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_){
_start:
{
lean_object* v_res_3692_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(v_00_u03b1_3678_, v___x_3679_, v_k_3680_, v_todo_3681_, v_range_3682_, v_b_3683_, v_i_3684_, v_hs_3685_, v_hl_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_);
v_res_3692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3692_, 0, _res.v0);
}
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
lean_dec(v___y_3688_);
lean_dec_ref(v___y_3687_);
lean_dec_ref(v_range_3682_);
lean_dec(v_k_3680_);
lean_dec_ref(v___x_3679_);
return v_res_3692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_3693_, lean_object* v_cs_3694_, lean_object* v_todo_3695_, lean_object* v_init_3696_, lean_object* v_x_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3694_, v_todo_3695_, v_init_3696_, v_x_3697_, v___y_3698_, v___y_3699_, v___y_3700_, v___y_3701_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_3705_, lean_object* v_cs_3706_, lean_object* v_todo_3707_, lean_object* v_init_3708_, lean_object* v_x_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
lean_object* v_res_3715_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(v_00_u03b1_3705_, v_cs_3706_, v_todo_3707_, v_init_3708_, v_x_3709_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_);
v_res_3715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3715_, 0, _res.v0);
}
lean_dec(v___y_3713_);
lean_dec_ref(v___y_3712_);
lean_dec(v___y_3711_);
lean_dec_ref(v___y_3710_);
lean_dec_ref(v_cs_3706_);
return v_res_3715_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_3716_, lean_object* v___x_3717_, lean_object* v_k_3718_, lean_object* v_n_3719_, lean_object* v_todo_3720_, lean_object* v_range_3721_, lean_object* v_b_3722_, lean_object* v_i_3723_, lean_object* v_hs_3724_, lean_object* v_hl_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_3717_, v_k_3718_, v_n_3719_, v_todo_3720_, v_range_3721_, v_b_3722_, v_i_3723_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b1_3733_, lean_object* v___x_3734_, lean_object* v_k_3735_, lean_object* v_n_3736_, lean_object* v_todo_3737_, lean_object* v_range_3738_, lean_object* v_b_3739_, lean_object* v_i_3740_, lean_object* v_hs_3741_, lean_object* v_hl_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_){
_start:
{
lean_object* v_res_3748_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(v_00_u03b1_3733_, v___x_3734_, v_k_3735_, v_n_3736_, v_todo_3737_, v_range_3738_, v_b_3739_, v_i_3740_, v_hs_3741_, v_hl_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_);
v_res_3748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3748_, 0, _res.v0);
}
lean_dec(v___y_3746_);
lean_dec_ref(v___y_3745_);
lean_dec(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v_range_3738_);
lean_dec(v_n_3736_);
lean_dec(v_k_3735_);
lean_dec_ref(v___x_3734_);
return v_res_3748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(lean_object* v_00_u03b1_3749_, lean_object* v_cs_3750_, lean_object* v_n_3751_, lean_object* v_todo_3752_, lean_object* v_init_3753_, lean_object* v_x_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3750_, v_n_3751_, v_todo_3752_, v_init_3753_, v_x_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___boxed(lean_object* v_00_u03b1_3762_, lean_object* v_cs_3763_, lean_object* v_n_3764_, lean_object* v_todo_3765_, lean_object* v_init_3766_, lean_object* v_x_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_){
_start:
{
lean_object* v_res_3773_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(v_00_u03b1_3762_, v_cs_3763_, v_n_3764_, v_todo_3765_, v_init_3766_, v_x_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_);
v_res_3773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3773_, 0, _res.v0);
}
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
lean_dec(v___y_3769_);
lean_dec_ref(v___y_3768_);
lean_dec(v_n_3764_);
lean_dec_ref(v_cs_3763_);
return v_res_3773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(lean_object* v_result_3774_, lean_object* v_k_3775_, lean_object* v_c_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_){
_start:
{
lean_object* v___x_3782_; lean_object* v___x_3783_; 
v___x_3782_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3775_);
v___x_3783_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3782_, v___x_3783_, v_c_3776_, v_result_3774_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed(lean_object* v_result_3786_, lean_object* v_k_3787_, lean_object* v_c_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_){
_start:
{
lean_object* v_res_3794_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(v_result_3786_, v_k_3787_, v_c_3788_, v___y_3789_, v___y_3790_, v___y_3791_, v___y_3792_);
v_res_3794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3794_, 0, _res.v0);
}
lean_dec(v___y_3792_);
lean_dec_ref(v___y_3791_);
lean_dec(v___y_3790_);
lean_dec_ref(v___y_3789_);
lean_dec(v_k_3787_);
return v_res_3794_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3795_, lean_object* v_keys_3796_, lean_object* v_vals_3797_, lean_object* v_i_3798_, lean_object* v_acc_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_){
_start:
{
lean_object* v___x_3805_; uint8_t v___x_3806_; 
v___x_3805_ = lean_array_get_size(v_keys_3796_);
v___x_3806_ = lean_nat_dec_lt(v_i_3798_, v___x_3805_);
if (v___x_3806_ == 0)
{
uint8_t v_tag_3807_; 
lean_dec(v_i_3798_);
lean_dec_ref(v_f_3795_);
v_tag_3807_ = 0;
struct lean_results_1 _res = {v_acc_3799_, v_tag_3807_};
return _res;
}
else
{
lean_object* v_k_3808_; lean_object* v_v_3809_; lean_object* v___x_3810_; 
v_k_3808_ = lean_array_fget_borrowed(v_keys_3796_, v_i_3798_);
v_v_3809_ = lean_array_fget_borrowed(v_vals_3797_, v_i_3798_);
lean_inc_ref(v_f_3795_);
lean_inc(v___y_3803_);
lean_inc_ref(v___y_3802_);
lean_inc(v___y_3801_);
lean_inc_ref(v___y_3800_);
lean_inc(v_v_3809_);
lean_inc(v_k_3808_);
v___x_3810_ = lean_apply_8(v_f_3795_, v_acc_3799_, v_k_3808_, v_v_3809_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, lean_box(0));
if (lean_ptr_tag(v___x_3810_) == 0)
{
lean_object* v_a_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; 
v_a_3811_ = lean_ctor_get(v___x_3810_, 0);
lean_inc(v_a_3811_);
lean_dec_ref_known(v___x_3810_, 1);
v___x_3812_ = lean_unsigned_to_nat(1u);
v___x_3813_ = lean_nat_add(v_i_3798_, v___x_3812_);
lean_dec(v_i_3798_);
v_i_3798_ = v___x_3813_;
v_acc_3799_ = v_a_3811_;
goto _start;
}
else
{
lean_dec(v_i_3798_);
lean_dec_ref(v_f_3795_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3810_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3810_);
lean_dec_ref(v___x_3810_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3816_, lean_object* v_keys_3817_, lean_object* v_vals_3818_, lean_object* v_i_3819_, lean_object* v_acc_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_){
_start:
{
lean_object* v_res_3826_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_3816_, v_keys_3817_, v_vals_3818_, v_i_3819_, v_acc_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_);
v_res_3826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3826_, 0, _res.v0);
}
lean_dec(v___y_3824_);
lean_dec_ref(v___y_3823_);
lean_dec(v___y_3822_);
lean_dec_ref(v___y_3821_);
lean_dec_ref(v_vals_3818_);
lean_dec_ref(v_keys_3817_);
return v_res_3826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(lean_object* v_f_3827_, lean_object* v_as_3828_, size_t v_i_3829_, size_t v_stop_3830_, lean_object* v_b_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_){
_start:
{
lean_object* v_a_3838_; lean_object* v___y_3844_; uint8_t v___x_3846_; 
v___x_3846_ = lean_usize_dec_eq(v_i_3829_, v_stop_3830_);
if (v___x_3846_ == 0)
{
lean_object* v___x_3847_; 
v___x_3847_ = lean_array_uget_borrowed(v_as_3828_, v_i_3829_);
switch(lean_obj_tag(v___x_3847_))
{
case 0:
{
lean_object* v_key_3848_; lean_object* v_val_3849_; lean_object* v___x_3850_; 
v_key_3848_ = lean_ctor_get(v___x_3847_, 0);
v_val_3849_ = lean_ctor_get(v___x_3847_, 1);
lean_inc_ref(v_f_3827_);
lean_inc(v___y_3835_);
lean_inc_ref(v___y_3834_);
lean_inc(v___y_3833_);
lean_inc_ref(v___y_3832_);
lean_inc(v_val_3849_);
lean_inc(v_key_3848_);
v___x_3850_ = lean_apply_8(v_f_3827_, v_b_3831_, v_key_3848_, v_val_3849_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_, lean_box(0));
v___y_3844_ = v___x_3850_;
goto v___jp_3843_;
}
case 1:
{
lean_object* v_node_3851_; lean_object* v___x_3852_; 
v_node_3851_ = lean_ctor_get(v___x_3847_, 0);
lean_inc_ref(v_f_3827_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3827_, v_node_3851_, v_b_3831_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
v___x_3852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3852_, 0, _res.v0);
}
v___y_3844_ = v___x_3852_;
goto v___jp_3843_;
}
case 2:
{
v_a_3838_ = v_b_3831_;
goto v___jp_3837_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_3853_; 
lean_dec_ref(v_f_3827_);
v_tag_3853_ = 0;
struct lean_results_1 _res = {v_b_3831_, v_tag_3853_};
return _res;
}
v___jp_3837_:
{
size_t v___x_3839_; size_t v___x_3840_; 
v___x_3839_ = ((size_t)1ULL);
v___x_3840_ = lean_usize_add(v_i_3829_, v___x_3839_);
v_i_3829_ = v___x_3840_;
v_b_3831_ = v_a_3838_;
goto _start;
}
v___jp_3843_:
{
if (lean_ptr_tag(v___y_3844_) == 0)
{
lean_object* v_a_3845_; 
v_a_3845_ = lean_ctor_get(v___y_3844_, 0);
lean_inc(v_a_3845_);
lean_dec_ref_known(v___y_3844_, 1);
v_a_3838_ = v_a_3845_;
goto v___jp_3837_;
}
else
{
lean_dec_ref(v_f_3827_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3844_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3844_);
lean_dec_ref(v___y_3844_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(lean_object* v_f_3854_, lean_object* v_x_3855_, lean_object* v_x_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_){
_start:
{
if (lean_ptr_tag(v_x_3855_) == 0)
{
lean_object* v_es_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; uint8_t v___x_3865_; 
v_es_3862_ = lean_ctor_get(v_x_3855_, 0);
v___x_3863_ = lean_unsigned_to_nat(0u);
v___x_3864_ = lean_array_get_size(v_es_3862_);
v___x_3865_ = lean_nat_dec_lt(v___x_3863_, v___x_3864_);
if (v___x_3865_ == 0)
{
uint8_t v_tag_3866_; 
lean_dec_ref(v_f_3854_);
v_tag_3866_ = 0;
struct lean_results_1 _res = {v_x_3856_, v_tag_3866_};
return _res;
}
else
{
size_t v___x_3867_; size_t v___x_3868_; 
v___x_3867_ = ((size_t)0ULL);
v___x_3868_ = lean_usize_of_nat(v___x_3864_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_3854_, v_es_3862_, v___x_3867_, v___x_3868_, v_x_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
}
}
else
{
lean_object* v_ks_3871_; lean_object* v_vs_3872_; lean_object* v___x_3873_; 
v_ks_3871_ = lean_ctor_get(v_x_3855_, 0);
v_vs_3872_ = lean_ctor_get(v_x_3855_, 1);
v___x_3873_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_3854_, v_ks_3871_, v_vs_3872_, v___x_3873_, v_x_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg___boxed(lean_object* v_f_3876_, lean_object* v_x_3877_, lean_object* v_x_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_){
_start:
{
lean_object* v_res_3884_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3876_, v_x_3877_, v_x_3878_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_);
v_res_3884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3884_, 0, _res.v0);
}
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
lean_dec(v___y_3880_);
lean_dec_ref(v___y_3879_);
lean_dec_ref(v_x_3877_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_3885_, lean_object* v_as_3886_, lean_object* v_i_3887_, lean_object* v_stop_3888_, lean_object* v_b_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_){
_start:
{
size_t v_i_boxed_3895_; size_t v_stop_boxed_3896_; lean_object* v_res_3897_; 
v_i_boxed_3895_ = lean_unbox_usize(v_i_3887_);
lean_dec(v_i_3887_);
v_stop_boxed_3896_ = lean_unbox_usize(v_stop_3888_);
lean_dec(v_stop_3888_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_3885_, v_as_3886_, v_i_boxed_3895_, v_stop_boxed_3896_, v_b_3889_, v___y_3890_, v___y_3891_, v___y_3892_, v___y_3893_);
v_res_3897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3897_, 0, _res.v0);
}
lean_dec(v___y_3893_);
lean_dec_ref(v___y_3892_);
lean_dec(v___y_3891_);
lean_dec_ref(v___y_3890_);
lean_dec_ref(v_as_3886_);
return v_res_3897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(lean_object* v_e_3898_, uint8_t v___x_3899_, lean_object* v___f_3900_, lean_object* v_d_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_){
_start:
{
uint8_t v___x_3907_; lean_object* v___y_3908_; uint8_t v___y_3909_; 
v___x_3907_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_3898_, v___x_3907_, v___x_3899_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_);
v___y_3908_ = _res.v0;
v___y_3909_ = _res.v1;
}
if (v___y_3909_ == 0)
{
lean_object* v_fst_3910_; 
v_fst_3910_ = lean_ctor_get(v___y_3908_, 0);
lean_inc(v_fst_3910_);
if (lean_obj_tag(v_fst_3910_) == 0)
{
lean_object* v___x_3911_; 
lean_dec(v___y_3908_);
v___x_3911_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v___f_3900_, v_d_3901_, v___x_3911_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_);
}
else
{
lean_object* v_snd_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; 
lean_dec_ref(v___f_3900_);
v_snd_3914_ = lean_ctor_get(v___y_3908_, 1);
lean_inc(v_snd_3914_);
lean_dec(v___y_3908_);
v___x_3915_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_3901_);
v___x_3916_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_3901_, v_fst_3910_);
lean_dec(v_fst_3910_);
if (!lean_is_scalar(v___x_3916_))
{
lean_object* v_val_3918_; lean_object* v___x_3919_; 
v_val_3918_ = lean_ctor_get(v___x_3916_, 0);
lean_inc(v_val_3918_);
lean_dec_ref_known(v___x_3916_, 1);
v___x_3919_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3919_, v_snd_3914_, v_val_3918_, v___x_3915_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_);
}
else
{
uint8_t v_tag_3917_; 
lean_dec(v_snd_3914_);
v_tag_3917_ = 0;
struct lean_results_1 _res = {v___x_3915_, v_tag_3917_};
return _res;
}
}
}
else
{
uint8_t v_tag_3922_; 
lean_dec_ref(v___f_3900_);
v_tag_3922_ = 1;
struct lean_results_1 _res = {v___y_3908_, v_tag_3922_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1___boxed(lean_object* v_e_3923_, lean_object* v___x_3924_, lean_object* v___f_3925_, lean_object* v_d_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
uint8_t v___x_1218__boxed_3932_; lean_object* v_res_3933_; 
v___x_1218__boxed_3932_ = lean_unbox(v___x_3924_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_3923_, v___x_1218__boxed_3932_, v___f_3925_, v_d_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_);
v_res_3933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3933_, 0, _res.v0);
}
lean_dec(v___y_3930_);
lean_dec_ref(v___y_3929_);
lean_dec(v___y_3928_);
lean_dec_ref(v___y_3927_);
lean_dec_ref(v_d_3926_);
return v_res_3933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify___redArg(lean_object* v_d_3935_, lean_object* v_e_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_){
_start:
{
lean_object* v___y_3943_; lean_object* v___x_3948_; uint8_t v_transparency_3949_; lean_object* v___f_3950_; uint8_t v___x_3951_; uint8_t v___x_3952_; uint8_t v___x_3953_; 
v___x_3948_ = l_Lean_Meta_Context_config(v_a_3937_);
v_transparency_3949_ = lean_ctor_get_uint8(v___x_3948_, 9);
lean_dec_ref(v___x_3948_);
v___f_3950_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0));
v___x_3951_ = 1;
v___x_3952_ = 2;
v___x_3953_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3949_, v___x_3952_);
if (v___x_3953_ == 0)
{
lean_object* v_keyedConfig_3954_; uint8_t v_trackZetaDelta_3955_; lean_object* v_zetaDeltaSet_3956_; lean_object* v_lctx_3957_; lean_object* v_localInstances_3958_; lean_object* v_defEqCtx_x3f_3959_; lean_object* v_synthPendingDepth_3960_; lean_object* v_customCanUnfoldPredicate_x3f_3961_; uint8_t v_univApprox_3962_; uint8_t v_inTypeClassResolution_3963_; uint8_t v_cacheInferType_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; 
v_keyedConfig_3954_ = lean_ctor_get(v_a_3937_, 0);
v_trackZetaDelta_3955_ = lean_ctor_get_uint8(v_a_3937_, sizeof(void*)*7);
v_zetaDeltaSet_3956_ = lean_ctor_get(v_a_3937_, 1);
v_lctx_3957_ = lean_ctor_get(v_a_3937_, 2);
v_localInstances_3958_ = lean_ctor_get(v_a_3937_, 3);
v_defEqCtx_x3f_3959_ = lean_ctor_get(v_a_3937_, 4);
v_synthPendingDepth_3960_ = lean_ctor_get(v_a_3937_, 5);
v_customCanUnfoldPredicate_x3f_3961_ = lean_ctor_get(v_a_3937_, 6);
v_univApprox_3962_ = lean_ctor_get_uint8(v_a_3937_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3963_ = lean_ctor_get_uint8(v_a_3937_, sizeof(void*)*7 + 2);
v_cacheInferType_3964_ = lean_ctor_get_uint8(v_a_3937_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3954_);
v___x_3965_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3952_, v_keyedConfig_3954_);
lean_inc(v_customCanUnfoldPredicate_x3f_3961_);
lean_inc(v_synthPendingDepth_3960_);
lean_inc(v_defEqCtx_x3f_3959_);
lean_inc_ref(v_localInstances_3958_);
lean_inc_ref(v_lctx_3957_);
lean_inc(v_zetaDeltaSet_3956_);
v___x_3966_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
lean_ctor_set(v___x_3966_, 1, v_zetaDeltaSet_3956_);
lean_ctor_set(v___x_3966_, 2, v_lctx_3957_);
lean_ctor_set(v___x_3966_, 3, v_localInstances_3958_);
lean_ctor_set(v___x_3966_, 4, v_defEqCtx_x3f_3959_);
lean_ctor_set(v___x_3966_, 5, v_synthPendingDepth_3960_);
lean_ctor_set(v___x_3966_, 6, v_customCanUnfoldPredicate_x3f_3961_);
lean_ctor_set_uint8(v___x_3966_, sizeof(void*)*7, v_trackZetaDelta_3955_);
lean_ctor_set_uint8(v___x_3966_, sizeof(void*)*7 + 1, v_univApprox_3962_);
lean_ctor_set_uint8(v___x_3966_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3963_);
lean_ctor_set_uint8(v___x_3966_, sizeof(void*)*7 + 3, v_cacheInferType_3964_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_3936_, v___x_3951_, v___f_3950_, v_d_3935_, v___x_3966_, v_a_3938_, v_a_3939_, v_a_3940_);
v___x_3967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3967_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3966_, 7);
v___y_3943_ = v___x_3967_;
goto v___jp_3942_;
}
else
{
lean_object* v___x_3968_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_3936_, v___x_3951_, v___f_3950_, v_d_3935_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_);
v___x_3968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3968_, 0, _res.v0);
}
v___y_3943_ = v___x_3968_;
goto v___jp_3942_;
}
v___jp_3942_:
{
if (lean_ptr_tag(v___y_3943_) == 0)
{
lean_object* v_a_3944_; uint8_t v_tag_3945_; 
v_a_3944_ = lean_ctor_get(v___y_3943_, 0);
lean_inc(v_a_3944_);
lean_dec_ref_known(v___y_3943_, 1);
v_tag_3945_ = 0;
struct lean_results_1 _res = {v_a_3944_, v_tag_3945_};
return _res;
}
else
{
lean_object* v_a_3946_; uint8_t v_tag_3947_; 
v_a_3946_ = lean_ctor_get(v___y_3943_, 0);
lean_inc(v_a_3946_);
lean_dec_ref_known(v___y_3943_, 1);
v_tag_3947_ = 1;
struct lean_results_1 _res = {v_a_3946_, v_tag_3947_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___boxed(lean_object* v_d_3969_, lean_object* v_e_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_){
_start:
{
lean_object* v_res_3976_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_3969_, v_e_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
v_res_3976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3976_, 0, _res.v0);
}
lean_dec(v_a_3974_);
lean_dec_ref(v_a_3973_);
lean_dec(v_a_3972_);
lean_dec_ref(v_a_3971_);
lean_dec_ref(v_d_3969_);
return v_res_3976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DiscrTree_getUnify(lean_object* v_00_u03b1_3977_, lean_object* v_d_3978_, lean_object* v_e_3979_, lean_object* v_a_3980_, lean_object* v_a_3981_, lean_object* v_a_3982_, lean_object* v_a_3983_){
_start:
{
return l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_3978_, v_e_3979_, v_a_3980_, v_a_3981_, v_a_3982_, v_a_3983_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___boxed(lean_object* v_00_u03b1_3987_, lean_object* v_d_3988_, lean_object* v_e_3989_, lean_object* v_a_3990_, lean_object* v_a_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_){
_start:
{
lean_object* v_res_3995_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_getUnify(v_00_u03b1_3987_, v_d_3988_, v_e_3989_, v_a_3990_, v_a_3991_, v_a_3992_, v_a_3993_);
v_res_3995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3995_, 0, _res.v0);
}
lean_dec(v_a_3993_);
lean_dec_ref(v_a_3992_);
lean_dec(v_a_3991_);
lean_dec_ref(v_a_3990_);
lean_dec_ref(v_d_3988_);
return v_res_3995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(lean_object* v_map_3996_, lean_object* v_f_3997_, lean_object* v_init_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3997_, v_map_3996_, v_init_3998_, v___y_3999_, v___y_4000_, v___y_4001_, v___y_4002_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg___boxed(lean_object* v_map_4006_, lean_object* v_f_4007_, lean_object* v_init_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_){
_start:
{
lean_object* v_res_4014_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(v_map_4006_, v_f_4007_, v_init_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_);
v_res_4014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4014_, 0, _res.v0);
}
lean_dec(v___y_4012_);
lean_dec_ref(v___y_4011_);
lean_dec(v___y_4010_);
lean_dec_ref(v___y_4009_);
lean_dec_ref(v_map_4006_);
return v_res_4014_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(lean_object* v_00_u03c3_4015_, lean_object* v_00_u03b2_4016_, lean_object* v_map_4017_, lean_object* v_f_4018_, lean_object* v_init_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4018_, v_map_4017_, v_init_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___boxed(lean_object* v_00_u03c3_4027_, lean_object* v_00_u03b2_4028_, lean_object* v_map_4029_, lean_object* v_f_4030_, lean_object* v_init_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
lean_object* v_res_4037_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(v_00_u03c3_4027_, v_00_u03b2_4028_, v_map_4029_, v_f_4030_, v_init_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_);
v_res_4037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4037_, 0, _res.v0);
}
lean_dec(v___y_4035_);
lean_dec_ref(v___y_4034_);
lean_dec(v___y_4033_);
lean_dec_ref(v___y_4032_);
lean_dec_ref(v_map_4029_);
return v_res_4037_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(lean_object* v_00_u03c3_4038_, lean_object* v_00_u03b1_4039_, lean_object* v_00_u03b2_4040_, lean_object* v_f_4041_, lean_object* v_x_4042_, lean_object* v_x_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4041_, v_x_4042_, v_x_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___boxed(lean_object* v_00_u03c3_4051_, lean_object* v_00_u03b1_4052_, lean_object* v_00_u03b2_4053_, lean_object* v_f_4054_, lean_object* v_x_4055_, lean_object* v_x_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_){
_start:
{
lean_object* v_res_4062_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(v_00_u03c3_4051_, v_00_u03b1_4052_, v_00_u03b2_4053_, v_f_4054_, v_x_4055_, v_x_4056_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_);
v_res_4062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4062_, 0, _res.v0);
}
lean_dec(v___y_4060_);
lean_dec_ref(v___y_4059_);
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
lean_dec_ref(v_x_4055_);
return v_res_4062_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4063_, lean_object* v_00_u03b2_4064_, lean_object* v_00_u03c3_4065_, lean_object* v_f_4066_, lean_object* v_as_4067_, size_t v_i_4068_, size_t v_stop_4069_, lean_object* v_b_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4066_, v_as_4067_, v_i_4068_, v_stop_4069_, v_b_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4078_, lean_object* v_00_u03b2_4079_, lean_object* v_00_u03c3_4080_, lean_object* v_f_4081_, lean_object* v_as_4082_, lean_object* v_i_4083_, lean_object* v_stop_4084_, lean_object* v_b_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_){
_start:
{
size_t v_i_boxed_4091_; size_t v_stop_boxed_4092_; lean_object* v_res_4093_; 
v_i_boxed_4091_ = lean_unbox_usize(v_i_4083_);
lean_dec(v_i_4083_);
v_stop_boxed_4092_ = lean_unbox_usize(v_stop_4084_);
lean_dec(v_stop_4084_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(v_00_u03b1_4078_, v_00_u03b2_4079_, v_00_u03c3_4080_, v_f_4081_, v_as_4082_, v_i_boxed_4091_, v_stop_boxed_4092_, v_b_4085_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_);
v_res_4093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4093_, 0, _res.v0);
}
lean_dec(v___y_4089_);
lean_dec_ref(v___y_4088_);
lean_dec(v___y_4087_);
lean_dec_ref(v___y_4086_);
lean_dec_ref(v_as_4082_);
return v_res_4093_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(lean_object* v_00_u03c3_4094_, lean_object* v_00_u03b1_4095_, lean_object* v_00_u03b2_4096_, lean_object* v_f_4097_, lean_object* v_keys_4098_, lean_object* v_vals_4099_, lean_object* v_heq_4100_, lean_object* v_i_4101_, lean_object* v_acc_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4097_, v_keys_4098_, v_vals_4099_, v_i_4101_, v_acc_4102_, v___y_4103_, v___y_4104_, v___y_4105_, v___y_4106_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03c3_4110_, lean_object* v_00_u03b1_4111_, lean_object* v_00_u03b2_4112_, lean_object* v_f_4113_, lean_object* v_keys_4114_, lean_object* v_vals_4115_, lean_object* v_heq_4116_, lean_object* v_i_4117_, lean_object* v_acc_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_){
_start:
{
lean_object* v_res_4124_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(v_00_u03c3_4110_, v_00_u03b1_4111_, v_00_u03b2_4112_, v_f_4113_, v_keys_4114_, v_vals_4115_, v_heq_4116_, v_i_4117_, v_acc_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v_res_4124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4124_, 0, _res.v0);
}
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec_ref(v_vals_4115_);
lean_dec_ref(v_keys_4114_);
return v_res_4124_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_DiscrTree_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar = _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar();
lean_mark_persistent(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar);
l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity = _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity();
lean_mark_persistent(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_DiscrTree_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_DiscrTree_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DiscrTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_DiscrTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_DiscrTree_Main(builtin);
}
#ifdef __cplusplus
}
#endif
