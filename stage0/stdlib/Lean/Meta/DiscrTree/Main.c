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
lean_object* l_Lean_Meta_whnfCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_throwIsDefEqStuck___redArg();
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Array_reverse___redArg(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
lean_object* lean_array_get_size(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isStrictImplicit(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_insertKeyValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Meta_DiscrTree_Key_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_mkPathN_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_mkPathN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_DiscrTree_getMatchN_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_DiscrTree_getMatchN_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(lean_object* v_a_18_, lean_object* v_i_19_, lean_object* v_infos_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_array_get_size(v_infos_20_);
v___x_27_ = lean_nat_dec_lt(v_i_19_, v___x_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Meta_isProof(v_a_18_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
return v___x_28_;
}
else
{
lean_object* v_info_29_; uint8_t v_isInstance_30_; uint8_t v___y_32_; 
v_info_29_ = lean_array_fget_borrowed(v_infos_20_, v_i_19_);
v_isInstance_30_ = lean_ctor_get_uint8(v_info_29_, sizeof(void*)*1 + 4);
if (v_isInstance_30_ == 0)
{
uint8_t v___x_48_; 
v___x_48_ = l_Lean_Meta_ParamInfo_isImplicit(v_info_29_);
if (v___x_48_ == 0)
{
uint8_t v___x_49_; 
v___x_49_ = l_Lean_Meta_ParamInfo_isStrictImplicit(v_info_29_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Meta_isProof(v_a_18_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
return v___x_50_;
}
else
{
v___y_32_ = v___x_49_;
goto v___jp_31_;
}
}
else
{
v___y_32_ = v___x_27_;
goto v___jp_31_;
}
}
else
{
lean_object* v___x_51_; lean_object* v___x_52_; 
lean_dec_ref(v_a_18_);
v___x_51_ = lean_box(v___x_27_);
v___x_52_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
return v___x_52_;
}
v___jp_31_:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Meta_isType(v_a_18_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
if (lean_obj_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_47_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_47_ == 0)
{
v___x_36_ = v___x_33_;
v_isShared_37_ = v_isSharedCheck_47_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_a_34_);
lean_dec(v___x_33_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_47_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
uint8_t v___x_38_; 
v___x_38_ = lean_unbox(v_a_34_);
lean_dec(v_a_34_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; lean_object* v___x_41_; 
v___x_39_ = lean_box(v___y_32_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 0, v___x_39_);
v___x_41_ = v___x_36_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v___x_39_);
v___x_41_ = v_reuseFailAlloc_42_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
return v___x_41_;
}
}
else
{
lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_43_ = lean_box(v_isInstance_30_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 0, v___x_43_);
v___x_45_ = v___x_36_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_43_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
}
else
{
return v___x_33_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg___boxed(lean_object* v_a_53_, lean_object* v_i_54_, lean_object* v_infos_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(v_a_53_, v_i_54_, v_infos_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec_ref(v_infos_55_);
lean_dec(v_i_54_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(lean_object* v_infos_62_, lean_object* v_x_63_, lean_object* v_x_64_, lean_object* v_x_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
if (lean_obj_tag(v_x_64_) == 5)
{
lean_object* v_fn_71_; lean_object* v_arg_72_; lean_object* v___x_73_; 
v_fn_71_ = lean_ctor_get(v_x_64_, 0);
lean_inc_ref(v_fn_71_);
v_arg_72_ = lean_ctor_get(v_x_64_, 1);
lean_inc_ref_n(v_arg_72_, 2);
lean_dec_ref_known(v_x_64_, 2);
v___x_73_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(v_arg_72_, v_x_63_, v_infos_62_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
if (lean_obj_tag(v___x_73_) == 0)
{
lean_object* v_a_74_; uint8_t v___x_75_; 
v_a_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_a_74_);
lean_dec_ref_known(v___x_73_, 1);
v___x_75_ = lean_unbox(v_a_74_);
lean_dec(v_a_74_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_76_ = lean_unsigned_to_nat(1u);
v___x_77_ = lean_nat_sub(v_x_63_, v___x_76_);
lean_dec(v_x_63_);
v___x_78_ = lean_array_push(v_x_65_, v_arg_72_);
v_x_63_ = v___x_77_;
v_x_64_ = v_fn_71_;
v_x_65_ = v___x_78_;
goto _start;
}
else
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec_ref(v_arg_72_);
v___x_80_ = lean_unsigned_to_nat(1u);
v___x_81_ = lean_nat_sub(v_x_63_, v___x_80_);
lean_dec(v_x_63_);
v___x_82_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
v___x_83_ = lean_array_push(v_x_65_, v___x_82_);
v_x_63_ = v___x_81_;
v_x_64_ = v_fn_71_;
v_x_65_ = v___x_83_;
goto _start;
}
}
else
{
lean_object* v_a_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_92_; 
lean_dec_ref(v_arg_72_);
lean_dec_ref(v_fn_71_);
lean_dec_ref(v_x_65_);
lean_dec(v_x_63_);
v_a_85_ = lean_ctor_get(v___x_73_, 0);
v_isSharedCheck_92_ = !lean_is_exclusive(v___x_73_);
if (v_isSharedCheck_92_ == 0)
{
v___x_87_ = v___x_73_;
v_isShared_88_ = v_isSharedCheck_92_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_a_85_);
lean_dec(v___x_73_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_92_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_90_; 
if (v_isShared_88_ == 0)
{
v___x_90_ = v___x_87_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v_a_85_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
return v___x_90_;
}
}
}
}
else
{
lean_object* v___x_93_; 
lean_dec_ref(v_x_64_);
lean_dec(v_x_63_);
v___x_93_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_93_, 0, v_x_65_);
return v___x_93_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux___boxed(lean_object* v_infos_94_, lean_object* v_x_95_, lean_object* v_x_96_, lean_object* v_x_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(v_infos_94_, v_x_95_, v_x_96_, v_x_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec_ref(v_infos_94_);
return v_res_103_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(lean_object* v_e_118_){
_start:
{
uint8_t v___x_119_; uint8_t v___x_120_; 
v___x_119_ = l_Lean_Expr_isRawNatLit(v_e_118_);
v___x_120_ = 1;
if (v___x_119_ == 0)
{
lean_object* v_f_121_; uint8_t v___x_122_; 
v_f_121_ = l_Lean_Expr_getAppFn(v_e_118_);
v___x_122_ = l_Lean_Expr_isConst(v_f_121_);
if (v___x_122_ == 0)
{
lean_dec_ref(v_f_121_);
lean_dec_ref(v_e_118_);
return v___x_119_;
}
else
{
lean_object* v_fName_123_; lean_object* v___x_141_; uint8_t v___x_142_; 
v_fName_123_ = l_Lean_Expr_constName_x21(v_f_121_);
lean_dec_ref(v_f_121_);
v___x_141_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_142_ = lean_name_eq(v_fName_123_, v___x_141_);
if (v___x_142_ == 0)
{
goto v___jp_130_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_143_ = l_Lean_Expr_getAppNumArgs(v_e_118_);
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_nat_dec_eq(v___x_143_, v___x_144_);
lean_dec(v___x_143_);
if (v___x_145_ == 0)
{
goto v___jp_130_;
}
else
{
lean_object* v___x_146_; 
lean_dec(v_fName_123_);
v___x_146_ = l_Lean_Expr_appArg_x21(v_e_118_);
lean_dec_ref(v_e_118_);
v_e_118_ = v___x_146_;
goto _start;
}
}
v___jp_124_:
{
lean_object* v___x_125_; uint8_t v___x_126_; 
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2));
v___x_126_ = lean_name_eq(v_fName_123_, v___x_125_);
lean_dec(v_fName_123_);
if (v___x_126_ == 0)
{
lean_dec_ref(v_e_118_);
return v___x_119_;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_127_ = l_Lean_Expr_getAppNumArgs(v_e_118_);
lean_dec_ref(v_e_118_);
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = lean_nat_dec_eq(v___x_127_, v___x_128_);
lean_dec(v___x_127_);
if (v___x_129_ == 0)
{
return v___x_129_;
}
else
{
return v___x_120_;
}
}
}
v___jp_130_:
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5));
v___x_132_ = lean_name_eq(v_fName_123_, v___x_131_);
if (v___x_132_ == 0)
{
goto v___jp_124_;
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_133_ = l_Lean_Expr_getAppNumArgs(v_e_118_);
v___x_134_ = lean_unsigned_to_nat(3u);
v___x_135_ = lean_nat_dec_eq(v___x_133_, v___x_134_);
if (v___x_135_ == 0)
{
lean_dec(v___x_133_);
goto v___jp_124_;
}
else
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
lean_dec(v_fName_123_);
v___x_136_ = lean_unsigned_to_nat(1u);
v___x_137_ = lean_nat_sub(v___x_133_, v___x_136_);
lean_dec(v___x_133_);
v___x_138_ = lean_nat_sub(v___x_137_, v___x_136_);
lean_dec(v___x_137_);
v___x_139_ = l_Lean_Expr_getRevArg_x21(v_e_118_, v___x_138_);
lean_dec_ref(v_e_118_);
v_e_118_ = v___x_139_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v_e_118_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___boxed(lean_object* v_e_148_){
_start:
{
uint8_t v_res_149_; lean_object* v_r_150_; 
v_res_149_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v_e_148_);
v_r_150_ = lean_box(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(lean_object* v_e_153_){
_start:
{
lean_object* v_f_154_; 
v_f_154_ = l_Lean_Expr_getAppFn(v_e_153_);
switch(lean_obj_tag(v_f_154_))
{
case 9:
{
lean_object* v_a_155_; 
lean_dec_ref(v_e_153_);
v_a_155_ = lean_ctor_get(v_f_154_, 0);
lean_inc_ref(v_a_155_);
lean_dec_ref_known(v_f_154_, 1);
if (lean_obj_tag(v_a_155_) == 0)
{
lean_object* v_val_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_163_; 
v_val_156_ = lean_ctor_get(v_a_155_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v_a_155_);
if (v_isSharedCheck_163_ == 0)
{
v___x_158_ = v_a_155_;
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_val_156_);
lean_dec(v_a_155_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_159_ == 0)
{
lean_ctor_set_tag(v___x_158_, 1);
v___x_161_ = v___x_158_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_val_156_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
else
{
lean_object* v___x_164_; 
lean_dec_ref(v_a_155_);
v___x_164_ = lean_box(0);
return v___x_164_;
}
}
case 4:
{
lean_object* v_declName_165_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_declName_165_ = lean_ctor_get(v_f_154_, 0);
lean_inc(v_declName_165_);
lean_dec_ref_known(v_f_154_, 2);
v___x_186_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_187_ = lean_name_eq(v_declName_165_, v___x_186_);
if (v___x_187_ == 0)
{
goto v___jp_175_;
}
else
{
lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
v___x_188_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
v___x_189_ = lean_unsigned_to_nat(1u);
v___x_190_ = lean_nat_dec_eq(v___x_188_, v___x_189_);
lean_dec(v___x_188_);
if (v___x_190_ == 0)
{
goto v___jp_175_;
}
else
{
lean_object* v___x_191_; lean_object* v___x_192_; 
lean_dec(v_declName_165_);
v___x_191_ = l_Lean_Expr_appArg_x21(v_e_153_);
lean_dec_ref(v_e_153_);
v___x_192_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(v___x_191_);
if (lean_obj_tag(v___x_192_) == 0)
{
return v___x_192_;
}
else
{
lean_object* v_val_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_201_; 
v_val_193_ = lean_ctor_get(v___x_192_, 0);
v_isSharedCheck_201_ = !lean_is_exclusive(v___x_192_);
if (v_isSharedCheck_201_ == 0)
{
v___x_195_ = v___x_192_;
v_isShared_196_ = v_isSharedCheck_201_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_val_193_);
lean_dec(v___x_192_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_201_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_197_ = lean_nat_add(v_val_193_, v___x_189_);
lean_dec(v_val_193_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_197_);
v___x_199_ = v___x_195_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_197_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
}
}
v___jp_166_:
{
lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_167_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2));
v___x_168_ = lean_name_eq(v_declName_165_, v___x_167_);
lean_dec(v_declName_165_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; 
lean_dec_ref(v_e_153_);
v___x_169_ = lean_box(0);
return v___x_169_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_170_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
lean_dec_ref(v_e_153_);
v___x_171_ = lean_unsigned_to_nat(0u);
v___x_172_ = lean_nat_dec_eq(v___x_170_, v___x_171_);
lean_dec(v___x_170_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; 
v___x_173_ = lean_box(0);
return v___x_173_;
}
else
{
lean_object* v___x_174_; 
v___x_174_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0));
return v___x_174_;
}
}
}
v___jp_175_:
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5));
v___x_177_ = lean_name_eq(v_declName_165_, v___x_176_);
if (v___x_177_ == 0)
{
goto v___jp_166_;
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_178_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
v___x_179_ = lean_unsigned_to_nat(3u);
v___x_180_ = lean_nat_dec_eq(v___x_178_, v___x_179_);
if (v___x_180_ == 0)
{
lean_dec(v___x_178_);
goto v___jp_166_;
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
lean_dec(v_declName_165_);
v___x_181_ = lean_unsigned_to_nat(1u);
v___x_182_ = lean_nat_sub(v___x_178_, v___x_181_);
lean_dec(v___x_178_);
v___x_183_ = lean_nat_sub(v___x_182_, v___x_181_);
lean_dec(v___x_182_);
v___x_184_ = l_Lean_Expr_getRevArg_x21(v_e_153_, v___x_183_);
lean_dec_ref(v_e_153_);
v_e_153_ = v___x_184_;
goto _start;
}
}
}
}
default: 
{
lean_object* v___x_202_; 
lean_dec_ref(v_f_154_);
lean_dec_ref(v_e_153_);
v___x_202_ = lean_box(0);
return v___x_202_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(lean_object* v_e_203_){
_start:
{
uint8_t v___x_204_; 
lean_inc_ref(v_e_203_);
v___x_204_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v_e_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; 
lean_dec_ref(v_e_203_);
v___x_205_ = lean_box(0);
return v___x_205_;
}
else
{
lean_object* v___x_206_; 
v___x_206_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(v_e_203_);
if (lean_obj_tag(v___x_206_) == 1)
{
lean_object* v_val_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_215_; 
v_val_207_ = lean_ctor_get(v___x_206_, 0);
v_isSharedCheck_215_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_215_ == 0)
{
v___x_209_ = v___x_206_;
v_isShared_210_ = v_isSharedCheck_215_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_val_207_);
lean_dec(v___x_206_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_215_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_211_, 0, v_val_207_);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 0, v___x_211_);
v___x_213_ = v___x_209_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_211_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
else
{
lean_object* v___x_216_; 
lean_dec(v___x_206_);
v___x_216_ = lean_box(0);
return v___x_216_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(lean_object* v_e_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v___x_225_; 
v___x_225_ = lean_whnf(v_e_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_);
if (lean_obj_tag(v___x_225_) == 0)
{
lean_object* v_a_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_236_; 
v_a_226_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_236_ == 0)
{
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_a_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_230_; uint8_t v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_230_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___closed__0));
v___x_231_ = l_Lean_Expr_isConstOf(v_a_226_, v___x_230_);
lean_dec(v_a_226_);
v___x_232_ = lean_box(v___x_231_);
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 0, v___x_232_);
v___x_234_ = v___x_228_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_232_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
else
{
lean_object* v_a_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_244_; 
v_a_237_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_244_ == 0)
{
v___x_239_ = v___x_225_;
v_isShared_240_ = v_isSharedCheck_244_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_a_237_);
lean_dec(v___x_225_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_244_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_242_; 
if (v_isShared_240_ == 0)
{
v___x_242_ = v___x_239_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v_a_237_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType___boxed(lean_object* v_e_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(v_e_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(lean_object* v_fName_265_, lean_object* v_e_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_){
_start:
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__6));
v___x_330_ = lean_name_eq(v_fName_265_, v___x_329_);
if (v___x_330_ == 0)
{
goto v___jp_306_;
}
else
{
lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_331_ = l_Lean_Expr_getAppNumArgs(v_e_266_);
v___x_332_ = lean_unsigned_to_nat(2u);
v___x_333_ = lean_nat_dec_eq(v___x_331_, v___x_332_);
lean_dec(v___x_331_);
if (v___x_333_ == 0)
{
goto v___jp_306_;
}
else
{
lean_object* v___x_334_; uint8_t v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_334_ = l_Lean_Expr_appArg_x21(v_e_266_);
v___x_335_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v___x_334_);
v___x_336_ = lean_box(v___x_335_);
v___x_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
return v___x_337_;
}
}
v___jp_272_:
{
lean_object* v___x_273_; uint8_t v___x_274_; 
v___x_273_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_274_ = lean_name_eq(v_fName_265_, v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = lean_box(v___x_274_);
v___x_276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
return v___x_276_;
}
else
{
lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_277_ = l_Lean_Expr_getAppNumArgs(v_e_266_);
v___x_278_ = lean_unsigned_to_nat(1u);
v___x_279_ = lean_nat_dec_eq(v___x_277_, v___x_278_);
lean_dec(v___x_277_);
v___x_280_ = lean_box(v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
return v___x_281_;
}
}
v___jp_282_:
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__2));
v___x_284_ = lean_name_eq(v_fName_265_, v___x_283_);
if (v___x_284_ == 0)
{
goto v___jp_272_;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = l_Lean_Expr_getAppNumArgs(v_e_266_);
v___x_286_ = lean_unsigned_to_nat(6u);
v___x_287_ = lean_nat_dec_eq(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
lean_dec(v___x_285_);
goto v___jp_272_;
}
else
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_288_ = lean_unsigned_to_nat(1u);
v___x_289_ = lean_nat_sub(v___x_285_, v___x_288_);
lean_dec(v___x_285_);
v___x_290_ = lean_nat_sub(v___x_289_, v___x_288_);
lean_dec(v___x_289_);
v___x_291_ = l_Lean_Expr_getRevArg_x21(v_e_266_, v___x_290_);
v___x_292_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(v___x_291_, v_a_267_, v_a_268_, v_a_269_, v_a_270_);
if (lean_obj_tag(v___x_292_) == 0)
{
lean_object* v_a_293_; uint8_t v___x_294_; 
v_a_293_ = lean_ctor_get(v___x_292_, 0);
v___x_294_ = lean_unbox(v_a_293_);
if (v___x_294_ == 0)
{
return v___x_292_;
}
else
{
lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_304_; 
v_isSharedCheck_304_ = !lean_is_exclusive(v___x_292_);
if (v_isSharedCheck_304_ == 0)
{
lean_object* v_unused_305_; 
v_unused_305_ = lean_ctor_get(v___x_292_, 0);
lean_dec(v_unused_305_);
v___x_296_ = v___x_292_;
v_isShared_297_ = v_isSharedCheck_304_;
goto v_resetjp_295_;
}
else
{
lean_dec(v___x_292_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_304_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; uint8_t v___x_299_; lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_298_ = l_Lean_Expr_appArg_x21(v_e_266_);
v___x_299_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v___x_298_);
v___x_300_ = lean_box(v___x_299_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v___x_300_);
v___x_302_ = v___x_296_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_300_);
v___x_302_ = v_reuseFailAlloc_303_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
return v___x_302_;
}
}
}
}
else
{
return v___x_292_;
}
}
}
}
v___jp_306_:
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___closed__5));
v___x_308_ = lean_name_eq(v_fName_265_, v___x_307_);
if (v___x_308_ == 0)
{
goto v___jp_282_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = l_Lean_Expr_getAppNumArgs(v_e_266_);
v___x_310_ = lean_unsigned_to_nat(4u);
v___x_311_ = lean_nat_dec_eq(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
lean_dec(v___x_309_);
goto v___jp_282_;
}
else
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_312_ = lean_unsigned_to_nat(1u);
v___x_313_ = lean_nat_sub(v___x_309_, v___x_312_);
lean_dec(v___x_309_);
v___x_314_ = l_Lean_Expr_getRevArg_x21(v_e_266_, v___x_313_);
v___x_315_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(v___x_314_, v_a_267_, v_a_268_, v_a_269_, v_a_270_);
if (lean_obj_tag(v___x_315_) == 0)
{
lean_object* v_a_316_; uint8_t v___x_317_; 
v_a_316_ = lean_ctor_get(v___x_315_, 0);
v___x_317_ = lean_unbox(v_a_316_);
if (v___x_317_ == 0)
{
return v___x_315_;
}
else
{
lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_327_; 
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_315_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; 
v_unused_328_ = lean_ctor_get(v___x_315_, 0);
lean_dec(v_unused_328_);
v___x_319_ = v___x_315_;
v_isShared_320_ = v_isSharedCheck_327_;
goto v_resetjp_318_;
}
else
{
lean_dec(v___x_315_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_327_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_321_; uint8_t v___x_322_; lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_321_ = l_Lean_Expr_appArg_x21(v_e_266_);
v___x_322_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral(v___x_321_);
v___x_323_ = lean_box(v___x_322_);
if (v_isShared_320_ == 0)
{
lean_ctor_set(v___x_319_, 0, v___x_323_);
v___x_325_ = v___x_319_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_323_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
}
else
{
return v___x_315_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset___boxed(lean_object* v_fName_338_, lean_object* v_e_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_fName_338_, v_e_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec_ref(v_e_339_);
lean_dec(v_fName_338_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar(lean_object* v_fName_346_, lean_object* v_e_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_fName_346_, v_e_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar___boxed(lean_object* v_fName_354_, lean_object* v_e_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_shouldAddAsStar(v_fName_354_, v_e_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec_ref(v_e_355_);
lean_dec(v_fName_354_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduce(lean_object* v_e_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Lean_Meta_whnfCore(v_e_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
if (lean_obj_tag(v___x_368_) == 0)
{
lean_object* v_a_369_; uint8_t v___x_370_; lean_object* v___x_371_; 
v_a_369_ = lean_ctor_get(v___x_368_, 0);
lean_inc_n(v_a_369_, 2);
lean_dec_ref_known(v___x_368_, 1);
v___x_370_ = 0;
v___x_371_ = l_Lean_Meta_unfoldDefinition_x3f(v_a_369_, v___x_370_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
if (lean_obj_tag(v___x_371_) == 0)
{
lean_object* v_a_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_384_; 
v_a_372_ = lean_ctor_get(v___x_371_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_371_);
if (v_isSharedCheck_384_ == 0)
{
v___x_374_ = v___x_371_;
v_isShared_375_ = v_isSharedCheck_384_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_a_372_);
lean_dec(v___x_371_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_384_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
if (lean_obj_tag(v_a_372_) == 0)
{
lean_object* v___x_376_; 
lean_inc(v_a_369_);
v___x_376_ = l_Lean_Expr_etaExpandedStrict_x3f(v_a_369_);
if (lean_obj_tag(v___x_376_) == 0)
{
lean_object* v___x_378_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v_a_369_);
v___x_378_ = v___x_374_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_a_369_);
v___x_378_ = v_reuseFailAlloc_379_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
return v___x_378_;
}
}
else
{
lean_object* v_val_380_; 
lean_del_object(v___x_374_);
lean_dec(v_a_369_);
v_val_380_ = lean_ctor_get(v___x_376_, 0);
lean_inc(v_val_380_);
lean_dec_ref_known(v___x_376_, 1);
v_e_362_ = v_val_380_;
goto _start;
}
}
else
{
lean_object* v_val_382_; 
lean_del_object(v___x_374_);
lean_dec(v_a_369_);
v_val_382_ = lean_ctor_get(v_a_372_, 0);
lean_inc(v_val_382_);
lean_dec_ref_known(v_a_372_, 1);
v_e_362_ = v_val_382_;
goto _start;
}
}
}
else
{
lean_object* v_a_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_392_; 
lean_dec(v_a_369_);
v_a_385_ = lean_ctor_get(v___x_371_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_371_);
if (v_isSharedCheck_392_ == 0)
{
v___x_387_ = v___x_371_;
v_isShared_388_ = v_isSharedCheck_392_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_a_385_);
lean_dec(v___x_371_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_392_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_390_; 
if (v_isShared_388_ == 0)
{
v___x_390_ = v___x_387_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v_a_385_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
}
else
{
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduce___boxed(lean_object* v_e_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Lean_Meta_DiscrTree_reduce(v_e_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
return v_res_399_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(lean_object* v_fn_400_){
_start:
{
switch(lean_obj_tag(v_fn_400_))
{
case 9:
{
uint8_t v___x_401_; 
v___x_401_ = 0;
return v___x_401_;
}
case 4:
{
uint8_t v___x_402_; 
v___x_402_ = 0;
return v___x_402_;
}
case 1:
{
uint8_t v___x_403_; 
v___x_403_ = 0;
return v___x_403_;
}
case 11:
{
uint8_t v___x_404_; 
v___x_404_ = 0;
return v___x_404_;
}
case 7:
{
uint8_t v___x_405_; 
v___x_405_ = 0;
return v___x_405_;
}
default: 
{
uint8_t v___x_406_; 
v___x_406_ = 1;
return v___x_406_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey___boxed(lean_object* v_fn_407_){
_start:
{
uint8_t v_res_408_; lean_object* v_r_409_; 
v_res_408_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(v_fn_407_);
lean_dec_ref(v_fn_407_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(lean_object* v_e_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_Lean_Meta_whnfCore(v_e_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
if (lean_obj_tag(v___x_416_) == 0)
{
lean_object* v_a_417_; uint8_t v___x_418_; lean_object* v___x_419_; 
v_a_417_ = lean_ctor_get(v___x_416_, 0);
lean_inc_n(v_a_417_, 2);
lean_dec_ref_known(v___x_416_, 1);
v___x_418_ = 0;
v___x_419_ = l_Lean_Meta_unfoldDefinition_x3f(v_a_417_, v___x_418_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
if (lean_obj_tag(v___x_419_) == 0)
{
lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_434_; 
v_a_420_ = lean_ctor_get(v___x_419_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_434_ == 0)
{
v___x_422_ = v___x_419_;
v_isShared_423_ = v_isSharedCheck_434_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_dec(v___x_419_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_434_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
if (lean_obj_tag(v_a_420_) == 0)
{
lean_object* v___x_425_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v_a_417_);
v___x_425_ = v___x_422_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_a_417_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
else
{
lean_object* v_val_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v_val_427_ = lean_ctor_get(v_a_420_, 0);
lean_inc(v_val_427_);
lean_dec_ref_known(v_a_420_, 1);
v___x_428_ = l_Lean_Expr_getAppFn(v_val_427_);
v___x_429_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isBadKey(v___x_428_);
lean_dec_ref(v___x_428_);
if (v___x_429_ == 0)
{
lean_del_object(v___x_422_);
lean_dec(v_a_417_);
v_e_410_ = v_val_427_;
goto _start;
}
else
{
lean_object* v___x_432_; 
lean_dec(v_val_427_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v_a_417_);
v___x_432_ = v___x_422_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_a_417_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
}
}
}
else
{
lean_object* v_a_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_442_; 
lean_dec(v_a_417_);
v_a_435_ = lean_ctor_get(v___x_419_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_442_ == 0)
{
v___x_437_ = v___x_419_;
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_a_435_);
lean_dec(v___x_419_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
if (v_isShared_438_ == 0)
{
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_a_435_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
else
{
return v___x_416_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step___boxed(lean_object* v_e_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(v_e_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
lean_dec(v_a_445_);
lean_dec_ref(v_a_444_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(lean_object* v_declName_450_, lean_object* v___y_451_){
_start:
{
lean_object* v___x_453_; lean_object* v_env_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_453_ = lean_st_ref_get(v___y_451_);
v_env_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc_ref(v_env_454_);
lean_dec(v___x_453_);
v___x_455_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_454_, v_declName_450_);
lean_dec_ref(v_env_454_);
v___x_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg___boxed(lean_object* v_declName_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_457_, v___y_458_);
lean_dec(v___y_458_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0(lean_object* v_declName_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_461_, v___y_465_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___boxed(lean_object* v_declName_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0(v_declName_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(lean_object* v_e_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v___y_482_; lean_object* v___y_483_; lean_object* v___y_484_; lean_object* v___y_485_; lean_object* v___x_491_; uint8_t v_proj_492_; 
v___x_491_ = l_Lean_Meta_Context_config(v_a_476_);
v_proj_492_ = lean_ctor_get_uint8(v___x_491_, 14);
lean_dec_ref(v___x_491_);
if (v_proj_492_ == 0)
{
lean_object* v___x_493_; 
v___x_493_ = l_Lean_Expr_getAppFn(v_e_475_);
if (lean_obj_tag(v___x_493_) == 4)
{
lean_object* v_declName_494_; lean_object* v___x_495_; 
v_declName_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc(v_declName_494_);
lean_dec_ref_known(v___x_493_, 2);
v___x_495_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_494_, v_a_479_);
if (lean_obj_tag(v___x_495_) == 0)
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_509_; 
v_a_496_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_509_ == 0)
{
v___x_498_ = v___x_495_;
v_isShared_499_ = v_isSharedCheck_509_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_495_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_509_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
if (lean_obj_tag(v_a_496_) == 1)
{
lean_object* v_val_500_; uint8_t v_fromClass_501_; 
v_val_500_ = lean_ctor_get(v_a_496_, 0);
lean_inc(v_val_500_);
lean_dec_ref_known(v_a_496_, 1);
v_fromClass_501_ = lean_ctor_get_uint8(v_val_500_, sizeof(void*)*3);
if (v_fromClass_501_ == 0)
{
lean_object* v_numParams_502_; lean_object* v___x_503_; uint8_t v___x_504_; 
v_numParams_502_ = lean_ctor_get(v_val_500_, 1);
lean_inc(v_numParams_502_);
lean_dec(v_val_500_);
v___x_503_ = l_Lean_Expr_getAppNumArgs(v_e_475_);
v___x_504_ = lean_nat_dec_le(v___x_503_, v_numParams_502_);
lean_dec(v_numParams_502_);
lean_dec(v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
lean_del_object(v___x_498_);
v___x_505_ = lean_whnf(v_e_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_);
return v___x_505_;
}
else
{
lean_object* v___x_507_; 
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 0, v_e_475_);
v___x_507_ = v___x_498_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_e_475_);
v___x_507_ = v_reuseFailAlloc_508_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
return v___x_507_;
}
}
}
else
{
lean_dec(v_val_500_);
lean_del_object(v___x_498_);
v___y_482_ = v_a_476_;
v___y_483_ = v_a_477_;
v___y_484_ = v_a_478_;
v___y_485_ = v_a_479_;
goto v___jp_481_;
}
}
else
{
lean_del_object(v___x_498_);
lean_dec(v_a_496_);
v___y_482_ = v_a_476_;
v___y_483_ = v_a_477_;
v___y_484_ = v_a_478_;
v___y_485_ = v_a_479_;
goto v___jp_481_;
}
}
}
else
{
lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_517_; 
lean_dec_ref(v_e_475_);
v_a_510_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_517_ == 0)
{
v___x_512_ = v___x_495_;
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_495_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_515_; 
if (v_isShared_513_ == 0)
{
v___x_515_ = v___x_512_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_a_510_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
}
else
{
lean_dec_ref(v___x_493_);
v___y_482_ = v_a_476_;
v___y_483_ = v_a_477_;
v___y_484_ = v_a_478_;
v___y_485_ = v_a_479_;
goto v___jp_481_;
}
}
else
{
v___y_482_ = v_a_476_;
v___y_483_ = v_a_477_;
v___y_484_ = v_a_478_;
v___y_485_ = v_a_479_;
goto v___jp_481_;
}
v___jp_481_:
{
lean_object* v___x_486_; 
v___x_486_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(v_e_475_, v___y_482_, v___y_483_, v___y_484_, v___y_485_);
if (lean_obj_tag(v___x_486_) == 0)
{
lean_object* v_a_487_; lean_object* v___x_488_; 
v_a_487_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_a_487_);
v___x_488_ = l_Lean_Expr_etaExpandedStrict_x3f(v_a_487_);
if (lean_obj_tag(v___x_488_) == 0)
{
return v___x_486_;
}
else
{
lean_object* v_val_489_; 
lean_dec_ref_known(v___x_486_, 1);
v_val_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_val_489_);
lean_dec_ref_known(v___x_488_, 1);
v_e_475_ = v_val_489_;
v_a_476_ = v___y_482_;
v_a_477_ = v___y_483_;
v_a_478_ = v___y_484_;
v_a_479_ = v___y_485_;
goto _start;
}
}
else
{
return v___x_486_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey___boxed(lean_object* v_e_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(v_e_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT(lean_object* v_e_525_, uint8_t v_root_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
if (v_root_526_ == 0)
{
lean_object* v___x_532_; 
v___x_532_ = l_Lean_Meta_DiscrTree_reduce(v_e_525_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
return v___x_532_;
}
else
{
lean_object* v___x_533_; 
v___x_533_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(v_e_525_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT___boxed(lean_object* v_e_534_, lean_object* v_root_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
uint8_t v_root_boxed_541_; lean_object* v_res_542_; 
v_root_boxed_541_ = lean_unbox(v_root_535_);
v_res_542_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_534_, v_root_boxed_541_, v_a_536_, v_a_537_, v_a_538_, v_a_539_);
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(lean_object* v_n_543_, lean_object* v_todo_544_){
_start:
{
lean_object* v_zero_545_; uint8_t v_isZero_546_; 
v_zero_545_ = lean_unsigned_to_nat(0u);
v_isZero_546_ = lean_nat_dec_eq(v_n_543_, v_zero_545_);
if (v_isZero_546_ == 1)
{
lean_dec(v_n_543_);
return v_todo_544_;
}
else
{
lean_object* v_one_547_; lean_object* v_n_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v_one_547_ = lean_unsigned_to_nat(1u);
v_n_548_ = lean_nat_sub(v_n_543_, v_one_547_);
lean_dec(v_n_543_);
v___x_549_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
v___x_550_ = lean_array_push(v_todo_544_, v___x_549_);
v_n_543_ = v_n_548_;
v_todo_544_ = v___x_550_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(uint8_t v_root_552_, lean_object* v_todo_553_, lean_object* v_e_554_, uint8_t v_noIndexAtArgs_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_v_562_; lean_object* v___y_567_; lean_object* v_todo_568_; uint8_t v___x_571_; 
v___x_571_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_554_);
if (v___x_571_ == 0)
{
lean_object* v___x_572_; 
v___x_572_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_554_, v_root_552_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
if (lean_obj_tag(v___x_572_) == 0)
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_701_; 
v_a_573_ = lean_ctor_get(v___x_572_, 0);
v_isSharedCheck_701_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_701_ == 0)
{
v___x_575_ = v___x_572_;
v_isShared_576_ = v_isSharedCheck_701_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v___x_572_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_701_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_577_; lean_object* v_k_579_; lean_object* v_nargs_580_; lean_object* v_todo_581_; lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_585_; 
v___x_577_ = l_Lean_Expr_getAppFn(v_a_573_);
switch(lean_obj_tag(v___x_577_))
{
case 9:
{
lean_object* v_a_610_; 
lean_del_object(v___x_575_);
lean_dec(v_a_573_);
v_a_610_ = lean_ctor_get(v___x_577_, 0);
lean_inc_ref(v_a_610_);
lean_dec_ref_known(v___x_577_, 1);
v_v_562_ = v_a_610_;
goto v___jp_561_;
}
case 4:
{
lean_object* v_declName_611_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; 
lean_del_object(v___x_575_);
v_declName_611_ = lean_ctor_get(v___x_577_, 0);
if (v_root_552_ == 0)
{
lean_object* v___x_619_; 
lean_inc(v_a_573_);
v___x_619_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v_a_573_);
if (lean_obj_tag(v___x_619_) == 1)
{
lean_object* v_val_620_; 
lean_dec_ref_known(v___x_577_, 2);
lean_dec(v_a_573_);
v_val_620_ = lean_ctor_get(v___x_619_, 0);
lean_inc(v_val_620_);
lean_dec_ref_known(v___x_619_, 1);
v_v_562_ = v_val_620_;
goto v___jp_561_;
}
else
{
lean_object* v___x_621_; 
lean_dec(v___x_619_);
v___x_621_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_declName_611_, v_a_573_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
if (lean_obj_tag(v___x_621_) == 0)
{
lean_object* v_a_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_632_; 
v_a_622_ = lean_ctor_get(v___x_621_, 0);
v_isSharedCheck_632_ = !lean_is_exclusive(v___x_621_);
if (v_isSharedCheck_632_ == 0)
{
v___x_624_ = v___x_621_;
v_isShared_625_ = v_isSharedCheck_632_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_a_622_);
lean_dec(v___x_621_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_632_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
uint8_t v___x_626_; 
v___x_626_ = lean_unbox(v_a_622_);
lean_dec(v_a_622_);
if (v___x_626_ == 0)
{
lean_del_object(v___x_624_);
v___y_613_ = v_a_556_;
v___y_614_ = v_a_557_;
v___y_615_ = v_a_558_;
v___y_616_ = v_a_559_;
goto v___jp_612_;
}
else
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_630_; 
lean_dec_ref_known(v___x_577_, 2);
lean_dec(v_a_573_);
v___x_627_ = lean_box(0);
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v_todo_553_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 0, v___x_628_);
v___x_630_ = v___x_624_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
else
{
lean_object* v_a_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_640_; 
lean_dec_ref_known(v___x_577_, 2);
lean_dec(v_a_573_);
lean_dec_ref(v_todo_553_);
v_a_633_ = lean_ctor_get(v___x_621_, 0);
v_isSharedCheck_640_ = !lean_is_exclusive(v___x_621_);
if (v_isSharedCheck_640_ == 0)
{
v___x_635_ = v___x_621_;
v_isShared_636_ = v_isSharedCheck_640_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_a_633_);
lean_dec(v___x_621_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_640_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_638_; 
if (v_isShared_636_ == 0)
{
v___x_638_ = v___x_635_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_a_633_);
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
}
else
{
v___y_613_ = v_a_556_;
v___y_614_ = v_a_557_;
v___y_615_ = v_a_558_;
v___y_616_ = v_a_559_;
goto v___jp_612_;
}
v___jp_612_:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = l_Lean_Expr_getAppNumArgs(v_a_573_);
lean_inc(v___x_617_);
lean_inc(v_declName_611_);
v___x_618_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_618_, 0, v_declName_611_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
v_k_579_ = v___x_618_;
v_nargs_580_ = v___x_617_;
v_todo_581_ = v_todo_553_;
v___y_582_ = v___y_613_;
v___y_583_ = v___y_614_;
v___y_584_ = v___y_615_;
v___y_585_ = v___y_616_;
goto v___jp_578_;
}
}
case 11:
{
lean_object* v_typeName_641_; lean_object* v_idx_642_; lean_object* v_struct_643_; lean_object* v___x_644_; lean_object* v___y_646_; lean_object* v_env_650_; uint8_t v___x_651_; 
lean_del_object(v___x_575_);
v_typeName_641_ = lean_ctor_get(v___x_577_, 0);
v_idx_642_ = lean_ctor_get(v___x_577_, 1);
v_struct_643_ = lean_ctor_get(v___x_577_, 2);
v___x_644_ = lean_st_ref_get(v_a_559_);
v_env_650_ = lean_ctor_get(v___x_644_, 0);
lean_inc_ref(v_env_650_);
lean_dec(v___x_644_);
v___x_651_ = l_Lean_isClass(v_env_650_, v_typeName_641_);
lean_dec_ref(v_env_650_);
if (v___x_651_ == 0)
{
lean_inc_ref(v_struct_643_);
v___y_646_ = v_struct_643_;
goto v___jp_645_;
}
else
{
lean_object* v___x_652_; 
lean_inc_ref(v_struct_643_);
v___x_652_ = l_Lean_Meta_DiscrTree_mkNoindexAnnotation(v_struct_643_);
v___y_646_ = v___x_652_;
goto v___jp_645_;
}
v___jp_645_:
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_647_ = l_Lean_Expr_getAppNumArgs(v_a_573_);
lean_inc(v___x_647_);
lean_inc(v_idx_642_);
lean_inc(v_typeName_641_);
v___x_648_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_648_, 0, v_typeName_641_);
lean_ctor_set(v___x_648_, 1, v_idx_642_);
lean_ctor_set(v___x_648_, 2, v___x_647_);
v___x_649_ = lean_array_push(v_todo_553_, v___y_646_);
v_k_579_ = v___x_648_;
v_nargs_580_ = v___x_647_;
v_todo_581_ = v___x_649_;
v___y_582_ = v_a_556_;
v___y_583_ = v_a_557_;
v___y_584_ = v_a_558_;
v___y_585_ = v_a_559_;
goto v___jp_578_;
}
}
case 1:
{
lean_object* v_fvarId_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
lean_del_object(v___x_575_);
v_fvarId_653_ = lean_ctor_get(v___x_577_, 0);
v___x_654_ = l_Lean_Expr_getAppNumArgs(v_a_573_);
lean_inc(v___x_654_);
lean_inc(v_fvarId_653_);
v___x_655_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_655_, 0, v_fvarId_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
v_k_579_ = v___x_655_;
v_nargs_580_ = v___x_654_;
v_todo_581_ = v_todo_553_;
v___y_582_ = v_a_556_;
v___y_583_ = v_a_557_;
v___y_584_ = v_a_558_;
v___y_585_ = v_a_559_;
goto v___jp_578_;
}
case 2:
{
lean_object* v_mvarId_656_; lean_object* v___x_657_; uint8_t v___x_658_; 
lean_dec(v_a_573_);
v_mvarId_656_ = lean_ctor_get(v___x_577_, 0);
lean_inc(v_mvarId_656_);
lean_dec_ref_known(v___x_577_, 1);
v___x_657_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId));
v___x_658_ = l_Lean_instBEqMVarId_beq(v_mvarId_656_, v___x_657_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; 
lean_del_object(v___x_575_);
v___x_659_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_656_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
if (lean_obj_tag(v___x_659_) == 0)
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_675_; 
v_a_660_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_675_ == 0)
{
v___x_662_ = v___x_659_;
v_isShared_663_ = v_isSharedCheck_675_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_659_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_675_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
uint8_t v___x_664_; 
v___x_664_ = lean_unbox(v_a_660_);
lean_dec(v_a_660_);
if (v___x_664_ == 0)
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_665_ = lean_box(0);
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_665_);
lean_ctor_set(v___x_666_, 1, v_todo_553_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_666_);
v___x_668_ = v___x_662_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_666_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
else
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_673_; 
v___x_670_ = lean_box(1);
v___x_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
lean_ctor_set(v___x_671_, 1, v_todo_553_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_671_);
v___x_673_ = v___x_662_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_671_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
}
else
{
lean_object* v_a_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
lean_dec_ref(v_todo_553_);
v_a_676_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_683_ == 0)
{
v___x_678_ = v___x_659_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_a_676_);
lean_dec(v___x_659_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_a_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_687_; 
lean_dec(v_mvarId_656_);
v___x_684_ = lean_box(0);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
lean_ctor_set(v___x_685_, 1, v_todo_553_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_685_);
v___x_687_ = v___x_575_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v___x_685_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
case 7:
{
lean_object* v_binderType_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
lean_dec(v_a_573_);
v_binderType_689_ = lean_ctor_get(v___x_577_, 1);
lean_inc_ref(v_binderType_689_);
lean_dec_ref_known(v___x_577_, 3);
v___x_690_ = lean_box(5);
v___x_691_ = lean_array_push(v_todo_553_, v_binderType_689_);
v___x_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_692_, 0, v___x_690_);
lean_ctor_set(v___x_692_, 1, v___x_691_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_692_);
v___x_694_ = v___x_575_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v___x_692_);
v___x_694_ = v_reuseFailAlloc_695_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
return v___x_694_;
}
}
default: 
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_699_; 
lean_dec_ref(v___x_577_);
lean_dec(v_a_573_);
v___x_696_ = lean_box(1);
v___x_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
lean_ctor_set(v___x_697_, 1, v_todo_553_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_697_);
v___x_699_ = v___x_575_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_697_);
v___x_699_ = v_reuseFailAlloc_700_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
return v___x_699_;
}
}
}
v___jp_578_:
{
lean_object* v___x_586_; 
lean_inc(v_nargs_580_);
v___x_586_ = l_Lean_Meta_getFunInfoNArgs(v___x_577_, v_nargs_580_, v___y_582_, v___y_583_, v___y_584_, v___y_585_);
if (lean_obj_tag(v___x_586_) == 0)
{
if (v_noIndexAtArgs_555_ == 0)
{
lean_object* v_a_587_; lean_object* v_paramInfo_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v_a_587_ = lean_ctor_get(v___x_586_, 0);
lean_inc(v_a_587_);
lean_dec_ref_known(v___x_586_, 1);
v_paramInfo_588_ = lean_ctor_get(v_a_587_, 0);
lean_inc_ref(v_paramInfo_588_);
lean_dec(v_a_587_);
v___x_589_ = lean_unsigned_to_nat(1u);
v___x_590_ = lean_nat_sub(v_nargs_580_, v___x_589_);
lean_dec(v_nargs_580_);
v___x_591_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(v_paramInfo_588_, v___x_590_, v_a_573_, v_todo_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_);
lean_dec_ref(v_paramInfo_588_);
if (lean_obj_tag(v___x_591_) == 0)
{
lean_object* v_a_592_; 
v_a_592_ = lean_ctor_get(v___x_591_, 0);
lean_inc(v_a_592_);
lean_dec_ref_known(v___x_591_, 1);
v___y_567_ = v_k_579_;
v_todo_568_ = v_a_592_;
goto v___jp_566_;
}
else
{
lean_object* v_a_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_600_; 
lean_dec(v_k_579_);
v_a_593_ = lean_ctor_get(v___x_591_, 0);
v_isSharedCheck_600_ = !lean_is_exclusive(v___x_591_);
if (v_isSharedCheck_600_ == 0)
{
v___x_595_ = v___x_591_;
v_isShared_596_ = v_isSharedCheck_600_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_a_593_);
lean_dec(v___x_591_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_600_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_598_; 
if (v_isShared_596_ == 0)
{
v___x_598_ = v___x_595_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v_a_593_);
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
lean_object* v___x_601_; 
lean_dec_ref_known(v___x_586_, 1);
lean_dec(v_a_573_);
v___x_601_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(v_nargs_580_, v_todo_581_);
v___y_567_ = v_k_579_;
v_todo_568_ = v___x_601_;
goto v___jp_566_;
}
}
else
{
lean_object* v_a_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_609_; 
lean_dec_ref(v_todo_581_);
lean_dec(v_nargs_580_);
lean_dec(v_k_579_);
lean_dec(v_a_573_);
v_a_602_ = lean_ctor_get(v___x_586_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_586_);
if (v_isSharedCheck_609_ == 0)
{
v___x_604_ = v___x_586_;
v_isShared_605_ = v_isSharedCheck_609_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_a_602_);
lean_dec(v___x_586_);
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
else
{
lean_object* v_a_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_709_; 
lean_dec_ref(v_todo_553_);
v_a_702_ = lean_ctor_get(v___x_572_, 0);
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_572_);
if (v_isSharedCheck_709_ == 0)
{
v___x_704_ = v___x_572_;
v_isShared_705_ = v_isSharedCheck_709_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_a_702_);
lean_dec(v___x_572_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_709_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_707_; 
if (v_isShared_705_ == 0)
{
v___x_707_ = v___x_704_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v_a_702_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
}
else
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
lean_dec_ref(v_e_554_);
v___x_710_ = lean_box(0);
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v_todo_553_);
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
v___jp_561_:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_563_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_563_, 0, v_v_562_);
v___x_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
lean_ctor_set(v___x_564_, 1, v_todo_553_);
v___x_565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
return v___x_565_;
}
v___jp_566_:
{
lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v___y_567_);
lean_ctor_set(v___x_569_, 1, v_todo_568_);
v___x_570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_570_, 0, v___x_569_);
return v___x_570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs___boxed(lean_object* v_root_713_, lean_object* v_todo_714_, lean_object* v_e_715_, lean_object* v_noIndexAtArgs_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_){
_start:
{
uint8_t v_root_boxed_722_; uint8_t v_noIndexAtArgs_boxed_723_; lean_object* v_res_724_; 
v_root_boxed_722_ = lean_unbox(v_root_713_);
v_noIndexAtArgs_boxed_723_ = lean_unbox(v_noIndexAtArgs_716_);
v_res_724_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(v_root_boxed_722_, v_todo_714_, v_e_715_, v_noIndexAtArgs_boxed_723_, v_a_717_, v_a_718_, v_a_719_, v_a_720_);
lean_dec(v_a_720_);
lean_dec_ref(v_a_719_);
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux(uint8_t v_root_725_, lean_object* v_todo_726_, lean_object* v_keys_727_, uint8_t v_noIndexAtArgs_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_734_ = lean_array_get_size(v_todo_726_);
v___x_735_ = lean_unsigned_to_nat(0u);
v___x_736_ = lean_nat_dec_eq(v___x_734_, v___x_735_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v_e_740_; lean_object* v_todo_741_; lean_object* v___x_742_; 
v___x_737_ = l_Lean_instInhabitedExpr;
v___x_738_ = lean_unsigned_to_nat(1u);
v___x_739_ = lean_nat_sub(v___x_734_, v___x_738_);
v_e_740_ = lean_array_get(v___x_737_, v_todo_726_, v___x_739_);
lean_dec(v___x_739_);
v_todo_741_ = lean_array_pop(v_todo_726_);
v___x_742_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(v_root_725_, v_todo_741_, v_e_740_, v_noIndexAtArgs_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
if (lean_obj_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v_fst_744_; lean_object* v_snd_745_; lean_object* v___x_746_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_742_, 1);
v_fst_744_ = lean_ctor_get(v_a_743_, 0);
lean_inc(v_fst_744_);
v_snd_745_ = lean_ctor_get(v_a_743_, 1);
lean_inc(v_snd_745_);
lean_dec(v_a_743_);
v___x_746_ = lean_array_push(v_keys_727_, v_fst_744_);
v_root_725_ = v___x_736_;
v_todo_726_ = v_snd_745_;
v_keys_727_ = v___x_746_;
goto _start;
}
else
{
lean_object* v_a_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_755_; 
lean_dec_ref(v_keys_727_);
v_a_748_ = lean_ctor_get(v___x_742_, 0);
v_isSharedCheck_755_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_755_ == 0)
{
v___x_750_ = v___x_742_;
v_isShared_751_ = v_isSharedCheck_755_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_a_748_);
lean_dec(v___x_742_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_755_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_753_; 
if (v_isShared_751_ == 0)
{
v___x_753_ = v___x_750_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_a_748_);
v___x_753_ = v_reuseFailAlloc_754_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
return v___x_753_;
}
}
}
}
else
{
lean_object* v___x_756_; 
lean_dec_ref(v_todo_726_);
v___x_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_756_, 0, v_keys_727_);
return v___x_756_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux___boxed(lean_object* v_root_757_, lean_object* v_todo_758_, lean_object* v_keys_759_, lean_object* v_noIndexAtArgs_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_){
_start:
{
uint8_t v_root_boxed_766_; uint8_t v_noIndexAtArgs_boxed_767_; lean_object* v_res_768_; 
v_root_boxed_766_ = lean_unbox(v_root_757_);
v_noIndexAtArgs_boxed_767_ = lean_unbox(v_noIndexAtArgs_760_);
v_res_768_ = l_Lean_Meta_DiscrTree_mkPathAux(v_root_boxed_766_, v_todo_758_, v_keys_759_, v_noIndexAtArgs_boxed_767_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
return v_res_768_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity(void){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = lean_unsigned_to_nat(8u);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath(lean_object* v_e_770_, uint8_t v_noIndexAtArgs_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_){
_start:
{
lean_object* v___y_778_; lean_object* v___x_795_; uint8_t v_transparency_796_; lean_object* v___x_797_; lean_object* v_todo_798_; uint8_t v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; uint8_t v___x_802_; 
v___x_795_ = l_Lean_Meta_Context_config(v_a_772_);
v_transparency_796_ = lean_ctor_get_uint8(v___x_795_, 9);
lean_dec_ref(v___x_795_);
v___x_797_ = lean_unsigned_to_nat(8u);
v_todo_798_ = lean_mk_empty_array_with_capacity(v___x_797_);
v___x_799_ = 1;
lean_inc_ref(v_todo_798_);
v___x_800_ = lean_array_push(v_todo_798_, v_e_770_);
v___x_801_ = 2;
v___x_802_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_796_, v___x_801_);
if (v___x_802_ == 0)
{
lean_object* v_keyedConfig_803_; uint8_t v_trackZetaDelta_804_; lean_object* v_zetaDeltaSet_805_; lean_object* v_lctx_806_; lean_object* v_localInstances_807_; lean_object* v_defEqCtx_x3f_808_; lean_object* v_synthPendingDepth_809_; lean_object* v_customCanUnfoldPredicate_x3f_810_; uint8_t v_univApprox_811_; uint8_t v_inTypeClassResolution_812_; uint8_t v_cacheInferType_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v_keyedConfig_803_ = lean_ctor_get(v_a_772_, 0);
v_trackZetaDelta_804_ = lean_ctor_get_uint8(v_a_772_, sizeof(void*)*7);
v_zetaDeltaSet_805_ = lean_ctor_get(v_a_772_, 1);
v_lctx_806_ = lean_ctor_get(v_a_772_, 2);
v_localInstances_807_ = lean_ctor_get(v_a_772_, 3);
v_defEqCtx_x3f_808_ = lean_ctor_get(v_a_772_, 4);
v_synthPendingDepth_809_ = lean_ctor_get(v_a_772_, 5);
v_customCanUnfoldPredicate_x3f_810_ = lean_ctor_get(v_a_772_, 6);
v_univApprox_811_ = lean_ctor_get_uint8(v_a_772_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_812_ = lean_ctor_get_uint8(v_a_772_, sizeof(void*)*7 + 2);
v_cacheInferType_813_ = lean_ctor_get_uint8(v_a_772_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_803_);
v___x_814_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_801_, v_keyedConfig_803_);
lean_inc(v_customCanUnfoldPredicate_x3f_810_);
lean_inc(v_synthPendingDepth_809_);
lean_inc(v_defEqCtx_x3f_808_);
lean_inc_ref(v_localInstances_807_);
lean_inc_ref(v_lctx_806_);
lean_inc(v_zetaDeltaSet_805_);
v___x_815_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v_zetaDeltaSet_805_);
lean_ctor_set(v___x_815_, 2, v_lctx_806_);
lean_ctor_set(v___x_815_, 3, v_localInstances_807_);
lean_ctor_set(v___x_815_, 4, v_defEqCtx_x3f_808_);
lean_ctor_set(v___x_815_, 5, v_synthPendingDepth_809_);
lean_ctor_set(v___x_815_, 6, v_customCanUnfoldPredicate_x3f_810_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*7, v_trackZetaDelta_804_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*7 + 1, v_univApprox_811_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*7 + 2, v_inTypeClassResolution_812_);
lean_ctor_set_uint8(v___x_815_, sizeof(void*)*7 + 3, v_cacheInferType_813_);
v___x_816_ = l_Lean_Meta_DiscrTree_mkPathAux(v___x_799_, v___x_800_, v_todo_798_, v_noIndexAtArgs_771_, v___x_815_, v_a_773_, v_a_774_, v_a_775_);
lean_dec_ref_known(v___x_815_, 7);
v___y_778_ = v___x_816_;
goto v___jp_777_;
}
else
{
lean_object* v___x_817_; 
v___x_817_ = l_Lean_Meta_DiscrTree_mkPathAux(v___x_799_, v___x_800_, v_todo_798_, v_noIndexAtArgs_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_);
v___y_778_ = v___x_817_;
goto v___jp_777_;
}
v___jp_777_:
{
if (lean_obj_tag(v___y_778_) == 0)
{
lean_object* v_a_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_786_; 
v_a_779_ = lean_ctor_get(v___y_778_, 0);
v_isSharedCheck_786_ = !lean_is_exclusive(v___y_778_);
if (v_isSharedCheck_786_ == 0)
{
v___x_781_ = v___y_778_;
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_a_779_);
lean_dec(v___y_778_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v___x_784_; 
if (v_isShared_782_ == 0)
{
v___x_784_ = v___x_781_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_a_779_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
else
{
lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_794_; 
v_a_787_ = lean_ctor_get(v___y_778_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___y_778_);
if (v_isSharedCheck_794_ == 0)
{
v___x_789_ = v___y_778_;
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_dec(v___y_778_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_787_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath___boxed(lean_object* v_e_818_, lean_object* v_noIndexAtArgs_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_825_; lean_object* v_res_826_; 
v_noIndexAtArgs_boxed_825_ = lean_unbox(v_noIndexAtArgs_819_);
v_res_826_ = l_Lean_Meta_DiscrTree_mkPath(v_e_818_, v_noIndexAtArgs_boxed_825_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
lean_dec(v_a_823_);
lean_dec_ref(v_a_822_);
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg(lean_object* v_inst_827_, lean_object* v_d_828_, lean_object* v_e_829_, lean_object* v_v_830_, uint8_t v_noIndexAtArgs_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_){
_start:
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_Meta_DiscrTree_mkPath(v_e_829_, v_noIndexAtArgs_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_);
if (lean_obj_tag(v___x_837_) == 0)
{
lean_object* v_a_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_846_; 
v_a_838_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_846_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_846_ == 0)
{
v___x_840_ = v___x_837_;
v_isShared_841_ = v_isSharedCheck_846_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_a_838_);
lean_dec(v___x_837_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_846_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_842_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_827_, v_d_828_, v_a_838_, v_v_830_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 0, v___x_842_);
v___x_844_ = v___x_840_;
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
else
{
lean_object* v_a_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_854_; 
lean_dec(v_v_830_);
lean_dec_ref(v_d_828_);
lean_dec_ref(v_inst_827_);
v_a_847_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_854_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_854_ == 0)
{
v___x_849_ = v___x_837_;
v_isShared_850_ = v_isSharedCheck_854_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_a_847_);
lean_dec(v___x_837_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_854_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_852_; 
if (v_isShared_850_ == 0)
{
v___x_852_ = v___x_849_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_a_847_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg___boxed(lean_object* v_inst_855_, lean_object* v_d_856_, lean_object* v_e_857_, lean_object* v_v_858_, lean_object* v_noIndexAtArgs_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_865_; lean_object* v_res_866_; 
v_noIndexAtArgs_boxed_865_ = lean_unbox(v_noIndexAtArgs_859_);
v_res_866_ = l_Lean_Meta_DiscrTree_insert___redArg(v_inst_855_, v_d_856_, v_e_857_, v_v_858_, v_noIndexAtArgs_boxed_865_, v_a_860_, v_a_861_, v_a_862_, v_a_863_);
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert(lean_object* v_00_u03b1_867_, lean_object* v_inst_868_, lean_object* v_d_869_, lean_object* v_e_870_, lean_object* v_v_871_, uint8_t v_noIndexAtArgs_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l_Lean_Meta_DiscrTree_insert___redArg(v_inst_868_, v_d_869_, v_e_870_, v_v_871_, v_noIndexAtArgs_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___boxed(lean_object* v_00_u03b1_879_, lean_object* v_inst_880_, lean_object* v_d_881_, lean_object* v_e_882_, lean_object* v_v_883_, lean_object* v_noIndexAtArgs_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_890_; lean_object* v_res_891_; 
v_noIndexAtArgs_boxed_890_ = lean_unbox(v_noIndexAtArgs_884_);
v_res_891_ = l_Lean_Meta_DiscrTree_insert(v_00_u03b1_879_, v_inst_880_, v_d_881_, v_e_882_, v_v_883_, v_noIndexAtArgs_boxed_890_, v_a_885_, v_a_886_, v_a_887_, v_a_888_);
lean_dec(v_a_888_);
lean_dec_ref(v_a_887_);
lean_dec(v_a_886_);
lean_dec_ref(v_a_885_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_mkPathN_spec__0(size_t v_sz_892_, size_t v_i_893_, lean_object* v_bs_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
uint8_t v___x_900_; 
v___x_900_ = lean_usize_dec_lt(v_i_893_, v_sz_892_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; 
v___x_901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_901_, 0, v_bs_894_);
return v___x_901_;
}
else
{
lean_object* v_v_902_; lean_object* v___x_903_; lean_object* v_bs_x27_904_; lean_object* v_a_906_; lean_object* v___x_911_; 
v_v_902_ = lean_array_uget(v_bs_894_, v_i_893_);
v___x_903_ = lean_unsigned_to_nat(0u);
v_bs_x27_904_ = lean_array_uset(v_bs_894_, v_i_893_, v___x_903_);
lean_inc(v_v_902_);
v___x_911_ = l_Lean_Meta_isProof(v_v_902_, v___y_895_, v___y_896_, v___y_897_, v___y_898_);
if (lean_obj_tag(v___x_911_) == 0)
{
lean_object* v_a_912_; uint8_t v___x_913_; 
v_a_912_ = lean_ctor_get(v___x_911_, 0);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_911_, 1);
v___x_913_ = lean_unbox(v_a_912_);
lean_dec(v_a_912_);
if (v___x_913_ == 0)
{
v_a_906_ = v_v_902_;
goto v___jp_905_;
}
else
{
lean_object* v___x_914_; 
lean_dec(v_v_902_);
v___x_914_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
v_a_906_ = v___x_914_;
goto v___jp_905_;
}
}
else
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
lean_dec_ref(v_bs_x27_904_);
lean_dec(v_v_902_);
v_a_915_ = lean_ctor_get(v___x_911_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_911_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_911_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_911_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
v___jp_905_:
{
size_t v___x_907_; size_t v___x_908_; lean_object* v___x_909_; 
v___x_907_ = ((size_t)1ULL);
v___x_908_ = lean_usize_add(v_i_893_, v___x_907_);
v___x_909_ = lean_array_uset(v_bs_x27_904_, v_i_893_, v_a_906_);
v_i_893_ = v___x_908_;
v_bs_894_ = v___x_909_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_mkPathN_spec__0___boxed(lean_object* v_sz_923_, lean_object* v_i_924_, lean_object* v_bs_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
size_t v_sz_boxed_931_; size_t v_i_boxed_932_; lean_object* v_res_933_; 
v_sz_boxed_931_ = lean_unbox_usize(v_sz_923_);
lean_dec(v_sz_923_);
v_i_boxed_932_ = lean_unbox_usize(v_i_924_);
lean_dec(v_i_924_);
v_res_933_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_mkPathN_spec__0(v_sz_boxed_931_, v_i_boxed_932_, v_bs_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN___lam__0(lean_object* v___x_934_, uint8_t v_noIndexAtArgs_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
size_t v_sz_941_; size_t v___x_942_; lean_object* v___x_943_; 
v_sz_941_ = lean_array_size(v___x_934_);
v___x_942_ = ((size_t)0ULL);
v___x_943_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_mkPathN_spec__0(v_sz_941_, v___x_942_, v___x_934_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
if (lean_obj_tag(v___x_943_) == 0)
{
lean_object* v_a_944_; uint8_t v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v_a_944_ = lean_ctor_get(v___x_943_, 0);
lean_inc(v_a_944_);
lean_dec_ref_known(v___x_943_, 1);
v___x_945_ = 0;
v___x_946_ = lean_unsigned_to_nat(8u);
v___x_947_ = lean_mk_empty_array_with_capacity(v___x_946_);
v___x_948_ = l_Lean_Meta_DiscrTree_mkPathAux(v___x_945_, v_a_944_, v___x_947_, v_noIndexAtArgs_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
return v___x_948_;
}
else
{
lean_object* v_a_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_956_; 
v_a_949_ = lean_ctor_get(v___x_943_, 0);
v_isSharedCheck_956_ = !lean_is_exclusive(v___x_943_);
if (v_isSharedCheck_956_ == 0)
{
v___x_951_ = v___x_943_;
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_a_949_);
lean_dec(v___x_943_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_954_; 
if (v_isShared_952_ == 0)
{
v___x_954_ = v___x_951_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_a_949_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN___lam__0___boxed(lean_object* v___x_957_, lean_object* v_noIndexAtArgs_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_964_; lean_object* v_res_965_; 
v_noIndexAtArgs_boxed_964_ = lean_unbox(v_noIndexAtArgs_958_);
v_res_965_ = l_Lean_Meta_DiscrTree_mkPathN___lam__0(v___x_957_, v_noIndexAtArgs_boxed_964_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN(lean_object* v_es_966_, uint8_t v_noIndexAtArgs_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_){
_start:
{
lean_object* v___y_974_; lean_object* v___x_991_; uint8_t v_transparency_992_; lean_object* v___x_993_; uint8_t v___x_994_; uint8_t v___x_995_; 
v___x_991_ = l_Lean_Meta_Context_config(v_a_968_);
v_transparency_992_ = lean_ctor_get_uint8(v___x_991_, 9);
lean_dec_ref(v___x_991_);
v___x_993_ = l_Array_reverse___redArg(v_es_966_);
v___x_994_ = 2;
v___x_995_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_992_, v___x_994_);
if (v___x_995_ == 0)
{
lean_object* v_keyedConfig_996_; uint8_t v_trackZetaDelta_997_; lean_object* v_zetaDeltaSet_998_; lean_object* v_lctx_999_; lean_object* v_localInstances_1000_; lean_object* v_defEqCtx_x3f_1001_; lean_object* v_synthPendingDepth_1002_; lean_object* v_customCanUnfoldPredicate_x3f_1003_; uint8_t v_univApprox_1004_; uint8_t v_inTypeClassResolution_1005_; uint8_t v_cacheInferType_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
v_keyedConfig_996_ = lean_ctor_get(v_a_968_, 0);
v_trackZetaDelta_997_ = lean_ctor_get_uint8(v_a_968_, sizeof(void*)*7);
v_zetaDeltaSet_998_ = lean_ctor_get(v_a_968_, 1);
v_lctx_999_ = lean_ctor_get(v_a_968_, 2);
v_localInstances_1000_ = lean_ctor_get(v_a_968_, 3);
v_defEqCtx_x3f_1001_ = lean_ctor_get(v_a_968_, 4);
v_synthPendingDepth_1002_ = lean_ctor_get(v_a_968_, 5);
v_customCanUnfoldPredicate_x3f_1003_ = lean_ctor_get(v_a_968_, 6);
v_univApprox_1004_ = lean_ctor_get_uint8(v_a_968_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1005_ = lean_ctor_get_uint8(v_a_968_, sizeof(void*)*7 + 2);
v_cacheInferType_1006_ = lean_ctor_get_uint8(v_a_968_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_996_);
v___x_1007_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_994_, v_keyedConfig_996_);
lean_inc(v_customCanUnfoldPredicate_x3f_1003_);
lean_inc(v_synthPendingDepth_1002_);
lean_inc(v_defEqCtx_x3f_1001_);
lean_inc_ref(v_localInstances_1000_);
lean_inc_ref(v_lctx_999_);
lean_inc(v_zetaDeltaSet_998_);
v___x_1008_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v_zetaDeltaSet_998_);
lean_ctor_set(v___x_1008_, 2, v_lctx_999_);
lean_ctor_set(v___x_1008_, 3, v_localInstances_1000_);
lean_ctor_set(v___x_1008_, 4, v_defEqCtx_x3f_1001_);
lean_ctor_set(v___x_1008_, 5, v_synthPendingDepth_1002_);
lean_ctor_set(v___x_1008_, 6, v_customCanUnfoldPredicate_x3f_1003_);
lean_ctor_set_uint8(v___x_1008_, sizeof(void*)*7, v_trackZetaDelta_997_);
lean_ctor_set_uint8(v___x_1008_, sizeof(void*)*7 + 1, v_univApprox_1004_);
lean_ctor_set_uint8(v___x_1008_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1005_);
lean_ctor_set_uint8(v___x_1008_, sizeof(void*)*7 + 3, v_cacheInferType_1006_);
v___x_1009_ = l_Lean_Meta_DiscrTree_mkPathN___lam__0(v___x_993_, v_noIndexAtArgs_967_, v___x_1008_, v_a_969_, v_a_970_, v_a_971_);
lean_dec_ref_known(v___x_1008_, 7);
v___y_974_ = v___x_1009_;
goto v___jp_973_;
}
else
{
lean_object* v___x_1010_; 
v___x_1010_ = l_Lean_Meta_DiscrTree_mkPathN___lam__0(v___x_993_, v_noIndexAtArgs_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_);
v___y_974_ = v___x_1010_;
goto v___jp_973_;
}
v___jp_973_:
{
if (lean_obj_tag(v___y_974_) == 0)
{
lean_object* v_a_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_982_; 
v_a_975_ = lean_ctor_get(v___y_974_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___y_974_);
if (v_isSharedCheck_982_ == 0)
{
v___x_977_ = v___y_974_;
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_a_975_);
lean_dec(v___y_974_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_980_; 
if (v_isShared_978_ == 0)
{
v___x_980_ = v___x_977_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_a_975_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
else
{
lean_object* v_a_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_990_; 
v_a_983_ = lean_ctor_get(v___y_974_, 0);
v_isSharedCheck_990_ = !lean_is_exclusive(v___y_974_);
if (v_isSharedCheck_990_ == 0)
{
v___x_985_ = v___y_974_;
v_isShared_986_ = v_isSharedCheck_990_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_a_983_);
lean_dec(v___y_974_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_990_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_988_; 
if (v_isShared_986_ == 0)
{
v___x_988_ = v___x_985_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v_a_983_);
v___x_988_ = v_reuseFailAlloc_989_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
return v___x_988_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathN___boxed(lean_object* v_es_1011_, lean_object* v_noIndexAtArgs_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_1018_; lean_object* v_res_1019_; 
v_noIndexAtArgs_boxed_1018_ = lean_unbox(v_noIndexAtArgs_1012_);
v_res_1019_ = l_Lean_Meta_DiscrTree_mkPathN(v_es_1011_, v_noIndexAtArgs_boxed_1018_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_);
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN___redArg(lean_object* v_inst_1020_, lean_object* v_d_1021_, lean_object* v_es_1022_, lean_object* v_v_1023_, uint8_t v_noIndexAtArgs_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
lean_object* v___x_1030_; 
v___x_1030_ = l_Lean_Meta_DiscrTree_mkPathN(v_es_1022_, v_noIndexAtArgs_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
if (lean_obj_tag(v___x_1030_) == 0)
{
lean_object* v_a_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1039_; 
v_a_1031_ = lean_ctor_get(v___x_1030_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1033_ = v___x_1030_;
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_a_1031_);
lean_dec(v___x_1030_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1035_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_1020_, v_d_1021_, v_a_1031_, v_v_1023_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 0, v___x_1035_);
v___x_1037_ = v___x_1033_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1035_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
else
{
lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1047_; 
lean_dec(v_v_1023_);
lean_dec_ref(v_d_1021_);
lean_dec_ref(v_inst_1020_);
v_a_1040_ = lean_ctor_get(v___x_1030_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_1042_ = v___x_1030_;
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_dec(v___x_1030_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1045_; 
if (v_isShared_1043_ == 0)
{
v___x_1045_ = v___x_1042_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_a_1040_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN___redArg___boxed(lean_object* v_inst_1048_, lean_object* v_d_1049_, lean_object* v_es_1050_, lean_object* v_v_1051_, lean_object* v_noIndexAtArgs_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_1058_; lean_object* v_res_1059_; 
v_noIndexAtArgs_boxed_1058_ = lean_unbox(v_noIndexAtArgs_1052_);
v_res_1059_ = l_Lean_Meta_DiscrTree_insertN___redArg(v_inst_1048_, v_d_1049_, v_es_1050_, v_v_1051_, v_noIndexAtArgs_boxed_1058_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN(lean_object* v_00_u03b1_1060_, lean_object* v_inst_1061_, lean_object* v_d_1062_, lean_object* v_es_1063_, lean_object* v_v_1064_, uint8_t v_noIndexAtArgs_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l_Lean_Meta_DiscrTree_insertN___redArg(v_inst_1061_, v_d_1062_, v_es_1063_, v_v_1064_, v_noIndexAtArgs_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertN___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_inst_1073_, lean_object* v_d_1074_, lean_object* v_es_1075_, lean_object* v_v_1076_, lean_object* v_noIndexAtArgs_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_1083_; lean_object* v_res_1084_; 
v_noIndexAtArgs_boxed_1083_ = lean_unbox(v_noIndexAtArgs_1077_);
v_res_1084_ = l_Lean_Meta_DiscrTree_insertN(v_00_u03b1_1072_, v_inst_1073_, v_d_1074_, v_es_1075_, v_v_1076_, v_noIndexAtArgs_boxed_1083_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
lean_dec(v_a_1081_);
lean_dec_ref(v_a_1080_);
lean_dec(v_a_1079_);
lean_dec_ref(v_a_1078_);
return v_res_1084_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4(void){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1099_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_1100_ = lean_array_get_size(v___x_1099_);
return v___x_1100_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7(void){
_start:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1106_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_1107_ = lean_array_get_size(v___x_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(lean_object* v_inst_1108_, lean_object* v_d_1109_, lean_object* v_e_1110_, lean_object* v_v_1111_, uint8_t v_noIndexAtArgs_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = l_Lean_Meta_DiscrTree_mkPath(v_e_1110_, v_noIndexAtArgs_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
if (lean_obj_tag(v___x_1118_) == 0)
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1143_; 
v_a_1119_ = lean_ctor_get(v___x_1118_, 0);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___x_1118_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1121_ = v___x_1118_;
v_isShared_1122_ = v_isSharedCheck_1143_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v___x_1118_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1143_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v___x_1139_; 
v___x_1136_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_1137_ = lean_array_get_size(v_a_1119_);
v___x_1138_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7);
v___x_1139_ = lean_nat_dec_eq(v___x_1137_, v___x_1138_);
if (v___x_1139_ == 0)
{
goto v___jp_1128_;
}
else
{
lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1140_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_1141_ = l_Array_isEqvAux___redArg(v_a_1119_, v___x_1136_, v___x_1140_, v___x_1137_);
if (v___x_1141_ == 0)
{
goto v___jp_1128_;
}
else
{
lean_object* v___x_1142_; 
lean_del_object(v___x_1121_);
lean_dec(v_a_1119_);
lean_dec(v_v_1111_);
lean_dec_ref(v_inst_1108_);
v___x_1142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1142_, 0, v_d_1109_);
return v___x_1142_;
}
}
v___jp_1123_:
{
lean_object* v___x_1124_; lean_object* v___x_1126_; 
v___x_1124_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_1108_, v_d_1109_, v_a_1119_, v_v_1111_);
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 0, v___x_1124_);
v___x_1126_ = v___x_1121_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v___x_1124_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
return v___x_1126_;
}
}
v___jp_1128_:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1129_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_1130_ = lean_array_get_size(v_a_1119_);
v___x_1131_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4);
v___x_1132_ = lean_nat_dec_eq(v___x_1130_, v___x_1131_);
if (v___x_1132_ == 0)
{
goto v___jp_1123_;
}
else
{
lean_object* v___x_1133_; uint8_t v___x_1134_; 
v___x_1133_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_1134_ = l_Array_isEqvAux___redArg(v_a_1119_, v___x_1129_, v___x_1133_, v___x_1130_);
if (v___x_1134_ == 0)
{
goto v___jp_1123_;
}
else
{
lean_object* v___x_1135_; 
lean_del_object(v___x_1121_);
lean_dec(v_a_1119_);
lean_dec(v_v_1111_);
lean_dec_ref(v_inst_1108_);
v___x_1135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1135_, 0, v_d_1109_);
return v___x_1135_;
}
}
}
}
}
else
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
lean_dec(v_v_1111_);
lean_dec_ref(v_d_1109_);
lean_dec_ref(v_inst_1108_);
v_a_1144_ = lean_ctor_get(v___x_1118_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1118_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1146_ = v___x_1118_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1118_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1144_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___boxed(lean_object* v_inst_1152_, lean_object* v_d_1153_, lean_object* v_e_1154_, lean_object* v_v_1155_, lean_object* v_noIndexAtArgs_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_1162_; lean_object* v_res_1163_; 
v_noIndexAtArgs_boxed_1162_ = lean_unbox(v_noIndexAtArgs_1156_);
v_res_1163_ = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_1152_, v_d_1153_, v_e_1154_, v_v_1155_, v_noIndexAtArgs_boxed_1162_, v_a_1157_, v_a_1158_, v_a_1159_, v_a_1160_);
lean_dec(v_a_1160_);
lean_dec_ref(v_a_1159_);
lean_dec(v_a_1158_);
lean_dec_ref(v_a_1157_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific(lean_object* v_00_u03b1_1164_, lean_object* v_inst_1165_, lean_object* v_d_1166_, lean_object* v_e_1167_, lean_object* v_v_1168_, uint8_t v_noIndexAtArgs_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_1165_, v_d_1166_, v_e_1167_, v_v_1168_, v_noIndexAtArgs_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___boxed(lean_object* v_00_u03b1_1176_, lean_object* v_inst_1177_, lean_object* v_d_1178_, lean_object* v_e_1179_, lean_object* v_v_1180_, lean_object* v_noIndexAtArgs_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_1187_; lean_object* v_res_1188_; 
v_noIndexAtArgs_boxed_1187_ = lean_unbox(v_noIndexAtArgs_1181_);
v_res_1188_ = l_Lean_Meta_DiscrTree_insertIfSpecific(v_00_u03b1_1176_, v_inst_1177_, v_d_1178_, v_e_1179_, v_v_1180_, v_noIndexAtArgs_boxed_1187_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_);
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object* v_declName_1189_, lean_object* v___y_1190_){
_start:
{
lean_object* v___x_1192_; lean_object* v_env_1193_; uint8_t v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___x_1192_ = lean_st_ref_get(v___y_1190_);
v_env_1193_ = lean_ctor_get(v___x_1192_, 0);
lean_inc_ref(v_env_1193_);
lean_dec(v___x_1192_);
v___x_1194_ = l_Lean_isRecCore(v_env_1193_, v_declName_1189_);
lean_dec_ref(v_env_1193_);
v___x_1195_ = lean_box(v___x_1194_);
v___x_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object* v_declName_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_1197_, v___y_1198_);
lean_dec(v___y_1198_);
lean_dec(v_declName_1197_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object* v_declName_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_1201_, v___y_1205_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object* v_declName_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(v_declName_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v_declName_1208_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object* v_a_1215_, lean_object* v_b_1216_){
_start:
{
lean_object* v_array_1218_; lean_object* v_start_1219_; lean_object* v_stop_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1237_; 
v_array_1218_ = lean_ctor_get(v_a_1215_, 0);
v_start_1219_ = lean_ctor_get(v_a_1215_, 1);
v_stop_1220_ = lean_ctor_get(v_a_1215_, 2);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_a_1215_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1222_ = v_a_1215_;
v_isShared_1223_ = v_isSharedCheck_1237_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_stop_1220_);
lean_inc(v_start_1219_);
lean_inc(v_array_1218_);
lean_dec(v_a_1215_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1237_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
uint8_t v___x_1224_; 
v___x_1224_ = lean_nat_dec_lt(v_start_1219_, v_stop_1220_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; 
lean_del_object(v___x_1222_);
lean_dec(v_stop_1220_);
lean_dec(v_start_1219_);
lean_dec_ref(v_array_1218_);
v___x_1225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1225_, 0, v_b_1216_);
return v___x_1225_;
}
else
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1230_; 
v___x_1226_ = lean_box(0);
v___x_1227_ = lean_unsigned_to_nat(1u);
v___x_1228_ = lean_nat_add(v_start_1219_, v___x_1227_);
lean_inc_ref(v_array_1218_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 1, v___x_1228_);
v___x_1230_ = v___x_1222_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_array_1218_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_stop_1220_);
v___x_1230_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
lean_object* v___x_1231_; uint8_t v___x_1232_; 
v___x_1231_ = lean_array_fget(v_array_1218_, v_start_1219_);
lean_dec(v_start_1219_);
lean_dec_ref(v_array_1218_);
v___x_1232_ = l_Lean_Expr_hasExprMVar(v___x_1231_);
lean_dec(v___x_1231_);
if (v___x_1232_ == 0)
{
v_a_1215_ = v___x_1230_;
v_b_1216_ = v___x_1226_;
goto _start;
}
else
{
lean_object* v___x_1234_; 
v___x_1234_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1234_) == 0)
{
lean_dec_ref_known(v___x_1234_, 1);
v_a_1215_ = v___x_1230_;
v_b_1216_ = v___x_1226_;
goto _start;
}
else
{
lean_dec_ref(v___x_1230_);
return v___x_1234_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object* v_a_1238_, lean_object* v_b_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_a_1238_, v_b_1239_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_1242_, lean_object* v___y_1243_){
_start:
{
lean_object* v___x_1245_; lean_object* v_env_1246_; uint8_t v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1245_ = lean_st_ref_get(v___y_1243_);
v_env_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc_ref(v_env_1246_);
lean_dec(v___x_1245_);
v___x_1247_ = l_Lean_getReducibilityStatusCore(v_env_1246_, v_declName_1242_);
lean_dec_ref(v_env_1246_);
v___x_1248_ = lean_box(v___x_1247_);
v___x_1249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1248_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1250_, v___y_1251_);
lean_dec(v___y_1251_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(lean_object* v_declName_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_){
_start:
{
lean_object* v___x_1260_; lean_object* v_a_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1276_; 
v___x_1260_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1254_, v___y_1258_);
v_a_1261_ = lean_ctor_get(v___x_1260_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1260_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1263_ = v___x_1260_;
v_isShared_1264_ = v_isSharedCheck_1276_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_a_1261_);
lean_dec(v___x_1260_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1276_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
uint8_t v___x_1265_; 
v___x_1265_ = lean_unbox(v_a_1261_);
lean_dec(v_a_1261_);
if (v___x_1265_ == 0)
{
uint8_t v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1269_; 
v___x_1266_ = 1;
v___x_1267_ = lean_box(v___x_1266_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 0, v___x_1267_);
v___x_1269_ = v___x_1263_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
return v___x_1269_;
}
}
else
{
uint8_t v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1271_ = 0;
v___x_1272_ = lean_box(v___x_1271_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 0, v___x_1272_);
v___x_1274_ = v___x_1263_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1272_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0___boxed(lean_object* v_declName_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
v_res_1283_ = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object* v_e_1292_, uint8_t v_isMatch_1293_, uint8_t v_root_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_){
_start:
{
lean_object* v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___x_1317_; 
v___x_1317_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1292_, v_root_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_);
if (lean_obj_tag(v___x_1317_) == 0)
{
lean_object* v_a_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1487_; 
v_a_1318_ = lean_ctor_get(v___x_1317_, 0);
v_isSharedCheck_1487_ = !lean_is_exclusive(v___x_1317_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1320_ = v___x_1317_;
v_isShared_1321_ = v_isSharedCheck_1487_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_a_1318_);
lean_dec(v___x_1317_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1487_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___y_1323_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___y_1333_; lean_object* v___y_1334_; lean_object* v___y_1335_; lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; 
if (v_root_1294_ == 0)
{
lean_object* v___x_1475_; 
lean_inc(v_a_1318_);
v___x_1475_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v_a_1318_);
if (lean_obj_tag(v___x_1475_) == 1)
{
lean_object* v_val_1476_; lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1486_; 
lean_del_object(v___x_1320_);
lean_dec(v_a_1318_);
v_val_1476_ = lean_ctor_get(v___x_1475_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1475_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1478_ = v___x_1475_;
v_isShared_1479_ = v_isSharedCheck_1486_;
goto v_resetjp_1477_;
}
else
{
lean_inc(v_val_1476_);
lean_dec(v___x_1475_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1486_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
lean_object* v___x_1481_; 
if (v_isShared_1479_ == 0)
{
lean_ctor_set_tag(v___x_1478_, 2);
v___x_1481_ = v___x_1478_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_val_1476_);
v___x_1481_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1481_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
return v___x_1484_;
}
}
}
else
{
lean_dec(v___x_1475_);
v___y_1353_ = v_a_1295_;
v___y_1354_ = v_a_1296_;
v___y_1355_ = v_a_1297_;
v___y_1356_ = v_a_1298_;
goto v___jp_1352_;
}
}
else
{
v___y_1353_ = v_a_1295_;
v___y_1354_ = v_a_1296_;
v___y_1355_ = v_a_1297_;
v___y_1356_ = v_a_1298_;
goto v___jp_1352_;
}
v___jp_1322_:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; uint8_t v___x_1326_; 
v___x_1324_ = l_Lean_Expr_getAppNumArgs(v_a_1318_);
lean_inc(v___x_1324_);
v___x_1325_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1325_, 0, v___y_1323_);
lean_ctor_set(v___x_1325_, 1, v___x_1324_);
v___x_1326_ = l_Lean_Expr_isApp(v_a_1318_);
if (v___x_1326_ == 0)
{
lean_object* v___x_1327_; 
lean_dec(v___x_1324_);
lean_dec(v_a_1318_);
v___x_1327_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1301_ = v___x_1325_;
v___y_1302_ = v___x_1327_;
goto v___jp_1300_;
}
else
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_mk_empty_array_with_capacity(v___x_1324_);
lean_dec(v___x_1324_);
v___x_1329_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1318_, v___x_1328_);
lean_dec(v_a_1318_);
v___y_1301_ = v___x_1325_;
v___y_1302_ = v___x_1329_;
goto v___jp_1300_;
}
}
v___jp_1330_:
{
lean_object* v_numDiscrs_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v_numDiscrs_1338_ = lean_ctor_get(v___y_1331_, 1);
lean_inc(v_numDiscrs_1338_);
v___x_1339_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_1331_);
lean_dec_ref(v___y_1331_);
v___x_1340_ = lean_nat_add(v___x_1339_, v_numDiscrs_1338_);
lean_dec(v_numDiscrs_1338_);
v___x_1341_ = l_Array_toSubarray___redArg(v___y_1337_, v___x_1339_, v___x_1340_);
v___x_1342_ = lean_box(0);
v___x_1343_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v___x_1341_, v___x_1342_);
if (lean_obj_tag(v___x_1343_) == 0)
{
lean_dec_ref_known(v___x_1343_, 1);
v___y_1323_ = v___y_1335_;
goto v___jp_1322_;
}
else
{
lean_object* v_a_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1351_; 
lean_dec(v___y_1335_);
lean_dec(v_a_1318_);
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
v_isSharedCheck_1351_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1346_ = v___x_1343_;
v_isShared_1347_ = v_isSharedCheck_1351_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_a_1344_);
lean_dec(v___x_1343_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1351_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1349_; 
if (v_isShared_1347_ == 0)
{
v___x_1349_ = v___x_1346_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v_a_1344_);
v___x_1349_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
return v___x_1349_;
}
}
}
}
v___jp_1352_:
{
lean_object* v___x_1357_; 
v___x_1357_ = l_Lean_Expr_getAppFn(v_a_1318_);
switch(lean_obj_tag(v___x_1357_))
{
case 9:
{
lean_object* v_a_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1363_; 
lean_dec(v_a_1318_);
v_a_1358_ = lean_ctor_get(v___x_1357_, 0);
lean_inc_ref(v_a_1358_);
lean_dec_ref_known(v___x_1357_, 1);
v___x_1359_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1359_, 0, v_a_1358_);
v___x_1360_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1359_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1361_);
v___x_1363_ = v___x_1320_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
case 4:
{
lean_object* v_declName_1365_; lean_object* v___x_1366_; uint8_t v_isDefEqStuckEx_1367_; 
lean_del_object(v___x_1320_);
v_declName_1365_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_declName_1365_);
lean_dec_ref_known(v___x_1357_, 2);
v___x_1366_ = l_Lean_Meta_Context_config(v___y_1353_);
v_isDefEqStuckEx_1367_ = lean_ctor_get_uint8(v___x_1366_, 4);
lean_dec_ref(v___x_1366_);
if (v_isDefEqStuckEx_1367_ == 0)
{
v___y_1323_ = v_declName_1365_;
goto v___jp_1322_;
}
else
{
uint8_t v___x_1368_; 
v___x_1368_ = l_Lean_Expr_hasExprMVar(v_a_1318_);
if (v___x_1368_ == 0)
{
v___y_1323_ = v_declName_1365_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1369_; 
lean_inc(v_declName_1365_);
v___x_1369_ = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_1365_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
if (lean_obj_tag(v___x_1369_) == 0)
{
lean_object* v_a_1370_; uint8_t v___x_1371_; 
v_a_1370_ = lean_ctor_get(v___x_1369_, 0);
lean_inc(v_a_1370_);
lean_dec_ref_known(v___x_1369_, 1);
v___x_1371_ = lean_unbox(v_a_1370_);
lean_dec(v_a_1370_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; lean_object* v_env_1373_; lean_object* v___x_1374_; 
v___x_1372_ = lean_st_ref_get(v___y_1356_);
v_env_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc_ref(v_env_1373_);
lean_dec(v___x_1372_);
v___x_1374_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1373_, v_a_1318_);
lean_dec_ref(v_env_1373_);
if (lean_obj_tag(v___x_1374_) == 1)
{
lean_object* v_val_1375_; uint8_t v___x_1376_; 
v_val_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_val_1375_);
lean_dec_ref_known(v___x_1374_, 1);
v___x_1376_ = l_Lean_Expr_isApp(v_a_1318_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; 
v___x_1377_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1331_ = v_val_1375_;
v___y_1332_ = v___y_1353_;
v___y_1333_ = v___y_1356_;
v___y_1334_ = v___y_1355_;
v___y_1335_ = v_declName_1365_;
v___y_1336_ = v___y_1354_;
v___y_1337_ = v___x_1377_;
goto v___jp_1330_;
}
else
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1378_ = l_Lean_Expr_getAppNumArgs(v_a_1318_);
v___x_1379_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1378_, v_a_1318_);
lean_dec(v___x_1378_);
v___y_1331_ = v_val_1375_;
v___y_1332_ = v___y_1353_;
v___y_1333_ = v___y_1356_;
v___y_1334_ = v___y_1355_;
v___y_1335_ = v_declName_1365_;
v___y_1336_ = v___y_1354_;
v___y_1337_ = v___x_1379_;
goto v___jp_1330_;
}
}
else
{
lean_object* v___x_1380_; lean_object* v_a_1381_; uint8_t v___x_1382_; 
lean_dec(v___x_1374_);
v___x_1380_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_1365_, v___y_1356_);
v_a_1381_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_a_1381_);
lean_dec_ref(v___x_1380_);
v___x_1382_ = lean_unbox(v_a_1381_);
lean_dec(v_a_1381_);
if (v___x_1382_ == 0)
{
v___y_1323_ = v_declName_1365_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1383_; 
v___x_1383_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1383_) == 0)
{
lean_dec_ref_known(v___x_1383_, 1);
v___y_1323_ = v_declName_1365_;
goto v___jp_1322_;
}
else
{
lean_object* v_a_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1391_; 
lean_dec(v_declName_1365_);
lean_dec(v_a_1318_);
v_a_1384_ = lean_ctor_get(v___x_1383_, 0);
v_isSharedCheck_1391_ = !lean_is_exclusive(v___x_1383_);
if (v_isSharedCheck_1391_ == 0)
{
v___x_1386_ = v___x_1383_;
v_isShared_1387_ = v_isSharedCheck_1391_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_a_1384_);
lean_dec(v___x_1383_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1391_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v___x_1389_; 
if (v_isShared_1387_ == 0)
{
v___x_1389_ = v___x_1386_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v_a_1384_);
v___x_1389_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
return v___x_1389_;
}
}
}
}
}
}
else
{
lean_object* v___x_1392_; 
v___x_1392_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1392_) == 0)
{
lean_dec_ref_known(v___x_1392_, 1);
v___y_1323_ = v_declName_1365_;
goto v___jp_1322_;
}
else
{
lean_object* v_a_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1400_; 
lean_dec(v_declName_1365_);
lean_dec(v_a_1318_);
v_a_1393_ = lean_ctor_get(v___x_1392_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1395_ = v___x_1392_;
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_a_1393_);
lean_dec(v___x_1392_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_a_1393_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
}
}
}
else
{
lean_object* v_a_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1408_; 
lean_dec(v_declName_1365_);
lean_dec(v_a_1318_);
v_a_1401_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1408_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1408_ == 0)
{
v___x_1403_ = v___x_1369_;
v_isShared_1404_ = v_isSharedCheck_1408_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_a_1401_);
lean_dec(v___x_1369_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1408_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1406_; 
if (v_isShared_1404_ == 0)
{
v___x_1406_ = v___x_1403_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v_a_1401_);
v___x_1406_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
return v___x_1406_;
}
}
}
}
}
}
case 1:
{
lean_object* v_fvarId_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
lean_del_object(v___x_1320_);
v_fvarId_1409_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_fvarId_1409_);
lean_dec_ref_known(v___x_1357_, 1);
v___x_1410_ = l_Lean_Expr_getAppNumArgs(v_a_1318_);
lean_inc(v___x_1410_);
v___x_1411_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1411_, 0, v_fvarId_1409_);
lean_ctor_set(v___x_1411_, 1, v___x_1410_);
v___x_1412_ = l_Lean_Expr_isApp(v_a_1318_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; 
lean_dec(v___x_1410_);
lean_dec(v_a_1318_);
v___x_1413_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1306_ = v___x_1411_;
v___y_1307_ = v___x_1413_;
goto v___jp_1305_;
}
else
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = lean_mk_empty_array_with_capacity(v___x_1410_);
lean_dec(v___x_1410_);
v___x_1415_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1318_, v___x_1414_);
lean_dec(v_a_1318_);
v___y_1306_ = v___x_1411_;
v___y_1307_ = v___x_1415_;
goto v___jp_1305_;
}
}
case 2:
{
lean_dec(v_a_1318_);
if (v_isMatch_1293_ == 0)
{
lean_object* v_mvarId_1416_; lean_object* v___x_1417_; uint8_t v_isDefEqStuckEx_1418_; 
v_mvarId_1416_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_mvarId_1416_);
lean_dec_ref_known(v___x_1357_, 1);
v___x_1417_ = l_Lean_Meta_Context_config(v___y_1353_);
v_isDefEqStuckEx_1418_ = lean_ctor_get_uint8(v___x_1417_, 4);
lean_dec_ref(v___x_1417_);
if (v_isDefEqStuckEx_1418_ == 0)
{
lean_object* v___x_1419_; 
lean_del_object(v___x_1320_);
v___x_1419_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1416_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
if (lean_obj_tag(v___x_1419_) == 0)
{
lean_object* v_a_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1433_; 
v_a_1420_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1422_ = v___x_1419_;
v_isShared_1423_ = v_isSharedCheck_1433_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_a_1420_);
lean_dec(v___x_1419_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1433_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
uint8_t v___x_1424_; 
v___x_1424_ = lean_unbox(v_a_1420_);
lean_dec(v_a_1420_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; lean_object* v___x_1427_; 
v___x_1425_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 0, v___x_1425_);
v___x_1427_ = v___x_1422_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___x_1425_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
else
{
lean_object* v___x_1429_; lean_object* v___x_1431_; 
v___x_1429_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 0, v___x_1429_);
v___x_1431_ = v___x_1422_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
else
{
lean_object* v_a_1434_; lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1441_; 
v_a_1434_ = lean_ctor_get(v___x_1419_, 0);
v_isSharedCheck_1441_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1441_ == 0)
{
v___x_1436_ = v___x_1419_;
v_isShared_1437_ = v_isSharedCheck_1441_;
goto v_resetjp_1435_;
}
else
{
lean_inc(v_a_1434_);
lean_dec(v___x_1419_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1441_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
lean_object* v___x_1439_; 
if (v_isShared_1437_ == 0)
{
v___x_1439_ = v___x_1436_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v_a_1434_);
v___x_1439_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
return v___x_1439_;
}
}
}
}
else
{
lean_object* v___x_1442_; lean_object* v___x_1444_; 
lean_dec(v_mvarId_1416_);
v___x_1442_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1442_);
v___x_1444_ = v___x_1320_;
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
lean_object* v___x_1446_; lean_object* v___x_1448_; 
lean_dec_ref_known(v___x_1357_, 1);
v___x_1446_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1446_);
v___x_1448_ = v___x_1320_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
return v___x_1448_;
}
}
}
case 11:
{
lean_object* v_typeName_1450_; lean_object* v_idx_1451_; lean_object* v_struct_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; 
lean_del_object(v___x_1320_);
v_typeName_1450_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_typeName_1450_);
v_idx_1451_ = lean_ctor_get(v___x_1357_, 1);
lean_inc(v_idx_1451_);
v_struct_1452_ = lean_ctor_get(v___x_1357_, 2);
lean_inc_ref(v_struct_1452_);
lean_dec_ref_known(v___x_1357_, 3);
v___x_1453_ = l_Lean_Expr_getAppNumArgs(v_a_1318_);
lean_inc(v___x_1453_);
v___x_1454_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1454_, 0, v_typeName_1450_);
lean_ctor_set(v___x_1454_, 1, v_idx_1451_);
lean_ctor_set(v___x_1454_, 2, v___x_1453_);
v___x_1455_ = lean_unsigned_to_nat(1u);
v___x_1456_ = lean_mk_empty_array_with_capacity(v___x_1455_);
v___x_1457_ = lean_array_push(v___x_1456_, v_struct_1452_);
v___x_1458_ = l_Lean_Expr_isApp(v_a_1318_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; 
lean_dec(v___x_1453_);
lean_dec(v_a_1318_);
v___x_1459_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1311_ = v___x_1457_;
v___y_1312_ = v___x_1454_;
v___y_1313_ = v___x_1459_;
goto v___jp_1310_;
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = lean_mk_empty_array_with_capacity(v___x_1453_);
lean_dec(v___x_1453_);
v___x_1461_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1318_, v___x_1460_);
lean_dec(v_a_1318_);
v___y_1311_ = v___x_1457_;
v___y_1312_ = v___x_1454_;
v___y_1313_ = v___x_1461_;
goto v___jp_1310_;
}
}
case 7:
{
lean_object* v_binderType_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1469_; 
lean_dec(v_a_1318_);
v_binderType_1462_ = lean_ctor_get(v___x_1357_, 1);
lean_inc_ref(v_binderType_1462_);
lean_dec_ref_known(v___x_1357_, 3);
v___x_1463_ = lean_box(5);
v___x_1464_ = lean_unsigned_to_nat(1u);
v___x_1465_ = lean_mk_empty_array_with_capacity(v___x_1464_);
v___x_1466_ = lean_array_push(v___x_1465_, v_binderType_1462_);
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1463_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1467_);
v___x_1469_ = v___x_1320_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
default: 
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
lean_dec_ref(v___x_1357_);
lean_dec(v_a_1318_);
v___x_1471_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 0, v___x_1471_);
v___x_1473_ = v___x_1320_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
}
}
}
}
}
}
else
{
lean_object* v_a_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1495_; 
v_a_1488_ = lean_ctor_get(v___x_1317_, 0);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1317_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1490_ = v___x_1317_;
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_a_1488_);
lean_dec(v___x_1317_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1493_; 
if (v_isShared_1491_ == 0)
{
v___x_1493_ = v___x_1490_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_a_1488_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
}
v___jp_1300_:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___y_1301_);
lean_ctor_set(v___x_1303_, 1, v___y_1302_);
v___x_1304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
return v___x_1304_;
}
v___jp_1305_:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1308_, 0, v___y_1306_);
lean_ctor_set(v___x_1308_, 1, v___y_1307_);
v___x_1309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
return v___x_1309_;
}
v___jp_1310_:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1314_ = l_Array_append___redArg(v___y_1311_, v___y_1313_);
lean_dec_ref(v___y_1313_);
v___x_1315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1315_, 0, v___y_1312_);
lean_ctor_set(v___x_1315_, 1, v___x_1314_);
v___x_1316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
return v___x_1316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object* v_e_1496_, lean_object* v_isMatch_1497_, lean_object* v_root_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_){
_start:
{
uint8_t v_isMatch_boxed_1504_; uint8_t v_root_boxed_1505_; lean_object* v_res_1506_; 
v_isMatch_boxed_1504_ = lean_unbox(v_isMatch_1497_);
v_root_boxed_1505_ = lean_unbox(v_root_1498_);
v_res_1506_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1496_, v_isMatch_boxed_1504_, v_root_boxed_1505_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_);
lean_dec(v_a_1502_);
lean_dec_ref(v_a_1501_);
lean_dec(v_a_1500_);
lean_dec_ref(v_a_1499_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1507_, v___y_1511_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
v_res_1520_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(v_declName_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
return v_res_1520_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object* v_inst_1521_, lean_object* v_R_1522_, lean_object* v_a_1523_, lean_object* v_b_1524_, lean_object* v_c_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_a_1523_, v_b_1524_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object* v_inst_1532_, lean_object* v_R_1533_, lean_object* v_a_1534_, lean_object* v_b_1535_, lean_object* v_c_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(v_inst_1532_, v_R_1533_, v_a_1534_, v_b_1535_, v_c_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(lean_object* v_e_1543_, uint8_t v_root_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
uint8_t v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = 1;
v___x_1551_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1543_, v___x_1550_, v_root_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs___boxed(lean_object* v_e_1552_, lean_object* v_root_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_){
_start:
{
uint8_t v_root_boxed_1559_; lean_object* v_res_1560_; 
v_root_boxed_1559_ = lean_unbox(v_root_1553_);
v_res_1560_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(v_e_1552_, v_root_boxed_1559_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_);
lean_dec(v_a_1557_);
lean_dec_ref(v_a_1556_);
lean_dec(v_a_1555_);
lean_dec_ref(v_a_1554_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(lean_object* v_e_1561_, uint8_t v_root_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_){
_start:
{
uint8_t v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = 0;
v___x_1569_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1561_, v___x_1568_, v_root_1562_, v_a_1563_, v_a_1564_, v_a_1565_, v_a_1566_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs___boxed(lean_object* v_e_1570_, lean_object* v_root_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
uint8_t v_root_boxed_1577_; lean_object* v_res_1578_; 
v_root_boxed_1577_ = lean_unbox(v_root_1571_);
v_res_1578_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(v_e_1570_, v_root_boxed_1577_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_);
lean_dec(v_a_1575_);
lean_dec_ref(v_a_1574_);
lean_dec(v_a_1573_);
lean_dec_ref(v_a_1572_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1579_, lean_object* v_vals_1580_, lean_object* v_i_1581_, lean_object* v_k_1582_){
_start:
{
lean_object* v___x_1583_; uint8_t v___x_1584_; 
v___x_1583_ = lean_array_get_size(v_keys_1579_);
v___x_1584_ = lean_nat_dec_lt(v_i_1581_, v___x_1583_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; 
lean_dec(v_i_1581_);
v___x_1585_ = lean_box(0);
return v___x_1585_;
}
else
{
lean_object* v_k_x27_1586_; uint8_t v___x_1587_; 
v_k_x27_1586_ = lean_array_fget_borrowed(v_keys_1579_, v_i_1581_);
v___x_1587_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_1582_, v_k_x27_1586_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = lean_nat_add(v_i_1581_, v___x_1588_);
lean_dec(v_i_1581_);
v_i_1581_ = v___x_1589_;
goto _start;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = lean_array_fget_borrowed(v_vals_1580_, v_i_1581_);
lean_dec(v_i_1581_);
lean_inc(v___x_1591_);
v___x_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
return v___x_1592_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1593_, lean_object* v_vals_1594_, lean_object* v_i_1595_, lean_object* v_k_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1593_, v_vals_1594_, v_i_1595_, v_k_1596_);
lean_dec(v_k_1596_);
lean_dec_ref(v_vals_1594_);
lean_dec_ref(v_keys_1593_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(lean_object* v_x_1598_, size_t v_x_1599_, lean_object* v_x_1600_){
_start:
{
if (lean_obj_tag(v_x_1598_) == 0)
{
lean_object* v_es_1601_; lean_object* v___x_1602_; size_t v___x_1603_; size_t v___x_1604_; lean_object* v_j_1605_; lean_object* v___x_1606_; 
v_es_1601_ = lean_ctor_get(v_x_1598_, 0);
v___x_1602_ = lean_box(2);
v___x_1603_ = ((size_t)31ULL);
v___x_1604_ = lean_usize_land(v_x_1599_, v___x_1603_);
v_j_1605_ = lean_usize_to_nat(v___x_1604_);
v___x_1606_ = lean_array_get_borrowed(v___x_1602_, v_es_1601_, v_j_1605_);
lean_dec(v_j_1605_);
switch(lean_obj_tag(v___x_1606_))
{
case 0:
{
lean_object* v_key_1607_; lean_object* v_val_1608_; uint8_t v___x_1609_; 
v_key_1607_ = lean_ctor_get(v___x_1606_, 0);
v_val_1608_ = lean_ctor_get(v___x_1606_, 1);
v___x_1609_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_1600_, v_key_1607_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; 
v___x_1610_ = lean_box(0);
return v___x_1610_;
}
else
{
lean_object* v___x_1611_; 
lean_inc(v_val_1608_);
v___x_1611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1611_, 0, v_val_1608_);
return v___x_1611_;
}
}
case 1:
{
lean_object* v_node_1612_; size_t v___x_1613_; size_t v___x_1614_; 
v_node_1612_ = lean_ctor_get(v___x_1606_, 0);
v___x_1613_ = ((size_t)5ULL);
v___x_1614_ = lean_usize_shift_right(v_x_1599_, v___x_1613_);
v_x_1598_ = v_node_1612_;
v_x_1599_ = v___x_1614_;
goto _start;
}
default: 
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_box(0);
return v___x_1616_;
}
}
}
else
{
lean_object* v_ks_1617_; lean_object* v_vs_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v_ks_1617_ = lean_ctor_get(v_x_1598_, 0);
v_vs_1618_ = lean_ctor_get(v_x_1598_, 1);
v___x_1619_ = lean_unsigned_to_nat(0u);
v___x_1620_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_ks_1617_, v_vs_1618_, v___x_1619_, v_x_1600_);
return v___x_1620_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg___boxed(lean_object* v_x_1621_, lean_object* v_x_1622_, lean_object* v_x_1623_){
_start:
{
size_t v_x_215__boxed_1624_; lean_object* v_res_1625_; 
v_x_215__boxed_1624_ = lean_unbox_usize(v_x_1622_);
lean_dec(v_x_1622_);
v_res_1625_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1621_, v_x_215__boxed_1624_, v_x_1623_);
lean_dec(v_x_1623_);
lean_dec_ref(v_x_1621_);
return v_res_1625_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(lean_object* v_x_1626_, lean_object* v_x_1627_){
_start:
{
uint64_t v___x_1628_; size_t v___x_1629_; lean_object* v___x_1630_; 
v___x_1628_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_1627_);
v___x_1629_ = lean_uint64_to_usize(v___x_1628_);
v___x_1630_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1626_, v___x_1629_, v_x_1627_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg___boxed(lean_object* v_x_1631_, lean_object* v_x_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1631_, v_x_1632_);
lean_dec(v_x_1632_);
lean_dec_ref(v_x_1631_);
return v_res_1633_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1(void){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v_result_1638_; lean_object* v___x_1639_; 
v___x_1636_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_1637_ = lean_unsigned_to_nat(8u);
v_result_1638_ = lean_mk_empty_array_with_capacity(v___x_1637_);
v___x_1639_ = l_Array_append___redArg(v_result_1638_, v___x_1636_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(lean_object* v_d_1640_){
_start:
{
lean_object* v___x_1641_; lean_object* v_result_1642_; lean_object* v_val_1644_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1641_ = lean_unsigned_to_nat(8u);
v_result_1642_ = lean_mk_empty_array_with_capacity(v___x_1641_);
v___x_1648_ = lean_box(0);
v___x_1649_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1640_, v___x_1648_);
if (lean_obj_tag(v___x_1649_) == 0)
{
return v_result_1642_;
}
else
{
lean_object* v_val_1650_; 
v_val_1650_ = lean_ctor_get(v___x_1649_, 0);
lean_inc(v_val_1650_);
lean_dec_ref_known(v___x_1649_, 1);
switch(lean_obj_tag(v_val_1650_))
{
case 2:
{
lean_object* v___x_1651_; 
v___x_1651_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1650_);
v_val_1644_ = v___x_1651_;
goto v___jp_1643_;
}
case 3:
{
lean_object* v___x_1652_; 
v___x_1652_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1650_);
v_val_1644_ = v___x_1652_;
goto v___jp_1643_;
}
default: 
{
v_val_1644_ = v_val_1650_;
goto v___jp_1643_;
}
}
}
v___jp_1643_:
{
if (lean_obj_tag(v_val_1644_) == 0)
{
lean_object* v___x_1645_; 
lean_dec_ref_known(v_val_1644_, 2);
lean_dec_ref(v_result_1642_);
v___x_1645_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1, &l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1);
return v___x_1645_;
}
else
{
lean_object* v_vs_1646_; lean_object* v___x_1647_; 
v_vs_1646_ = lean_ctor_get(v_val_1644_, 0);
lean_inc_ref(v_vs_1646_);
lean_dec_ref(v_val_1644_);
v___x_1647_ = l_Array_append___redArg(v_result_1642_, v_vs_1646_);
lean_dec_ref(v_vs_1646_);
return v___x_1647_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___boxed(lean_object* v_d_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1653_);
lean_dec_ref(v_d_1653_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(lean_object* v_00_u03b1_1655_, lean_object* v_d_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_1658_, lean_object* v_d_1659_){
_start:
{
lean_object* v_res_1660_; 
v_res_1660_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(v_00_u03b1_1658_, v_d_1659_);
lean_dec_ref(v_d_1659_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(lean_object* v_00_u03b2_1661_, lean_object* v_x_1662_, lean_object* v_x_1663_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1662_, v_x_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___boxed(lean_object* v_00_u03b2_1665_, lean_object* v_x_1666_, lean_object* v_x_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(v_00_u03b2_1665_, v_x_1666_, v_x_1667_);
lean_dec(v_x_1667_);
lean_dec_ref(v_x_1666_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(lean_object* v_00_u03b2_1669_, lean_object* v_x_1670_, size_t v_x_1671_, lean_object* v_x_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1670_, v_x_1671_, v_x_1672_);
return v___x_1673_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1674_, lean_object* v_x_1675_, lean_object* v_x_1676_, lean_object* v_x_1677_){
_start:
{
size_t v_x_331__boxed_1678_; lean_object* v_res_1679_; 
v_x_331__boxed_1678_ = lean_unbox_usize(v_x_1676_);
lean_dec(v_x_1676_);
v_res_1679_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(v_00_u03b2_1674_, v_x_1675_, v_x_331__boxed_1678_, v_x_1677_);
lean_dec(v_x_1677_);
lean_dec_ref(v_x_1675_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1680_, lean_object* v_keys_1681_, lean_object* v_vals_1682_, lean_object* v_heq_1683_, lean_object* v_i_1684_, lean_object* v_k_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1681_, v_vals_1682_, v_i_1684_, v_k_1685_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1687_, lean_object* v_keys_1688_, lean_object* v_vals_1689_, lean_object* v_heq_1690_, lean_object* v_i_1691_, lean_object* v_k_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(v_00_u03b2_1687_, v_keys_1688_, v_vals_1689_, v_heq_1690_, v_i_1691_, v_k_1692_);
lean_dec(v_k_1692_);
lean_dec_ref(v_vals_1689_);
lean_dec_ref(v_keys_1688_);
return v_res_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(lean_object* v_todo_1694_, lean_object* v_ks_1695_, lean_object* v_i_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1702_ = lean_array_get_size(v_ks_1695_);
v___x_1703_ = lean_nat_dec_lt(v_i_1696_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
lean_dec(v_i_1696_);
v___x_1704_ = lean_array_get_size(v_todo_1694_);
lean_dec_ref(v_todo_1694_);
v___x_1705_ = lean_unsigned_to_nat(0u);
v___x_1706_ = lean_nat_dec_eq(v___x_1704_, v___x_1705_);
v___x_1707_ = lean_box(v___x_1706_);
v___x_1708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1707_);
return v___x_1708_;
}
else
{
lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1709_ = lean_array_get_size(v_todo_1694_);
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_nat_dec_eq(v___x_1709_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v_e_1715_; lean_object* v_todo_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1712_ = l_Lean_instInhabitedExpr;
v___x_1713_ = lean_unsigned_to_nat(1u);
v___x_1714_ = lean_nat_sub(v___x_1709_, v___x_1713_);
v_e_1715_ = lean_array_get(v___x_1712_, v_todo_1694_, v___x_1714_);
lean_dec(v___x_1714_);
v_todo_1716_ = lean_array_pop(v_todo_1694_);
v___x_1717_ = lean_array_fget_borrowed(v_ks_1695_, v_i_1696_);
v___x_1718_ = lean_box(0);
v___x_1719_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1717_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; 
v___x_1720_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1715_, v___x_1703_, v___x_1719_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
if (lean_obj_tag(v___x_1720_) == 0)
{
lean_object* v_a_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1735_; 
v_a_1721_ = lean_ctor_get(v___x_1720_, 0);
v_isSharedCheck_1735_ = !lean_is_exclusive(v___x_1720_);
if (v_isSharedCheck_1735_ == 0)
{
v___x_1723_ = v___x_1720_;
v_isShared_1724_ = v_isSharedCheck_1735_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_a_1721_);
lean_dec(v___x_1720_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1735_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v_fst_1725_; lean_object* v_snd_1726_; uint8_t v___x_1727_; 
v_fst_1725_ = lean_ctor_get(v_a_1721_, 0);
lean_inc(v_fst_1725_);
v_snd_1726_ = lean_ctor_get(v_a_1721_, 1);
lean_inc(v_snd_1726_);
lean_dec(v_a_1721_);
v___x_1727_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1717_, v_fst_1725_);
lean_dec(v_fst_1725_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; lean_object* v___x_1730_; 
lean_dec(v_snd_1726_);
lean_dec_ref(v_todo_1716_);
lean_dec(v_i_1696_);
v___x_1728_ = lean_box(v___x_1727_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 0, v___x_1728_);
v___x_1730_ = v___x_1723_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v___x_1728_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
lean_del_object(v___x_1723_);
v___x_1732_ = l_Array_append___redArg(v_todo_1716_, v_snd_1726_);
lean_dec(v_snd_1726_);
v___x_1733_ = lean_nat_add(v_i_1696_, v___x_1713_);
lean_dec(v_i_1696_);
v_todo_1694_ = v___x_1732_;
v_i_1696_ = v___x_1733_;
goto _start;
}
}
}
else
{
lean_object* v_a_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1743_; 
lean_dec_ref(v_todo_1716_);
lean_dec(v_i_1696_);
v_a_1736_ = lean_ctor_get(v___x_1720_, 0);
v_isSharedCheck_1743_ = !lean_is_exclusive(v___x_1720_);
if (v_isSharedCheck_1743_ == 0)
{
v___x_1738_ = v___x_1720_;
v_isShared_1739_ = v_isSharedCheck_1743_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_a_1736_);
lean_dec(v___x_1720_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1743_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1741_; 
if (v_isShared_1739_ == 0)
{
v___x_1741_ = v___x_1738_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v_a_1736_);
v___x_1741_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
return v___x_1741_;
}
}
}
}
else
{
lean_object* v___x_1744_; 
lean_dec(v_e_1715_);
v___x_1744_ = lean_nat_add(v_i_1696_, v___x_1713_);
lean_dec(v_i_1696_);
v_todo_1694_ = v_todo_1716_;
v_i_1696_ = v___x_1744_;
goto _start;
}
}
else
{
uint8_t v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
lean_dec(v_i_1696_);
lean_dec_ref(v_todo_1694_);
v___x_1746_ = 0;
v___x_1747_ = lean_box(v___x_1746_);
v___x_1748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1747_);
return v___x_1748_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1___boxed(lean_object* v_todo_1749_, lean_object* v_ks_1750_, lean_object* v_i_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1749_, v_ks_1750_, v_i_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
lean_dec(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec_ref(v___y_1752_);
lean_dec_ref(v_ks_1750_);
return v_res_1757_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object* v_a_1758_, lean_object* v_b_1759_){
_start:
{
lean_object* v_fst_1760_; lean_object* v_fst_1761_; uint8_t v___x_1762_; 
v_fst_1760_ = lean_ctor_get(v_a_1758_, 0);
v_fst_1761_ = lean_ctor_get(v_b_1759_, 0);
v___x_1762_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_1760_, v_fst_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_a_1763_, lean_object* v_b_1764_){
_start:
{
uint8_t v_res_1765_; lean_object* v_r_1766_; 
v_res_1765_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1763_, v_b_1764_);
lean_dec_ref(v_b_1764_);
lean_dec_ref(v_a_1763_);
v_r_1766_ = lean_box(v_res_1765_);
return v_r_1766_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(lean_object* v_as_1767_, lean_object* v_k_1768_, lean_object* v_x_1769_, lean_object* v_x_1770_){
_start:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v_m_1773_; lean_object* v_a_1774_; uint8_t v___x_1775_; 
v___x_1771_ = lean_nat_add(v_x_1769_, v_x_1770_);
v___x_1772_ = lean_unsigned_to_nat(1u);
v_m_1773_ = lean_nat_shiftr(v___x_1771_, v___x_1772_);
lean_dec(v___x_1771_);
v_a_1774_ = lean_array_fget_borrowed(v_as_1767_, v_m_1773_);
v___x_1775_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1774_, v_k_1768_);
if (v___x_1775_ == 0)
{
uint8_t v___x_1776_; 
lean_dec(v_x_1770_);
v___x_1776_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_k_1768_, v_a_1774_);
if (v___x_1776_ == 0)
{
lean_object* v___x_1777_; 
lean_dec(v_m_1773_);
lean_dec(v_x_1769_);
lean_inc(v_a_1774_);
v___x_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1777_, 0, v_a_1774_);
return v___x_1777_;
}
else
{
lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = lean_unsigned_to_nat(0u);
v___x_1779_ = lean_nat_dec_eq(v_m_1773_, v___x_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = lean_nat_sub(v_m_1773_, v___x_1772_);
lean_dec(v_m_1773_);
v___x_1781_ = lean_nat_dec_lt(v___x_1780_, v_x_1769_);
if (v___x_1781_ == 0)
{
v_x_1770_ = v___x_1780_;
goto _start;
}
else
{
lean_object* v___x_1783_; 
lean_dec(v___x_1780_);
lean_dec(v_x_1769_);
v___x_1783_ = lean_box(0);
return v___x_1783_;
}
}
else
{
lean_object* v___x_1784_; 
lean_dec(v_m_1773_);
lean_dec(v_x_1769_);
v___x_1784_ = lean_box(0);
return v___x_1784_;
}
}
}
else
{
lean_object* v___x_1785_; uint8_t v___x_1786_; 
lean_dec(v_x_1769_);
v___x_1785_ = lean_nat_add(v_m_1773_, v___x_1772_);
lean_dec(v_m_1773_);
v___x_1786_ = lean_nat_dec_le(v___x_1785_, v_x_1770_);
if (v___x_1786_ == 0)
{
lean_object* v___x_1787_; 
lean_dec(v___x_1785_);
lean_dec(v_x_1770_);
v___x_1787_ = lean_box(0);
return v___x_1787_;
}
else
{
v_x_1769_ = v___x_1785_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object* v_as_1789_, lean_object* v_k_1790_, lean_object* v_x_1791_, lean_object* v_x_1792_){
_start:
{
lean_object* v_res_1793_; 
v_res_1793_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1789_, v_k_1790_, v_x_1791_, v_x_1792_);
lean_dec_ref(v_k_1790_);
lean_dec_ref(v_as_1789_);
return v_res_1793_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1796_; 
v___x_1796_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(lean_object* v_todo_1797_, lean_object* v_c_1798_, lean_object* v_result_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v___y_1806_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___y_1815_; lean_object* v___y_1816_; lean_object* v_val_1817_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1830_; lean_object* v_val_1831_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v_result_1866_; lean_object* v___y_1867_; lean_object* v___y_1868_; lean_object* v___y_1869_; lean_object* v___y_1870_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v_val_1882_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v_val_1891_; 
if (lean_obj_tag(v_c_1798_) == 3)
{
lean_object* v_keys_1909_; lean_object* v_i_1910_; lean_object* v_v_1911_; lean_object* v___x_1912_; 
v_keys_1909_ = lean_ctor_get(v_c_1798_, 0);
lean_inc_ref(v_keys_1909_);
v_i_1910_ = lean_ctor_get(v_c_1798_, 1);
lean_inc(v_i_1910_);
v_v_1911_ = lean_ctor_get(v_c_1798_, 2);
lean_inc(v_v_1911_);
lean_dec_ref_known(v_c_1798_, 3);
v___x_1912_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1797_, v_keys_1909_, v_i_1910_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
lean_dec_ref(v_keys_1909_);
if (lean_obj_tag(v___x_1912_) == 0)
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1925_; 
v_a_1913_ = lean_ctor_get(v___x_1912_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1912_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1915_ = v___x_1912_;
v_isShared_1916_ = v_isSharedCheck_1925_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___x_1912_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1925_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
uint8_t v___x_1917_; 
v___x_1917_ = lean_unbox(v_a_1913_);
lean_dec(v_a_1913_);
if (v___x_1917_ == 0)
{
lean_object* v___x_1919_; 
lean_dec(v_v_1911_);
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 0, v_result_1799_);
v___x_1919_ = v___x_1915_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_result_1799_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
else
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1921_ = lean_array_push(v_result_1799_, v_v_1911_);
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 0, v___x_1921_);
v___x_1923_ = v___x_1915_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
else
{
lean_object* v_a_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1933_; 
lean_dec(v_v_1911_);
lean_dec_ref(v_result_1799_);
v_a_1926_ = lean_ctor_get(v___x_1912_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1912_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1928_ = v___x_1912_;
v_isShared_1929_ = v_isSharedCheck_1933_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_a_1926_);
lean_dec(v___x_1912_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1933_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v___x_1931_; 
if (v_isShared_1929_ == 0)
{
v___x_1931_ = v___x_1928_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_a_1926_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
}
}
else
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v_val_1937_; uint8_t v___x_1940_; 
v___x_1934_ = lean_array_get_size(v_todo_1797_);
v___x_1935_ = lean_unsigned_to_nat(0u);
v___x_1940_ = lean_nat_dec_eq(v___x_1934_, v___x_1935_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v_val_1964_; 
v___x_1941_ = l_Lean_instInhabitedExpr;
switch(lean_obj_tag(v_c_1798_))
{
case 2:
{
lean_object* v___x_1975_; 
lean_inc_ref(v_c_1798_);
v___x_1975_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v_val_1964_ = v___x_1975_;
goto v___jp_1963_;
}
case 3:
{
lean_object* v___x_1976_; 
lean_inc_ref(v_c_1798_);
v___x_1976_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v_val_1964_ = v___x_1976_;
goto v___jp_1963_;
}
default: 
{
lean_inc_ref(v_c_1798_);
v_val_1964_ = v_c_1798_;
goto v___jp_1963_;
}
}
v___jp_1942_:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v_e_1945_; lean_object* v_todo_1946_; uint8_t v___x_1947_; lean_object* v___x_1948_; 
v___x_1943_ = lean_unsigned_to_nat(1u);
v___x_1944_ = lean_nat_sub(v___x_1934_, v___x_1943_);
v_e_1945_ = lean_array_get(v___x_1941_, v_todo_1797_, v___x_1944_);
lean_dec(v___x_1944_);
v_todo_1946_ = lean_array_pop(v_todo_1797_);
v___x_1947_ = 1;
v___x_1948_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1945_, v___x_1947_, v___x_1940_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
if (lean_obj_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; lean_object* v_fst_1950_; lean_object* v_snd_1951_; lean_object* v___x_1952_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_a_1949_);
lean_dec_ref_known(v___x_1948_, 1);
v_fst_1950_ = lean_ctor_get(v_a_1949_, 0);
lean_inc(v_fst_1950_);
v_snd_1951_ = lean_ctor_get(v_a_1949_, 1);
lean_inc(v_snd_1951_);
lean_dec(v_a_1949_);
v___x_1952_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_obj_tag(v_c_1798_))
{
case 2:
{
lean_object* v___x_1953_; 
lean_inc_ref(v_c_1798_);
v___x_1953_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v___y_1886_ = v_snd_1951_;
v___y_1887_ = v_fst_1950_;
v___y_1888_ = v___x_1943_;
v___y_1889_ = v___x_1952_;
v___y_1890_ = v_todo_1946_;
v_val_1891_ = v___x_1953_;
goto v___jp_1885_;
}
case 3:
{
lean_object* v___x_1954_; 
lean_inc_ref(v_c_1798_);
v___x_1954_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v___y_1886_ = v_snd_1951_;
v___y_1887_ = v_fst_1950_;
v___y_1888_ = v___x_1943_;
v___y_1889_ = v___x_1952_;
v___y_1890_ = v_todo_1946_;
v_val_1891_ = v___x_1954_;
goto v___jp_1885_;
}
default: 
{
lean_inc_ref(v_c_1798_);
v___y_1886_ = v_snd_1951_;
v___y_1887_ = v_fst_1950_;
v___y_1888_ = v___x_1943_;
v___y_1889_ = v___x_1952_;
v___y_1890_ = v_todo_1946_;
v_val_1891_ = v_c_1798_;
goto v___jp_1885_;
}
}
}
else
{
lean_object* v_a_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1962_; 
lean_dec_ref(v_todo_1946_);
lean_dec_ref(v_result_1799_);
lean_dec_ref(v_c_1798_);
v_a_1955_ = lean_ctor_get(v___x_1948_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_1962_ == 0)
{
v___x_1957_ = v___x_1948_;
v_isShared_1958_ = v_isSharedCheck_1962_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_a_1955_);
lean_dec(v___x_1948_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1962_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1960_; 
if (v_isShared_1958_ == 0)
{
v___x_1960_ = v___x_1957_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v_a_1955_);
v___x_1960_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
return v___x_1960_;
}
}
}
}
v___jp_1963_:
{
switch(lean_obj_tag(v_val_1964_))
{
case 0:
{
lean_dec_ref_known(v_val_1964_, 2);
goto v___jp_1942_;
}
case 1:
{
lean_object* v_children_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v_children_1965_ = lean_ctor_get(v_val_1964_, 1);
lean_inc_ref(v_children_1965_);
lean_dec_ref_known(v_val_1964_, 2);
v___x_1966_ = lean_array_get_size(v_children_1965_);
lean_dec_ref(v_children_1965_);
v___x_1967_ = lean_nat_dec_eq(v___x_1966_, v___x_1935_);
if (v___x_1967_ == 0)
{
goto v___jp_1942_;
}
else
{
lean_object* v___x_1968_; 
lean_dec_ref(v_c_1798_);
lean_dec_ref(v_todo_1797_);
v___x_1968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1968_, 0, v_result_1799_);
return v___x_1968_;
}
}
default: 
{
lean_object* v_children_1969_; lean_object* v_base_1970_; lean_object* v_updates_1971_; lean_object* v___x_1972_; uint8_t v___x_1973_; 
v_children_1969_ = lean_ctor_get(v_val_1964_, 1);
lean_inc_ref(v_children_1969_);
lean_dec_ref_known(v_val_1964_, 2);
v_base_1970_ = lean_ctor_get(v_children_1969_, 0);
lean_inc_ref(v_base_1970_);
v_updates_1971_ = lean_ctor_get(v_children_1969_, 1);
lean_inc(v_updates_1971_);
lean_dec_ref(v_children_1969_);
v___x_1972_ = lean_array_get_size(v_base_1970_);
lean_dec_ref(v_base_1970_);
v___x_1973_ = lean_nat_dec_eq(v___x_1972_, v___x_1935_);
if (v___x_1973_ == 0)
{
lean_dec(v_updates_1971_);
goto v___jp_1942_;
}
else
{
if (lean_obj_tag(v_updates_1971_) == 0)
{
lean_dec_ref_known(v_updates_1971_, 5);
goto v___jp_1942_;
}
else
{
lean_object* v___x_1974_; 
lean_dec_ref(v_c_1798_);
lean_dec_ref(v_todo_1797_);
v___x_1974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1974_, 0, v_result_1799_);
return v___x_1974_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_todo_1797_);
switch(lean_obj_tag(v_c_1798_))
{
case 2:
{
lean_object* v___x_1977_; 
v___x_1977_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v_val_1937_ = v___x_1977_;
goto v___jp_1936_;
}
case 3:
{
lean_object* v___x_1978_; 
v___x_1978_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v_val_1937_ = v___x_1978_;
goto v___jp_1936_;
}
default: 
{
v_val_1937_ = v_c_1798_;
goto v___jp_1936_;
}
}
}
v___jp_1936_:
{
if (lean_obj_tag(v_val_1937_) == 0)
{
lean_object* v___x_1938_; 
lean_dec_ref_known(v_val_1937_, 2);
v___x_1938_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_1806_ = v___x_1938_;
goto v___jp_1805_;
}
else
{
lean_object* v_vs_1939_; 
v_vs_1939_ = lean_ctor_get(v_val_1937_, 0);
lean_inc_ref(v_vs_1939_);
lean_dec_ref(v_val_1937_);
v___y_1806_ = v_vs_1939_;
goto v___jp_1805_;
}
}
}
v___jp_1805_:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1807_ = l_Array_append___redArg(v_result_1799_, v___y_1806_);
lean_dec_ref(v___y_1806_);
v___x_1808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1808_, 0, v___x_1807_);
return v___x_1808_;
}
v___jp_1809_:
{
lean_object* v___x_1818_; 
v___x_1818_ = l_Array_append___redArg(v___y_1816_, v___y_1810_);
lean_dec_ref(v___y_1810_);
v_todo_1797_ = v___x_1818_;
v_c_1798_ = v_val_1817_;
v_result_1799_ = v___y_1811_;
v___y_1800_ = v___y_1815_;
v___y_1801_ = v___y_1814_;
v___y_1802_ = v___y_1813_;
v___y_1803_ = v___y_1812_;
goto _start;
}
v___jp_1820_:
{
switch(lean_obj_tag(v_val_1831_))
{
case 0:
{
lean_object* v_key_1832_; lean_object* v_child_1833_; uint8_t v___x_1834_; 
v_key_1832_ = lean_ctor_get(v_val_1831_, 0);
lean_inc(v_key_1832_);
v_child_1833_ = lean_ctor_get(v_val_1831_, 1);
lean_inc_ref(v_child_1833_);
lean_dec_ref_known(v_val_1831_, 2);
v___x_1834_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1832_, v___y_1827_);
lean_dec(v___y_1827_);
lean_dec(v_key_1832_);
if (v___x_1834_ == 0)
{
lean_object* v___x_1835_; 
lean_dec_ref(v_child_1833_);
lean_dec_ref(v___y_1830_);
lean_dec_ref(v___y_1821_);
v___x_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1835_, 0, v___y_1823_);
return v___x_1835_;
}
else
{
v___y_1810_ = v___y_1821_;
v___y_1811_ = v___y_1823_;
v___y_1812_ = v___y_1824_;
v___y_1813_ = v___y_1825_;
v___y_1814_ = v___y_1826_;
v___y_1815_ = v___y_1828_;
v___y_1816_ = v___y_1830_;
v_val_1817_ = v_child_1833_;
goto v___jp_1809_;
}
}
case 1:
{
lean_object* v_children_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1855_; 
v_children_1836_ = lean_ctor_get(v_val_1831_, 1);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_val_1831_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v_val_1831_, 0);
lean_dec(v_unused_1856_);
v___x_1838_ = v_val_1831_;
v_isShared_1839_ = v_isSharedCheck_1855_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_children_1836_);
lean_dec(v_val_1831_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1855_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; 
v___x_1840_ = lean_unsigned_to_nat(0u);
v___x_1841_ = lean_array_get_size(v_children_1836_);
v___x_1842_ = lean_nat_dec_lt(v___x_1840_, v___x_1841_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; 
lean_del_object(v___x_1838_);
lean_dec_ref(v_children_1836_);
lean_dec_ref(v___y_1830_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1821_);
v___x_1843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1843_, 0, v___y_1823_);
return v___x_1843_;
}
else
{
lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = lean_nat_sub(v___x_1841_, v___y_1829_);
v___x_1845_ = lean_nat_dec_le(v___x_1840_, v___x_1844_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; 
lean_dec(v___x_1844_);
lean_del_object(v___x_1838_);
lean_dec_ref(v_children_1836_);
lean_dec_ref(v___y_1830_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1821_);
v___x_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1846_, 0, v___y_1823_);
return v___x_1846_;
}
else
{
lean_object* v___x_1847_; lean_object* v___x_1849_; 
v___x_1847_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_1839_ == 0)
{
lean_ctor_set_tag(v___x_1838_, 0);
lean_ctor_set(v___x_1838_, 1, v___x_1847_);
lean_ctor_set(v___x_1838_, 0, v___y_1827_);
v___x_1849_ = v___x_1838_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v___y_1827_);
lean_ctor_set(v_reuseFailAlloc_1854_, 1, v___x_1847_);
v___x_1849_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_1836_, v___x_1849_, v___x_1840_, v___x_1844_);
lean_dec_ref(v___x_1849_);
lean_dec_ref(v_children_1836_);
if (lean_obj_tag(v___x_1850_) == 0)
{
lean_object* v___x_1851_; 
lean_dec_ref(v___y_1830_);
lean_dec_ref(v___y_1821_);
v___x_1851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1851_, 0, v___y_1823_);
return v___x_1851_;
}
else
{
lean_object* v_val_1852_; lean_object* v_snd_1853_; 
v_val_1852_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_val_1852_);
lean_dec_ref_known(v___x_1850_, 1);
v_snd_1853_ = lean_ctor_get(v_val_1852_, 1);
lean_inc(v_snd_1853_);
lean_dec(v_val_1852_);
v___y_1810_ = v___y_1821_;
v___y_1811_ = v___y_1823_;
v___y_1812_ = v___y_1824_;
v___y_1813_ = v___y_1825_;
v___y_1814_ = v___y_1826_;
v___y_1815_ = v___y_1828_;
v___y_1816_ = v___y_1830_;
v_val_1817_ = v_snd_1853_;
goto v___jp_1809_;
}
}
}
}
}
}
default: 
{
lean_object* v_children_1857_; lean_object* v___x_1858_; 
v_children_1857_ = lean_ctor_get(v_val_1831_, 1);
lean_inc_ref(v_children_1857_);
lean_dec_ref_known(v_val_1831_, 2);
lean_inc_ref(v___y_1822_);
v___x_1858_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_1822_, v_children_1857_, v___y_1827_);
if (lean_obj_tag(v___x_1858_) == 0)
{
lean_object* v___x_1859_; 
lean_dec_ref(v___y_1830_);
lean_dec_ref(v___y_1821_);
v___x_1859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1859_, 0, v___y_1823_);
return v___x_1859_;
}
else
{
lean_object* v_val_1860_; 
v_val_1860_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_val_1860_);
lean_dec_ref_known(v___x_1858_, 1);
v___y_1810_ = v___y_1821_;
v___y_1811_ = v___y_1823_;
v___y_1812_ = v___y_1824_;
v___y_1813_ = v___y_1825_;
v___y_1814_ = v___y_1826_;
v___y_1815_ = v___y_1828_;
v___y_1816_ = v___y_1830_;
v_val_1817_ = v_val_1860_;
goto v___jp_1809_;
}
}
}
}
v___jp_1861_:
{
lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1871_ = lean_box(0);
v___x_1872_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___y_1863_, v___x_1871_);
if (v___x_1872_ == 0)
{
lean_object* v___x_1873_; 
v___x_1873_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_obj_tag(v_c_1798_))
{
case 2:
{
lean_object* v___x_1874_; 
v___x_1874_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v___y_1821_ = v___y_1862_;
v___y_1822_ = v___x_1873_;
v___y_1823_ = v_result_1866_;
v___y_1824_ = v___y_1870_;
v___y_1825_ = v___y_1869_;
v___y_1826_ = v___y_1868_;
v___y_1827_ = v___y_1863_;
v___y_1828_ = v___y_1867_;
v___y_1829_ = v___y_1864_;
v___y_1830_ = v___y_1865_;
v_val_1831_ = v___x_1874_;
goto v___jp_1820_;
}
case 3:
{
lean_object* v___x_1875_; 
v___x_1875_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1798_);
v___y_1821_ = v___y_1862_;
v___y_1822_ = v___x_1873_;
v___y_1823_ = v_result_1866_;
v___y_1824_ = v___y_1870_;
v___y_1825_ = v___y_1869_;
v___y_1826_ = v___y_1868_;
v___y_1827_ = v___y_1863_;
v___y_1828_ = v___y_1867_;
v___y_1829_ = v___y_1864_;
v___y_1830_ = v___y_1865_;
v_val_1831_ = v___x_1875_;
goto v___jp_1820_;
}
default: 
{
v___y_1821_ = v___y_1862_;
v___y_1822_ = v___x_1873_;
v___y_1823_ = v_result_1866_;
v___y_1824_ = v___y_1870_;
v___y_1825_ = v___y_1869_;
v___y_1826_ = v___y_1868_;
v___y_1827_ = v___y_1863_;
v___y_1828_ = v___y_1867_;
v___y_1829_ = v___y_1864_;
v___y_1830_ = v___y_1865_;
v_val_1831_ = v_c_1798_;
goto v___jp_1820_;
}
}
}
else
{
lean_object* v___x_1876_; 
lean_dec_ref(v___y_1865_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec_ref(v_c_1798_);
v___x_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1876_, 0, v_result_1866_);
return v___x_1876_;
}
}
v___jp_1877_:
{
lean_object* v___x_1883_; 
lean_inc_ref(v___y_1881_);
v___x_1883_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v___y_1881_, v_val_1882_, v_result_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
if (lean_obj_tag(v___x_1883_) == 0)
{
lean_object* v_a_1884_; 
v_a_1884_ = lean_ctor_get(v___x_1883_, 0);
lean_inc(v_a_1884_);
lean_dec_ref_known(v___x_1883_, 1);
v___y_1862_ = v___y_1878_;
v___y_1863_ = v___y_1879_;
v___y_1864_ = v___y_1880_;
v___y_1865_ = v___y_1881_;
v_result_1866_ = v_a_1884_;
v___y_1867_ = v___y_1800_;
v___y_1868_ = v___y_1801_;
v___y_1869_ = v___y_1802_;
v___y_1870_ = v___y_1803_;
goto v___jp_1861_;
}
else
{
lean_dec_ref(v___y_1881_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
lean_dec_ref(v_c_1798_);
return v___x_1883_;
}
}
v___jp_1885_:
{
switch(lean_obj_tag(v_val_1891_))
{
case 0:
{
lean_object* v_key_1892_; lean_object* v_child_1893_; lean_object* v___x_1894_; uint8_t v___x_1895_; 
v_key_1892_ = lean_ctor_get(v_val_1891_, 0);
lean_inc(v_key_1892_);
v_child_1893_ = lean_ctor_get(v_val_1891_, 1);
lean_inc_ref(v_child_1893_);
lean_dec_ref_known(v_val_1891_, 2);
v___x_1894_ = lean_box(0);
v___x_1895_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1892_, v___x_1894_);
lean_dec(v_key_1892_);
if (v___x_1895_ == 0)
{
lean_dec_ref(v_child_1893_);
v___y_1862_ = v___y_1886_;
v___y_1863_ = v___y_1887_;
v___y_1864_ = v___y_1888_;
v___y_1865_ = v___y_1890_;
v_result_1866_ = v_result_1799_;
v___y_1867_ = v___y_1800_;
v___y_1868_ = v___y_1801_;
v___y_1869_ = v___y_1802_;
v___y_1870_ = v___y_1803_;
goto v___jp_1861_;
}
else
{
v___y_1878_ = v___y_1886_;
v___y_1879_ = v___y_1887_;
v___y_1880_ = v___y_1888_;
v___y_1881_ = v___y_1890_;
v_val_1882_ = v_child_1893_;
goto v___jp_1877_;
}
}
case 1:
{
lean_object* v_children_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v___x_1899_; 
v_children_1896_ = lean_ctor_get(v_val_1891_, 1);
lean_inc_ref(v_children_1896_);
lean_dec_ref_known(v_val_1891_, 2);
v___x_1897_ = lean_unsigned_to_nat(0u);
v___x_1898_ = lean_array_get_size(v_children_1896_);
v___x_1899_ = lean_nat_dec_lt(v___x_1897_, v___x_1898_);
if (v___x_1899_ == 0)
{
lean_dec_ref(v_children_1896_);
v___y_1862_ = v___y_1886_;
v___y_1863_ = v___y_1887_;
v___y_1864_ = v___y_1888_;
v___y_1865_ = v___y_1890_;
v_result_1866_ = v_result_1799_;
v___y_1867_ = v___y_1800_;
v___y_1868_ = v___y_1801_;
v___y_1869_ = v___y_1802_;
v___y_1870_ = v___y_1803_;
goto v___jp_1861_;
}
else
{
lean_object* v___x_1900_; lean_object* v_fst_1901_; lean_object* v_snd_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v___x_1900_ = lean_array_fget(v_children_1896_, v___x_1897_);
lean_dec_ref(v_children_1896_);
v_fst_1901_ = lean_ctor_get(v___x_1900_, 0);
lean_inc(v_fst_1901_);
v_snd_1902_ = lean_ctor_get(v___x_1900_, 1);
lean_inc(v_snd_1902_);
lean_dec(v___x_1900_);
v___x_1903_ = lean_box(0);
v___x_1904_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_1901_, v___x_1903_);
lean_dec(v_fst_1901_);
if (v___x_1904_ == 0)
{
lean_dec(v_snd_1902_);
v___y_1862_ = v___y_1886_;
v___y_1863_ = v___y_1887_;
v___y_1864_ = v___y_1888_;
v___y_1865_ = v___y_1890_;
v_result_1866_ = v_result_1799_;
v___y_1867_ = v___y_1800_;
v___y_1868_ = v___y_1801_;
v___y_1869_ = v___y_1802_;
v___y_1870_ = v___y_1803_;
goto v___jp_1861_;
}
else
{
v___y_1878_ = v___y_1886_;
v___y_1879_ = v___y_1887_;
v___y_1880_ = v___y_1888_;
v___y_1881_ = v___y_1890_;
v_val_1882_ = v_snd_1902_;
goto v___jp_1877_;
}
}
}
default: 
{
lean_object* v_children_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v_children_1905_ = lean_ctor_get(v_val_1891_, 1);
lean_inc_ref(v_children_1905_);
lean_dec_ref_known(v_val_1891_, 2);
v___x_1906_ = lean_box(0);
lean_inc_ref(v___y_1889_);
v___x_1907_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_1889_, v_children_1905_, v___x_1906_);
if (lean_obj_tag(v___x_1907_) == 0)
{
v___y_1862_ = v___y_1886_;
v___y_1863_ = v___y_1887_;
v___y_1864_ = v___y_1888_;
v___y_1865_ = v___y_1890_;
v_result_1866_ = v_result_1799_;
v___y_1867_ = v___y_1800_;
v___y_1868_ = v___y_1801_;
v___y_1869_ = v___y_1802_;
v___y_1870_ = v___y_1803_;
goto v___jp_1861_;
}
else
{
lean_object* v_val_1908_; 
v_val_1908_ = lean_ctor_get(v___x_1907_, 0);
lean_inc(v_val_1908_);
lean_dec_ref_known(v___x_1907_, 1);
v___y_1878_ = v___y_1886_;
v___y_1879_ = v___y_1887_;
v___y_1880_ = v___y_1888_;
v___y_1881_ = v___y_1890_;
v_val_1882_ = v_val_1908_;
goto v___jp_1877_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___boxed(lean_object* v_todo_1979_, lean_object* v_c_1980_, lean_object* v_result_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1979_, v_c_1980_, v_result_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
return v_res_1987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(lean_object* v_todo_1988_, lean_object* v_c_1989_, lean_object* v_result_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v___x_1996_; 
v___x_1996_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1988_, v_c_1989_, v_result_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___boxed(lean_object* v_todo_1997_, lean_object* v_c_1998_, lean_object* v_result_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(v_todo_1997_, v_c_1998_, v_result_1999_, v_a_2000_, v_a_2001_, v_a_2002_, v_a_2003_);
lean_dec(v_a_2003_);
lean_dec_ref(v_a_2002_);
lean_dec(v_a_2001_);
lean_dec_ref(v_a_2000_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(lean_object* v_00_u03b1_2006_, lean_object* v_todo_2007_, lean_object* v_c_2008_, lean_object* v_result_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_){
_start:
{
lean_object* v___x_2015_; 
v___x_2015_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_2007_, v_c_2008_, v_result_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_2016_, lean_object* v_todo_2017_, lean_object* v_c_2018_, lean_object* v_result_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(v_00_u03b1_2016_, v_todo_2017_, v_c_2018_, v_result_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_);
lean_dec(v_a_2023_);
lean_dec_ref(v_a_2022_);
lean_dec(v_a_2021_);
lean_dec_ref(v_a_2020_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(lean_object* v_00_u03b1_2026_, lean_object* v_todo_2027_, lean_object* v_c_2028_, lean_object* v_result_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_2027_, v_c_2028_, v_result_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___boxed(lean_object* v_00_u03b1_2036_, lean_object* v_todo_2037_, lean_object* v_c_2038_, lean_object* v_result_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v_res_2045_; 
v_res_2045_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(v_00_u03b1_2036_, v_todo_2037_, v_c_2038_, v_result_2039_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(lean_object* v_00_u03b1_2046_, lean_object* v_as_2047_, lean_object* v_k_2048_, lean_object* v_x_2049_, lean_object* v_x_2050_, lean_object* v_x_2051_){
_start:
{
lean_object* v___x_2052_; 
v___x_2052_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_2047_, v_k_2048_, v_x_2049_, v_x_2050_);
return v___x_2052_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2053_, lean_object* v_as_2054_, lean_object* v_k_2055_, lean_object* v_x_2056_, lean_object* v_x_2057_, lean_object* v_x_2058_){
_start:
{
lean_object* v_res_2059_; 
v_res_2059_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(v_00_u03b1_2053_, v_as_2054_, v_k_2055_, v_x_2056_, v_x_2057_, v_x_2058_);
lean_dec_ref(v_k_2055_);
lean_dec_ref(v_as_2054_);
return v_res_2059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(lean_object* v_d_2060_, lean_object* v_k_2061_, lean_object* v_args_2062_, lean_object* v_result_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_){
_start:
{
lean_object* v___x_2069_; 
v___x_2069_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2060_, v_k_2061_);
if (lean_obj_tag(v___x_2069_) == 0)
{
lean_object* v___x_2070_; 
lean_dec_ref(v_args_2062_);
v___x_2070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2070_, 0, v_result_2063_);
return v___x_2070_;
}
else
{
lean_object* v_val_2071_; lean_object* v___x_2072_; 
v_val_2071_ = lean_ctor_get(v___x_2069_, 0);
lean_inc(v_val_2071_);
lean_dec_ref_known(v___x_2069_, 1);
v___x_2072_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_args_2062_, v_val_2071_, v_result_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_);
return v___x_2072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg___boxed(lean_object* v_d_2073_, lean_object* v_k_2074_, lean_object* v_args_2075_, lean_object* v_result_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_2073_, v_k_2074_, v_args_2075_, v_result_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_);
lean_dec(v_a_2080_);
lean_dec_ref(v_a_2079_);
lean_dec(v_a_2078_);
lean_dec_ref(v_a_2077_);
lean_dec(v_k_2074_);
lean_dec_ref(v_d_2073_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(lean_object* v_00_u03b1_2083_, lean_object* v_d_2084_, lean_object* v_k_2085_, lean_object* v_args_2086_, lean_object* v_result_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_){
_start:
{
lean_object* v___x_2093_; 
v___x_2093_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_2084_, v_k_2085_, v_args_2086_, v_result_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___boxed(lean_object* v_00_u03b1_2094_, lean_object* v_d_2095_, lean_object* v_k_2096_, lean_object* v_args_2097_, lean_object* v_result_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v_res_2104_; 
v_res_2104_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(v_00_u03b1_2094_, v_d_2095_, v_k_2096_, v_args_2097_, v_result_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec(v_a_2100_);
lean_dec_ref(v_a_2099_);
lean_dec(v_k_2096_);
lean_dec_ref(v_d_2095_);
return v_res_2104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(lean_object* v_e_2105_, uint8_t v___x_2106_, lean_object* v_result_2107_, lean_object* v_d_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_){
_start:
{
lean_object* v___x_2114_; 
v___x_2114_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_2105_, v___x_2106_, v___x_2106_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
if (lean_obj_tag(v___x_2114_) == 0)
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2158_; 
v_a_2115_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2158_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2158_ == 0)
{
v___x_2117_ = v___x_2114_;
v_isShared_2118_ = v_isSharedCheck_2158_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2114_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2158_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v_fst_2119_; 
v_fst_2119_ = lean_ctor_get(v_a_2115_, 0);
lean_inc(v_fst_2119_);
if (lean_obj_tag(v_fst_2119_) == 0)
{
lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2129_; 
v_isSharedCheck_2129_ = !lean_is_exclusive(v_a_2115_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; lean_object* v_unused_2131_; 
v_unused_2130_ = lean_ctor_get(v_a_2115_, 1);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_a_2115_, 0);
lean_dec(v_unused_2131_);
v___x_2121_ = v_a_2115_;
v_isShared_2122_ = v_isSharedCheck_2129_;
goto v_resetjp_2120_;
}
else
{
lean_dec(v_a_2115_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2129_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2124_; 
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 1, v_result_2107_);
v___x_2124_ = v___x_2121_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_fst_2119_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_result_2107_);
v___x_2124_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
lean_object* v___x_2126_; 
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 0, v___x_2124_);
v___x_2126_ = v___x_2117_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2124_);
v___x_2126_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
return v___x_2126_;
}
}
}
}
else
{
lean_object* v_snd_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2156_; 
lean_del_object(v___x_2117_);
v_snd_2132_ = lean_ctor_get(v_a_2115_, 1);
v_isSharedCheck_2156_ = !lean_is_exclusive(v_a_2115_);
if (v_isSharedCheck_2156_ == 0)
{
lean_object* v_unused_2157_; 
v_unused_2157_ = lean_ctor_get(v_a_2115_, 0);
lean_dec(v_unused_2157_);
v___x_2134_ = v_a_2115_;
v_isShared_2135_ = v_isSharedCheck_2156_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_snd_2132_);
lean_dec(v_a_2115_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2156_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2136_; 
v___x_2136_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_2108_, v_fst_2119_, v_snd_2132_, v_result_2107_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
if (lean_obj_tag(v___x_2136_) == 0)
{
lean_object* v_a_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2147_; 
v_a_2137_ = lean_ctor_get(v___x_2136_, 0);
v_isSharedCheck_2147_ = !lean_is_exclusive(v___x_2136_);
if (v_isSharedCheck_2147_ == 0)
{
v___x_2139_ = v___x_2136_;
v_isShared_2140_ = v_isSharedCheck_2147_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_a_2137_);
lean_dec(v___x_2136_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2147_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v___x_2142_; 
if (v_isShared_2135_ == 0)
{
lean_ctor_set(v___x_2134_, 1, v_a_2137_);
v___x_2142_ = v___x_2134_;
goto v_reusejp_2141_;
}
else
{
lean_object* v_reuseFailAlloc_2146_; 
v_reuseFailAlloc_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2146_, 0, v_fst_2119_);
lean_ctor_set(v_reuseFailAlloc_2146_, 1, v_a_2137_);
v___x_2142_ = v_reuseFailAlloc_2146_;
goto v_reusejp_2141_;
}
v_reusejp_2141_:
{
lean_object* v___x_2144_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 0, v___x_2142_);
v___x_2144_ = v___x_2139_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v___x_2142_);
v___x_2144_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
return v___x_2144_;
}
}
}
}
else
{
lean_object* v_a_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2155_; 
lean_del_object(v___x_2134_);
lean_dec(v_fst_2119_);
v_a_2148_ = lean_ctor_get(v___x_2136_, 0);
v_isSharedCheck_2155_ = !lean_is_exclusive(v___x_2136_);
if (v_isSharedCheck_2155_ == 0)
{
v___x_2150_ = v___x_2136_;
v_isShared_2151_ = v_isSharedCheck_2155_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_a_2148_);
lean_dec(v___x_2136_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2155_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2153_; 
if (v_isShared_2151_ == 0)
{
v___x_2153_ = v___x_2150_;
goto v_reusejp_2152_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v_a_2148_);
v___x_2153_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2152_;
}
v_reusejp_2152_:
{
return v___x_2153_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2159_; lean_object* v___x_2161_; uint8_t v_isShared_2162_; uint8_t v_isSharedCheck_2166_; 
lean_dec_ref(v_result_2107_);
v_a_2159_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2166_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2166_ == 0)
{
v___x_2161_ = v___x_2114_;
v_isShared_2162_ = v_isSharedCheck_2166_;
goto v_resetjp_2160_;
}
else
{
lean_inc(v_a_2159_);
lean_dec(v___x_2114_);
v___x_2161_ = lean_box(0);
v_isShared_2162_ = v_isSharedCheck_2166_;
goto v_resetjp_2160_;
}
v_resetjp_2160_:
{
lean_object* v___x_2164_; 
if (v_isShared_2162_ == 0)
{
v___x_2164_ = v___x_2161_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v_a_2159_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0___boxed(lean_object* v_e_2167_, lean_object* v___x_2168_, lean_object* v_result_2169_, lean_object* v_d_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
uint8_t v___x_802__boxed_2176_; lean_object* v_res_2177_; 
v___x_802__boxed_2176_ = lean_unbox(v___x_2168_);
v_res_2177_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_2167_, v___x_802__boxed_2176_, v_result_2169_, v_d_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec_ref(v_d_2170_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(lean_object* v_d_2178_, lean_object* v_e_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v___y_2186_; lean_object* v___x_2203_; uint8_t v_transparency_2204_; lean_object* v_result_2205_; uint8_t v___x_2206_; uint8_t v___x_2207_; uint8_t v___x_2208_; 
v___x_2203_ = l_Lean_Meta_Context_config(v_a_2180_);
v_transparency_2204_ = lean_ctor_get_uint8(v___x_2203_, 9);
lean_dec_ref(v___x_2203_);
v_result_2205_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_2178_);
v___x_2206_ = 1;
v___x_2207_ = 2;
v___x_2208_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2204_, v___x_2207_);
if (v___x_2208_ == 0)
{
lean_object* v_keyedConfig_2209_; uint8_t v_trackZetaDelta_2210_; lean_object* v_zetaDeltaSet_2211_; lean_object* v_lctx_2212_; lean_object* v_localInstances_2213_; lean_object* v_defEqCtx_x3f_2214_; lean_object* v_synthPendingDepth_2215_; lean_object* v_customCanUnfoldPredicate_x3f_2216_; uint8_t v_univApprox_2217_; uint8_t v_inTypeClassResolution_2218_; uint8_t v_cacheInferType_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v_keyedConfig_2209_ = lean_ctor_get(v_a_2180_, 0);
v_trackZetaDelta_2210_ = lean_ctor_get_uint8(v_a_2180_, sizeof(void*)*7);
v_zetaDeltaSet_2211_ = lean_ctor_get(v_a_2180_, 1);
v_lctx_2212_ = lean_ctor_get(v_a_2180_, 2);
v_localInstances_2213_ = lean_ctor_get(v_a_2180_, 3);
v_defEqCtx_x3f_2214_ = lean_ctor_get(v_a_2180_, 4);
v_synthPendingDepth_2215_ = lean_ctor_get(v_a_2180_, 5);
v_customCanUnfoldPredicate_x3f_2216_ = lean_ctor_get(v_a_2180_, 6);
v_univApprox_2217_ = lean_ctor_get_uint8(v_a_2180_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2218_ = lean_ctor_get_uint8(v_a_2180_, sizeof(void*)*7 + 2);
v_cacheInferType_2219_ = lean_ctor_get_uint8(v_a_2180_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2209_);
v___x_2220_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2207_, v_keyedConfig_2209_);
lean_inc(v_customCanUnfoldPredicate_x3f_2216_);
lean_inc(v_synthPendingDepth_2215_);
lean_inc(v_defEqCtx_x3f_2214_);
lean_inc_ref(v_localInstances_2213_);
lean_inc_ref(v_lctx_2212_);
lean_inc(v_zetaDeltaSet_2211_);
v___x_2221_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2221_, 0, v___x_2220_);
lean_ctor_set(v___x_2221_, 1, v_zetaDeltaSet_2211_);
lean_ctor_set(v___x_2221_, 2, v_lctx_2212_);
lean_ctor_set(v___x_2221_, 3, v_localInstances_2213_);
lean_ctor_set(v___x_2221_, 4, v_defEqCtx_x3f_2214_);
lean_ctor_set(v___x_2221_, 5, v_synthPendingDepth_2215_);
lean_ctor_set(v___x_2221_, 6, v_customCanUnfoldPredicate_x3f_2216_);
lean_ctor_set_uint8(v___x_2221_, sizeof(void*)*7, v_trackZetaDelta_2210_);
lean_ctor_set_uint8(v___x_2221_, sizeof(void*)*7 + 1, v_univApprox_2217_);
lean_ctor_set_uint8(v___x_2221_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2218_);
lean_ctor_set_uint8(v___x_2221_, sizeof(void*)*7 + 3, v_cacheInferType_2219_);
v___x_2222_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_2179_, v___x_2206_, v_result_2205_, v_d_2178_, v___x_2221_, v_a_2181_, v_a_2182_, v_a_2183_);
lean_dec_ref_known(v___x_2221_, 7);
v___y_2186_ = v___x_2222_;
goto v___jp_2185_;
}
else
{
lean_object* v___x_2223_; 
v___x_2223_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_2179_, v___x_2206_, v_result_2205_, v_d_2178_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
v___y_2186_ = v___x_2223_;
goto v___jp_2185_;
}
v___jp_2185_:
{
if (lean_obj_tag(v___y_2186_) == 0)
{
lean_object* v_a_2187_; lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2194_; 
v_a_2187_ = lean_ctor_get(v___y_2186_, 0);
v_isSharedCheck_2194_ = !lean_is_exclusive(v___y_2186_);
if (v_isSharedCheck_2194_ == 0)
{
v___x_2189_ = v___y_2186_;
v_isShared_2190_ = v_isSharedCheck_2194_;
goto v_resetjp_2188_;
}
else
{
lean_inc(v_a_2187_);
lean_dec(v___y_2186_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2194_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
lean_object* v___x_2192_; 
if (v_isShared_2190_ == 0)
{
v___x_2192_ = v___x_2189_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v_a_2187_);
v___x_2192_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
return v___x_2192_;
}
}
}
else
{
lean_object* v_a_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2202_; 
v_a_2195_ = lean_ctor_get(v___y_2186_, 0);
v_isSharedCheck_2202_ = !lean_is_exclusive(v___y_2186_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2197_ = v___y_2186_;
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_a_2195_);
lean_dec(v___y_2186_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2200_; 
if (v_isShared_2198_ == 0)
{
v___x_2200_ = v___x_2197_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v_a_2195_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___boxed(lean_object* v_d_2224_, lean_object* v_e_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_){
_start:
{
lean_object* v_res_2231_; 
v_res_2231_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2224_, v_e_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_);
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_a_2227_);
lean_dec_ref(v_a_2226_);
lean_dec_ref(v_d_2224_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(lean_object* v_00_u03b1_2232_, lean_object* v_d_2233_, lean_object* v_e_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2233_, v_e_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_2241_, lean_object* v_d_2242_, lean_object* v_e_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(v_00_u03b1_2241_, v_d_2242_, v_e_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_);
lean_dec(v_a_2247_);
lean_dec_ref(v_a_2246_);
lean_dec(v_a_2245_);
lean_dec_ref(v_a_2244_);
lean_dec_ref(v_d_2242_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg(lean_object* v_d_2250_, lean_object* v_e_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_){
_start:
{
lean_object* v___x_2257_; 
v___x_2257_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2250_, v_e_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_);
if (lean_obj_tag(v___x_2257_) == 0)
{
lean_object* v_a_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2266_; 
v_a_2258_ = lean_ctor_get(v___x_2257_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v___x_2257_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2260_ = v___x_2257_;
v_isShared_2261_ = v_isSharedCheck_2266_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_a_2258_);
lean_dec(v___x_2257_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2266_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v_snd_2262_; lean_object* v___x_2264_; 
v_snd_2262_ = lean_ctor_get(v_a_2258_, 1);
lean_inc(v_snd_2262_);
lean_dec(v_a_2258_);
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 0, v_snd_2262_);
v___x_2264_ = v___x_2260_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_snd_2262_);
v___x_2264_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
return v___x_2264_;
}
}
}
else
{
lean_object* v_a_2267_; lean_object* v___x_2269_; uint8_t v_isShared_2270_; uint8_t v_isSharedCheck_2274_; 
v_a_2267_ = lean_ctor_get(v___x_2257_, 0);
v_isSharedCheck_2274_ = !lean_is_exclusive(v___x_2257_);
if (v_isSharedCheck_2274_ == 0)
{
v___x_2269_ = v___x_2257_;
v_isShared_2270_ = v_isSharedCheck_2274_;
goto v_resetjp_2268_;
}
else
{
lean_inc(v_a_2267_);
lean_dec(v___x_2257_);
v___x_2269_ = lean_box(0);
v_isShared_2270_ = v_isSharedCheck_2274_;
goto v_resetjp_2268_;
}
v_resetjp_2268_:
{
lean_object* v___x_2272_; 
if (v_isShared_2270_ == 0)
{
v___x_2272_ = v___x_2269_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v_a_2267_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg___boxed(lean_object* v_d_2275_, lean_object* v_e_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_){
_start:
{
lean_object* v_res_2282_; 
v_res_2282_ = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_2275_, v_e_2276_, v_a_2277_, v_a_2278_, v_a_2279_, v_a_2280_);
lean_dec(v_a_2280_);
lean_dec_ref(v_a_2279_);
lean_dec(v_a_2278_);
lean_dec_ref(v_a_2277_);
lean_dec_ref(v_d_2275_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch(lean_object* v_00_u03b1_2283_, lean_object* v_d_2284_, lean_object* v_e_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_2284_, v_e_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___boxed(lean_object* v_00_u03b1_2292_, lean_object* v_d_2293_, lean_object* v_e_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Lean_Meta_DiscrTree_getMatch(v_00_u03b1_2292_, v_d_2293_, v_e_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_);
lean_dec(v_a_2298_);
lean_dec_ref(v_a_2297_);
lean_dec(v_a_2296_);
lean_dec_ref(v_a_2295_);
lean_dec_ref(v_d_2293_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_DiscrTree_getMatchN_spec__0___redArg(lean_object* v_a_2301_, lean_object* v_b_2302_){
_start:
{
lean_object* v_array_2303_; lean_object* v_start_2304_; lean_object* v_stop_2305_; lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2318_; 
v_array_2303_ = lean_ctor_get(v_a_2301_, 0);
v_start_2304_ = lean_ctor_get(v_a_2301_, 1);
v_stop_2305_ = lean_ctor_get(v_a_2301_, 2);
v_isSharedCheck_2318_ = !lean_is_exclusive(v_a_2301_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2307_ = v_a_2301_;
v_isShared_2308_ = v_isSharedCheck_2318_;
goto v_resetjp_2306_;
}
else
{
lean_inc(v_stop_2305_);
lean_inc(v_start_2304_);
lean_inc(v_array_2303_);
lean_dec(v_a_2301_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2318_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
uint8_t v___x_2309_; 
v___x_2309_ = lean_nat_dec_lt(v_start_2304_, v_stop_2305_);
if (v___x_2309_ == 0)
{
lean_del_object(v___x_2307_);
lean_dec(v_stop_2305_);
lean_dec(v_start_2304_);
lean_dec_ref(v_array_2303_);
return v_b_2302_;
}
else
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2313_; 
v___x_2310_ = lean_unsigned_to_nat(1u);
v___x_2311_ = lean_nat_add(v_start_2304_, v___x_2310_);
lean_inc_ref(v_array_2303_);
if (v_isShared_2308_ == 0)
{
lean_ctor_set(v___x_2307_, 1, v___x_2311_);
v___x_2313_ = v___x_2307_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v_array_2303_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v___x_2311_);
lean_ctor_set(v_reuseFailAlloc_2317_, 2, v_stop_2305_);
v___x_2313_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2314_ = lean_array_fget(v_array_2303_, v_start_2304_);
lean_dec(v_start_2304_);
lean_dec_ref(v_array_2303_);
v___x_2315_ = lean_array_push(v_b_2302_, v___x_2314_);
v_a_2301_ = v___x_2313_;
v_b_2302_ = v___x_2315_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0(lean_object* v___y_2319_, lean_object* v_es_2320_, lean_object* v_d_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
if (lean_obj_tag(v___y_2319_) == 1)
{
lean_object* v_val_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v_todo_2333_; lean_object* v_result_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v___x_2370_; lean_object* v___x_2371_; 
v_val_2327_ = lean_ctor_get(v___y_2319_, 0);
lean_inc(v_val_2327_);
lean_dec_ref_known(v___y_2319_, 1);
v___x_2328_ = lean_unsigned_to_nat(1u);
v___x_2329_ = lean_array_get_size(v_es_2320_);
v___x_2330_ = l_Array_toSubarray___redArg(v_es_2320_, v___x_2328_, v___x_2329_);
v___x_2331_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_2332_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_DiscrTree_getMatchN_spec__0___redArg(v___x_2330_, v___x_2331_);
v_todo_2333_ = l_Array_reverse___redArg(v___x_2332_);
v___x_2370_ = lean_box(0);
v___x_2371_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2321_, v___x_2370_);
if (lean_obj_tag(v___x_2371_) == 0)
{
v_result_2335_ = v___x_2331_;
v___y_2336_ = v___y_2322_;
v___y_2337_ = v___y_2323_;
v___y_2338_ = v___y_2324_;
v___y_2339_ = v___y_2325_;
goto v___jp_2334_;
}
else
{
lean_object* v_val_2372_; lean_object* v___x_2373_; 
v_val_2372_ = lean_ctor_get(v___x_2371_, 0);
lean_inc(v_val_2372_);
lean_dec_ref_known(v___x_2371_, 1);
lean_inc_ref(v_todo_2333_);
v___x_2373_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_2333_, v_val_2372_, v___x_2331_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
if (lean_obj_tag(v___x_2373_) == 0)
{
lean_object* v_a_2374_; 
v_a_2374_ = lean_ctor_get(v___x_2373_, 0);
lean_inc(v_a_2374_);
lean_dec_ref_known(v___x_2373_, 1);
v_result_2335_ = v_a_2374_;
v___y_2336_ = v___y_2322_;
v___y_2337_ = v___y_2323_;
v___y_2338_ = v___y_2324_;
v___y_2339_ = v___y_2325_;
goto v___jp_2334_;
}
else
{
lean_dec_ref(v_todo_2333_);
lean_dec(v_val_2327_);
return v___x_2373_;
}
}
v___jp_2334_:
{
uint8_t v___x_2340_; uint8_t v___x_2341_; lean_object* v___x_2342_; 
v___x_2340_ = 0;
v___x_2341_ = 1;
v___x_2342_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_val_2327_, v___x_2341_, v___x_2340_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
if (lean_obj_tag(v___x_2342_) == 0)
{
lean_object* v_a_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2361_; 
v_a_2343_ = lean_ctor_get(v___x_2342_, 0);
v_isSharedCheck_2361_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2361_ == 0)
{
v___x_2345_ = v___x_2342_;
v_isShared_2346_ = v_isSharedCheck_2361_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_a_2343_);
lean_dec(v___x_2342_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2361_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v_fst_2347_; lean_object* v_snd_2348_; lean_object* v___x_2349_; uint8_t v___x_2350_; 
v_fst_2347_ = lean_ctor_get(v_a_2343_, 0);
lean_inc(v_fst_2347_);
v_snd_2348_ = lean_ctor_get(v_a_2343_, 1);
lean_inc(v_snd_2348_);
lean_dec(v_a_2343_);
v___x_2349_ = lean_box(0);
v___x_2350_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_2347_, v___x_2349_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; 
v___x_2351_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2321_, v_fst_2347_);
lean_dec(v_fst_2347_);
if (lean_obj_tag(v___x_2351_) == 0)
{
lean_object* v___x_2353_; 
lean_dec(v_snd_2348_);
lean_dec_ref(v_todo_2333_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 0, v_result_2335_);
v___x_2353_ = v___x_2345_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v_result_2335_);
v___x_2353_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
return v___x_2353_;
}
}
else
{
lean_object* v_val_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; 
lean_del_object(v___x_2345_);
v_val_2355_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_val_2355_);
lean_dec_ref_known(v___x_2351_, 1);
v___x_2356_ = l_Array_append___redArg(v_todo_2333_, v_snd_2348_);
lean_dec(v_snd_2348_);
v___x_2357_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v___x_2356_, v_val_2355_, v_result_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
return v___x_2357_;
}
}
else
{
lean_object* v___x_2359_; 
lean_dec(v_snd_2348_);
lean_dec(v_fst_2347_);
lean_dec_ref(v_todo_2333_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 0, v_result_2335_);
v___x_2359_ = v___x_2345_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v_result_2335_);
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
lean_dec_ref(v_result_2335_);
lean_dec_ref(v_todo_2333_);
v_a_2362_ = lean_ctor_get(v___x_2342_, 0);
v_isSharedCheck_2369_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2364_ = v___x_2342_;
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_a_2362_);
lean_dec(v___x_2342_);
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
}
else
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
lean_dec_ref(v_es_2320_);
lean_dec(v___y_2319_);
v___x_2375_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_2376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2376_, 0, v___x_2375_);
return v___x_2376_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0___boxed(lean_object* v___y_2377_, lean_object* v_es_2378_, lean_object* v_d_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
lean_object* v_res_2385_; 
v_res_2385_ = l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0(v___y_2377_, v_es_2378_, v_d_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_);
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec_ref(v_d_2379_);
return v_res_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg(lean_object* v_d_2386_, lean_object* v_es_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_){
_start:
{
lean_object* v___y_2394_; lean_object* v___y_2412_; lean_object* v___x_2432_; lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2432_ = lean_unsigned_to_nat(0u);
v___x_2433_ = lean_array_get_size(v_es_2387_);
v___x_2434_ = lean_nat_dec_lt(v___x_2432_, v___x_2433_);
if (v___x_2434_ == 0)
{
lean_object* v___x_2435_; 
v___x_2435_ = lean_box(0);
v___y_2412_ = v___x_2435_;
goto v___jp_2411_;
}
else
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = lean_array_fget_borrowed(v_es_2387_, v___x_2432_);
lean_inc(v___x_2436_);
v___x_2437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2436_);
v___y_2412_ = v___x_2437_;
goto v___jp_2411_;
}
v___jp_2393_:
{
if (lean_obj_tag(v___y_2394_) == 0)
{
lean_object* v_a_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2402_; 
v_a_2395_ = lean_ctor_get(v___y_2394_, 0);
v_isSharedCheck_2402_ = !lean_is_exclusive(v___y_2394_);
if (v_isSharedCheck_2402_ == 0)
{
v___x_2397_ = v___y_2394_;
v_isShared_2398_ = v_isSharedCheck_2402_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_a_2395_);
lean_dec(v___y_2394_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2402_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
lean_object* v___x_2400_; 
if (v_isShared_2398_ == 0)
{
v___x_2400_ = v___x_2397_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v_a_2395_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
else
{
lean_object* v_a_2403_; lean_object* v___x_2405_; uint8_t v_isShared_2406_; uint8_t v_isSharedCheck_2410_; 
v_a_2403_ = lean_ctor_get(v___y_2394_, 0);
v_isSharedCheck_2410_ = !lean_is_exclusive(v___y_2394_);
if (v_isSharedCheck_2410_ == 0)
{
v___x_2405_ = v___y_2394_;
v_isShared_2406_ = v_isSharedCheck_2410_;
goto v_resetjp_2404_;
}
else
{
lean_inc(v_a_2403_);
lean_dec(v___y_2394_);
v___x_2405_ = lean_box(0);
v_isShared_2406_ = v_isSharedCheck_2410_;
goto v_resetjp_2404_;
}
v_resetjp_2404_:
{
lean_object* v___x_2408_; 
if (v_isShared_2406_ == 0)
{
v___x_2408_ = v___x_2405_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v_a_2403_);
v___x_2408_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
return v___x_2408_;
}
}
}
}
v___jp_2411_:
{
lean_object* v___x_2413_; uint8_t v_transparency_2414_; uint8_t v___x_2415_; uint8_t v___x_2416_; 
v___x_2413_ = l_Lean_Meta_Context_config(v_a_2388_);
v_transparency_2414_ = lean_ctor_get_uint8(v___x_2413_, 9);
lean_dec_ref(v___x_2413_);
v___x_2415_ = 2;
v___x_2416_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2414_, v___x_2415_);
if (v___x_2416_ == 0)
{
lean_object* v_keyedConfig_2417_; uint8_t v_trackZetaDelta_2418_; lean_object* v_zetaDeltaSet_2419_; lean_object* v_lctx_2420_; lean_object* v_localInstances_2421_; lean_object* v_defEqCtx_x3f_2422_; lean_object* v_synthPendingDepth_2423_; lean_object* v_customCanUnfoldPredicate_x3f_2424_; uint8_t v_univApprox_2425_; uint8_t v_inTypeClassResolution_2426_; uint8_t v_cacheInferType_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; 
v_keyedConfig_2417_ = lean_ctor_get(v_a_2388_, 0);
v_trackZetaDelta_2418_ = lean_ctor_get_uint8(v_a_2388_, sizeof(void*)*7);
v_zetaDeltaSet_2419_ = lean_ctor_get(v_a_2388_, 1);
v_lctx_2420_ = lean_ctor_get(v_a_2388_, 2);
v_localInstances_2421_ = lean_ctor_get(v_a_2388_, 3);
v_defEqCtx_x3f_2422_ = lean_ctor_get(v_a_2388_, 4);
v_synthPendingDepth_2423_ = lean_ctor_get(v_a_2388_, 5);
v_customCanUnfoldPredicate_x3f_2424_ = lean_ctor_get(v_a_2388_, 6);
v_univApprox_2425_ = lean_ctor_get_uint8(v_a_2388_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2426_ = lean_ctor_get_uint8(v_a_2388_, sizeof(void*)*7 + 2);
v_cacheInferType_2427_ = lean_ctor_get_uint8(v_a_2388_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2417_);
v___x_2428_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2415_, v_keyedConfig_2417_);
lean_inc(v_customCanUnfoldPredicate_x3f_2424_);
lean_inc(v_synthPendingDepth_2423_);
lean_inc(v_defEqCtx_x3f_2422_);
lean_inc_ref(v_localInstances_2421_);
lean_inc_ref(v_lctx_2420_);
lean_inc(v_zetaDeltaSet_2419_);
v___x_2429_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2429_, 0, v___x_2428_);
lean_ctor_set(v___x_2429_, 1, v_zetaDeltaSet_2419_);
lean_ctor_set(v___x_2429_, 2, v_lctx_2420_);
lean_ctor_set(v___x_2429_, 3, v_localInstances_2421_);
lean_ctor_set(v___x_2429_, 4, v_defEqCtx_x3f_2422_);
lean_ctor_set(v___x_2429_, 5, v_synthPendingDepth_2423_);
lean_ctor_set(v___x_2429_, 6, v_customCanUnfoldPredicate_x3f_2424_);
lean_ctor_set_uint8(v___x_2429_, sizeof(void*)*7, v_trackZetaDelta_2418_);
lean_ctor_set_uint8(v___x_2429_, sizeof(void*)*7 + 1, v_univApprox_2425_);
lean_ctor_set_uint8(v___x_2429_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2426_);
lean_ctor_set_uint8(v___x_2429_, sizeof(void*)*7 + 3, v_cacheInferType_2427_);
v___x_2430_ = l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0(v___y_2412_, v_es_2387_, v_d_2386_, v___x_2429_, v_a_2389_, v_a_2390_, v_a_2391_);
lean_dec_ref_known(v___x_2429_, 7);
v___y_2394_ = v___x_2430_;
goto v___jp_2393_;
}
else
{
lean_object* v___x_2431_; 
v___x_2431_ = l_Lean_Meta_DiscrTree_getMatchN___redArg___lam__0(v___y_2412_, v_es_2387_, v_d_2386_, v_a_2388_, v_a_2389_, v_a_2390_, v_a_2391_);
v___y_2394_ = v___x_2431_;
goto v___jp_2393_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___redArg___boxed(lean_object* v_d_2438_, lean_object* v_es_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_){
_start:
{
lean_object* v_res_2445_; 
v_res_2445_ = l_Lean_Meta_DiscrTree_getMatchN___redArg(v_d_2438_, v_es_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_);
lean_dec(v_a_2443_);
lean_dec_ref(v_a_2442_);
lean_dec(v_a_2441_);
lean_dec_ref(v_a_2440_);
lean_dec_ref(v_d_2438_);
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN(lean_object* v_00_u03b1_2446_, lean_object* v_d_2447_, lean_object* v_es_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_){
_start:
{
lean_object* v___x_2454_; 
v___x_2454_ = l_Lean_Meta_DiscrTree_getMatchN___redArg(v_d_2447_, v_es_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchN___boxed(lean_object* v_00_u03b1_2455_, lean_object* v_d_2456_, lean_object* v_es_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_){
_start:
{
lean_object* v_res_2463_; 
v_res_2463_ = l_Lean_Meta_DiscrTree_getMatchN(v_00_u03b1_2455_, v_d_2456_, v_es_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_);
lean_dec(v_a_2461_);
lean_dec_ref(v_a_2460_);
lean_dec(v_a_2459_);
lean_dec_ref(v_a_2458_);
lean_dec_ref(v_d_2456_);
return v_res_2463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_DiscrTree_getMatchN_spec__0(lean_object* v_inst_2464_, lean_object* v_R_2465_, lean_object* v_a_2466_, lean_object* v_b_2467_){
_start:
{
lean_object* v___x_2468_; 
v___x_2468_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_DiscrTree_getMatchN_spec__0___redArg(v_a_2466_, v_b_2467_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(lean_object* v_d_2469_, lean_object* v_k_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_){
_start:
{
lean_object* v_k_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; 
switch(lean_obj_tag(v_k_2470_))
{
case 4:
{
lean_object* v_a_2498_; lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2510_; 
v_a_2498_ = lean_ctor_get(v_k_2470_, 0);
v_a_2499_ = lean_ctor_get(v_k_2470_, 1);
v_isSharedCheck_2510_ = !lean_is_exclusive(v_k_2470_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2501_ = v_k_2470_;
v_isShared_2502_ = v_isSharedCheck_2510_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_inc(v_a_2498_);
lean_dec(v_k_2470_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2510_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v_zero_2503_; uint8_t v_isZero_2504_; 
v_zero_2503_ = lean_unsigned_to_nat(0u);
v_isZero_2504_ = lean_nat_dec_eq(v_a_2499_, v_zero_2503_);
if (v_isZero_2504_ == 0)
{
lean_object* v_one_2505_; lean_object* v_n_2506_; lean_object* v___x_2508_; 
v_one_2505_ = lean_unsigned_to_nat(1u);
v_n_2506_ = lean_nat_sub(v_a_2499_, v_one_2505_);
lean_dec(v_a_2499_);
if (v_isShared_2502_ == 0)
{
lean_ctor_set(v___x_2501_, 1, v_n_2506_);
v___x_2508_ = v___x_2501_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_a_2498_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v_n_2506_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
v_k_2481_ = v___x_2508_;
v___y_2482_ = v_a_2471_;
v___y_2483_ = v_a_2472_;
v___y_2484_ = v_a_2473_;
v___y_2485_ = v_a_2474_;
goto v___jp_2480_;
}
}
else
{
lean_del_object(v___x_2501_);
lean_dec(v_a_2499_);
lean_dec(v_a_2498_);
goto v___jp_2476_;
}
}
}
case 3:
{
lean_object* v_a_2511_; lean_object* v_a_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2523_; 
v_a_2511_ = lean_ctor_get(v_k_2470_, 0);
v_a_2512_ = lean_ctor_get(v_k_2470_, 1);
v_isSharedCheck_2523_ = !lean_is_exclusive(v_k_2470_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2514_ = v_k_2470_;
v_isShared_2515_ = v_isSharedCheck_2523_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_a_2512_);
lean_inc(v_a_2511_);
lean_dec(v_k_2470_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2523_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v_zero_2516_; uint8_t v_isZero_2517_; 
v_zero_2516_ = lean_unsigned_to_nat(0u);
v_isZero_2517_ = lean_nat_dec_eq(v_a_2512_, v_zero_2516_);
if (v_isZero_2517_ == 0)
{
lean_object* v_one_2518_; lean_object* v_n_2519_; lean_object* v___x_2521_; 
v_one_2518_ = lean_unsigned_to_nat(1u);
v_n_2519_ = lean_nat_sub(v_a_2512_, v_one_2518_);
lean_dec(v_a_2512_);
if (v_isShared_2515_ == 0)
{
lean_ctor_set(v___x_2514_, 1, v_n_2519_);
v___x_2521_ = v___x_2514_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_a_2511_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v_n_2519_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
v_k_2481_ = v___x_2521_;
v___y_2482_ = v_a_2471_;
v___y_2483_ = v_a_2472_;
v___y_2484_ = v_a_2473_;
v___y_2485_ = v_a_2474_;
goto v___jp_2480_;
}
}
else
{
lean_del_object(v___x_2514_);
lean_dec(v_a_2512_);
lean_dec(v_a_2511_);
goto v___jp_2476_;
}
}
}
case 6:
{
lean_object* v_a_2524_; lean_object* v_a_2525_; lean_object* v_a_2526_; lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2537_; 
v_a_2524_ = lean_ctor_get(v_k_2470_, 0);
v_a_2525_ = lean_ctor_get(v_k_2470_, 1);
v_a_2526_ = lean_ctor_get(v_k_2470_, 2);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_k_2470_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2528_ = v_k_2470_;
v_isShared_2529_ = v_isSharedCheck_2537_;
goto v_resetjp_2527_;
}
else
{
lean_inc(v_a_2526_);
lean_inc(v_a_2525_);
lean_inc(v_a_2524_);
lean_dec(v_k_2470_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2537_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v_zero_2530_; uint8_t v_isZero_2531_; 
v_zero_2530_ = lean_unsigned_to_nat(0u);
v_isZero_2531_ = lean_nat_dec_eq(v_a_2526_, v_zero_2530_);
if (v_isZero_2531_ == 0)
{
lean_object* v_one_2532_; lean_object* v_n_2533_; lean_object* v___x_2535_; 
v_one_2532_ = lean_unsigned_to_nat(1u);
v_n_2533_ = lean_nat_sub(v_a_2526_, v_one_2532_);
lean_dec(v_a_2526_);
if (v_isShared_2529_ == 0)
{
lean_ctor_set(v___x_2528_, 2, v_n_2533_);
v___x_2535_ = v___x_2528_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_a_2524_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v_a_2525_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v_n_2533_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
v_k_2481_ = v___x_2535_;
v___y_2482_ = v_a_2471_;
v___y_2483_ = v_a_2472_;
v___y_2484_ = v_a_2473_;
v___y_2485_ = v_a_2474_;
goto v___jp_2480_;
}
}
else
{
lean_del_object(v___x_2528_);
lean_dec(v_a_2526_);
lean_dec(v_a_2525_);
lean_dec(v_a_2524_);
goto v___jp_2476_;
}
}
}
default: 
{
lean_dec(v_k_2470_);
goto v___jp_2476_;
}
}
v___jp_2476_:
{
uint8_t v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2477_ = 0;
v___x_2478_ = lean_box(v___x_2477_);
v___x_2479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2478_);
return v___x_2479_;
}
v___jp_2480_:
{
lean_object* v___x_2486_; 
v___x_2486_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2469_, v_k_2481_);
if (lean_obj_tag(v___x_2486_) == 0)
{
v_k_2470_ = v_k_2481_;
v_a_2471_ = v___y_2482_;
v_a_2472_ = v___y_2483_;
v_a_2473_ = v___y_2484_;
v_a_2474_ = v___y_2485_;
goto _start;
}
else
{
lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2496_; 
lean_dec(v_k_2481_);
v_isSharedCheck_2496_ = !lean_is_exclusive(v___x_2486_);
if (v_isSharedCheck_2496_ == 0)
{
lean_object* v_unused_2497_; 
v_unused_2497_ = lean_ctor_get(v___x_2486_, 0);
lean_dec(v_unused_2497_);
v___x_2489_ = v___x_2486_;
v_isShared_2490_ = v_isSharedCheck_2496_;
goto v_resetjp_2488_;
}
else
{
lean_dec(v___x_2486_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2496_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
uint8_t v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2494_; 
v___x_2491_ = 1;
v___x_2492_ = lean_box(v___x_2491_);
if (v_isShared_2490_ == 0)
{
lean_ctor_set_tag(v___x_2489_, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2492_);
v___x_2494_ = v___x_2489_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v___x_2492_);
v___x_2494_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
return v___x_2494_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object* v_d_2538_, lean_object* v_k_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_){
_start:
{
lean_object* v_res_2545_; 
v_res_2545_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2538_, v_k_2539_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_);
lean_dec(v_a_2543_);
lean_dec_ref(v_a_2542_);
lean_dec(v_a_2541_);
lean_dec_ref(v_a_2540_);
lean_dec_ref(v_d_2538_);
return v_res_2545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(lean_object* v_00_u03b1_2546_, lean_object* v_d_2547_, lean_object* v_k_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
lean_object* v___x_2554_; 
v___x_2554_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2547_, v_k_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_);
return v___x_2554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___boxed(lean_object* v_00_u03b1_2555_, lean_object* v_d_2556_, lean_object* v_k_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(v_00_u03b1_2555_, v_d_2556_, v_k_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_);
lean_dec(v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec(v_a_2559_);
lean_dec_ref(v_a_2558_);
lean_dec_ref(v_d_2556_);
return v_res_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(lean_object* v_numExtra_2564_, size_t v_sz_2565_, size_t v_i_2566_, lean_object* v_bs_2567_){
_start:
{
uint8_t v___x_2568_; 
v___x_2568_ = lean_usize_dec_lt(v_i_2566_, v_sz_2565_);
if (v___x_2568_ == 0)
{
lean_dec(v_numExtra_2564_);
return v_bs_2567_;
}
else
{
lean_object* v_v_2569_; lean_object* v___x_2570_; lean_object* v_bs_x27_2571_; lean_object* v___x_2572_; size_t v___x_2573_; size_t v___x_2574_; lean_object* v___x_2575_; 
v_v_2569_ = lean_array_uget(v_bs_2567_, v_i_2566_);
v___x_2570_ = lean_unsigned_to_nat(0u);
v_bs_x27_2571_ = lean_array_uset(v_bs_2567_, v_i_2566_, v___x_2570_);
lean_inc(v_numExtra_2564_);
v___x_2572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2572_, 0, v_v_2569_);
lean_ctor_set(v___x_2572_, 1, v_numExtra_2564_);
v___x_2573_ = ((size_t)1ULL);
v___x_2574_ = lean_usize_add(v_i_2566_, v___x_2573_);
v___x_2575_ = lean_array_uset(v_bs_x27_2571_, v_i_2566_, v___x_2572_);
v_i_2566_ = v___x_2574_;
v_bs_2567_ = v___x_2575_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object* v_numExtra_2577_, lean_object* v_sz_2578_, lean_object* v_i_2579_, lean_object* v_bs_2580_){
_start:
{
size_t v_sz_boxed_2581_; size_t v_i_boxed_2582_; lean_object* v_res_2583_; 
v_sz_boxed_2581_ = lean_unbox_usize(v_sz_2578_);
lean_dec(v_sz_2578_);
v_i_boxed_2582_ = lean_unbox_usize(v_i_2579_);
lean_dec(v_i_2579_);
v_res_2583_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2577_, v_sz_boxed_2581_, v_i_boxed_2582_, v_bs_2580_);
return v_res_2583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(lean_object* v_d_2584_, lean_object* v_e_2585_, lean_object* v_numExtra_2586_, lean_object* v_result_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_){
_start:
{
lean_object* v___x_2593_; 
lean_inc_ref(v_e_2585_);
v___x_2593_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2584_, v_e_2585_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_);
if (lean_obj_tag(v___x_2593_) == 0)
{
lean_object* v_a_2594_; lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2611_; 
v_a_2594_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2611_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2611_ == 0)
{
v___x_2596_ = v___x_2593_;
v_isShared_2597_ = v_isSharedCheck_2611_;
goto v_resetjp_2595_;
}
else
{
lean_inc(v_a_2594_);
lean_dec(v___x_2593_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2611_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v_snd_2598_; size_t v_sz_2599_; size_t v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; uint8_t v___x_2603_; 
v_snd_2598_ = lean_ctor_get(v_a_2594_, 1);
lean_inc(v_snd_2598_);
lean_dec(v_a_2594_);
v_sz_2599_ = lean_array_size(v_snd_2598_);
v___x_2600_ = ((size_t)0ULL);
lean_inc(v_numExtra_2586_);
v___x_2601_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2586_, v_sz_2599_, v___x_2600_, v_snd_2598_);
v___x_2602_ = l_Array_append___redArg(v_result_2587_, v___x_2601_);
lean_dec_ref(v___x_2601_);
v___x_2603_ = l_Lean_Expr_isApp(v_e_2585_);
if (v___x_2603_ == 0)
{
lean_object* v___x_2605_; 
lean_dec(v_numExtra_2586_);
lean_dec_ref(v_e_2585_);
if (v_isShared_2597_ == 0)
{
lean_ctor_set(v___x_2596_, 0, v___x_2602_);
v___x_2605_ = v___x_2596_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v___x_2602_);
v___x_2605_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
return v___x_2605_;
}
}
else
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
lean_del_object(v___x_2596_);
v___x_2607_ = l_Lean_Expr_appFn_x21(v_e_2585_);
lean_dec_ref(v_e_2585_);
v___x_2608_ = lean_unsigned_to_nat(1u);
v___x_2609_ = lean_nat_add(v_numExtra_2586_, v___x_2608_);
lean_dec(v_numExtra_2586_);
v_e_2585_ = v___x_2607_;
v_numExtra_2586_ = v___x_2609_;
v_result_2587_ = v___x_2602_;
goto _start;
}
}
}
else
{
lean_object* v_a_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2619_; 
lean_dec_ref(v_result_2587_);
lean_dec(v_numExtra_2586_);
lean_dec_ref(v_e_2585_);
v_a_2612_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2619_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2619_ == 0)
{
v___x_2614_ = v___x_2593_;
v_isShared_2615_ = v_isSharedCheck_2619_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_a_2612_);
lean_dec(v___x_2593_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2619_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
lean_object* v___x_2617_; 
if (v_isShared_2615_ == 0)
{
v___x_2617_ = v___x_2614_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_a_2612_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg___boxed(lean_object* v_d_2620_, lean_object* v_e_2621_, lean_object* v_numExtra_2622_, lean_object* v_result_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_){
_start:
{
lean_object* v_res_2629_; 
v_res_2629_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2620_, v_e_2621_, v_numExtra_2622_, v_result_2623_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
lean_dec(v_a_2627_);
lean_dec_ref(v_a_2626_);
lean_dec(v_a_2625_);
lean_dec_ref(v_a_2624_);
lean_dec_ref(v_d_2620_);
return v_res_2629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(lean_object* v_00_u03b1_2630_, lean_object* v_d_2631_, lean_object* v_e_2632_, lean_object* v_numExtra_2633_, lean_object* v_result_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_){
_start:
{
lean_object* v___x_2640_; 
v___x_2640_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2631_, v_e_2632_, v_numExtra_2633_, v_result_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___boxed(lean_object* v_00_u03b1_2641_, lean_object* v_d_2642_, lean_object* v_e_2643_, lean_object* v_numExtra_2644_, lean_object* v_result_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_){
_start:
{
lean_object* v_res_2651_; 
v_res_2651_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(v_00_u03b1_2641_, v_d_2642_, v_e_2643_, v_numExtra_2644_, v_result_2645_, v_a_2646_, v_a_2647_, v_a_2648_, v_a_2649_);
lean_dec(v_a_2649_);
lean_dec_ref(v_a_2648_);
lean_dec(v_a_2647_);
lean_dec_ref(v_a_2646_);
lean_dec_ref(v_d_2642_);
return v_res_2651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(lean_object* v_00_u03b1_2652_, lean_object* v_numExtra_2653_, size_t v_sz_2654_, size_t v_i_2655_, lean_object* v_bs_2656_){
_start:
{
lean_object* v___x_2657_; 
v___x_2657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2653_, v_sz_2654_, v_i_2655_, v_bs_2656_);
return v___x_2657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___boxed(lean_object* v_00_u03b1_2658_, lean_object* v_numExtra_2659_, lean_object* v_sz_2660_, lean_object* v_i_2661_, lean_object* v_bs_2662_){
_start:
{
size_t v_sz_boxed_2663_; size_t v_i_boxed_2664_; lean_object* v_res_2665_; 
v_sz_boxed_2663_ = lean_unbox_usize(v_sz_2660_);
lean_dec(v_sz_2660_);
v_i_boxed_2664_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
v_res_2665_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(v_00_u03b1_2658_, v_numExtra_2659_, v_sz_boxed_2663_, v_i_boxed_2664_, v_bs_2662_);
return v_res_2665_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(lean_object* v_x_2666_){
_start:
{
uint8_t v___x_2667_; 
v___x_2667_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2666_);
return v___x_2667_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg___boxed(lean_object* v_x_2668_){
_start:
{
uint8_t v_res_2669_; lean_object* v_r_2670_; 
v_res_2669_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(v_x_2668_);
lean_dec_ref(v_x_2668_);
v_r_2670_ = lean_box(v_res_2669_);
return v_r_2670_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(lean_object* v_00_u03b2_2671_, lean_object* v_x_2672_){
_start:
{
uint8_t v___x_2673_; 
v___x_2673_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2672_);
return v___x_2673_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___boxed(lean_object* v_00_u03b2_2674_, lean_object* v_x_2675_){
_start:
{
uint8_t v_res_2676_; lean_object* v_r_2677_; 
v_res_2676_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(v_00_u03b2_2674_, v_x_2675_);
lean_dec_ref(v_x_2675_);
v_r_2677_ = lean_box(v_res_2676_);
return v_r_2677_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(size_t v_sz_2678_, size_t v_i_2679_, lean_object* v_bs_2680_){
_start:
{
uint8_t v___x_2681_; 
v___x_2681_ = lean_usize_dec_lt(v_i_2679_, v_sz_2678_);
if (v___x_2681_ == 0)
{
return v_bs_2680_;
}
else
{
lean_object* v_v_2682_; lean_object* v___x_2683_; lean_object* v_bs_x27_2684_; lean_object* v___x_2685_; size_t v___x_2686_; size_t v___x_2687_; lean_object* v___x_2688_; 
v_v_2682_ = lean_array_uget(v_bs_2680_, v_i_2679_);
v___x_2683_ = lean_unsigned_to_nat(0u);
v_bs_x27_2684_ = lean_array_uset(v_bs_2680_, v_i_2679_, v___x_2683_);
v___x_2685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2685_, 0, v_v_2682_);
lean_ctor_set(v___x_2685_, 1, v___x_2683_);
v___x_2686_ = ((size_t)1ULL);
v___x_2687_ = lean_usize_add(v_i_2679_, v___x_2686_);
v___x_2688_ = lean_array_uset(v_bs_x27_2684_, v_i_2679_, v___x_2685_);
v_i_2679_ = v___x_2687_;
v_bs_2680_ = v___x_2688_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg___boxed(lean_object* v_sz_2690_, lean_object* v_i_2691_, lean_object* v_bs_2692_){
_start:
{
size_t v_sz_boxed_2693_; size_t v_i_boxed_2694_; lean_object* v_res_2695_; 
v_sz_boxed_2693_ = lean_unbox_usize(v_sz_2690_);
lean_dec(v_sz_2690_);
v_i_boxed_2694_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
v_res_2695_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_boxed_2693_, v_i_boxed_2694_, v_bs_2692_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object* v_d_2698_, lean_object* v_e_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_, lean_object* v_a_2703_){
_start:
{
uint8_t v___x_2705_; 
v___x_2705_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_d_2698_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; 
lean_inc_ref(v_e_2699_);
v___x_2706_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2698_, v_e_2699_, v_a_2700_, v_a_2701_, v_a_2702_, v_a_2703_);
if (lean_obj_tag(v___x_2706_) == 0)
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2741_; 
v_a_2707_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2709_ = v___x_2706_;
v_isShared_2710_ = v_isSharedCheck_2741_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2706_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2741_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v_fst_2711_; lean_object* v_snd_2712_; size_t v_sz_2713_; size_t v___x_2714_; lean_object* v___x_2715_; uint8_t v___x_2716_; 
v_fst_2711_ = lean_ctor_get(v_a_2707_, 0);
lean_inc(v_fst_2711_);
v_snd_2712_ = lean_ctor_get(v_a_2707_, 1);
lean_inc(v_snd_2712_);
lean_dec(v_a_2707_);
v_sz_2713_ = lean_array_size(v_snd_2712_);
v___x_2714_ = ((size_t)0ULL);
v___x_2715_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_2713_, v___x_2714_, v_snd_2712_);
v___x_2716_ = l_Lean_Expr_isApp(v_e_2699_);
if (v___x_2716_ == 0)
{
lean_object* v___x_2718_; 
lean_dec(v_fst_2711_);
lean_dec_ref(v_e_2699_);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 0, v___x_2715_);
v___x_2718_ = v___x_2709_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v___x_2715_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
else
{
lean_object* v___x_2720_; 
lean_del_object(v___x_2709_);
v___x_2720_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2698_, v_fst_2711_, v_a_2700_, v_a_2701_, v_a_2702_, v_a_2703_);
if (lean_obj_tag(v___x_2720_) == 0)
{
lean_object* v_a_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2732_; 
v_a_2721_ = lean_ctor_get(v___x_2720_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2723_ = v___x_2720_;
v_isShared_2724_ = v_isSharedCheck_2732_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_a_2721_);
lean_dec(v___x_2720_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2732_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
uint8_t v___x_2725_; 
v___x_2725_ = lean_unbox(v_a_2721_);
lean_dec(v_a_2721_);
if (v___x_2725_ == 0)
{
lean_object* v___x_2727_; 
lean_dec_ref(v_e_2699_);
if (v_isShared_2724_ == 0)
{
lean_ctor_set(v___x_2723_, 0, v___x_2715_);
v___x_2727_ = v___x_2723_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v___x_2715_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
return v___x_2727_;
}
}
else
{
lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
lean_del_object(v___x_2723_);
v___x_2729_ = l_Lean_Expr_appFn_x21(v_e_2699_);
lean_dec_ref(v_e_2699_);
v___x_2730_ = lean_unsigned_to_nat(1u);
v___x_2731_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2698_, v___x_2729_, v___x_2730_, v___x_2715_, v_a_2700_, v_a_2701_, v_a_2702_, v_a_2703_);
return v___x_2731_;
}
}
}
else
{
lean_object* v_a_2733_; lean_object* v___x_2735_; uint8_t v_isShared_2736_; uint8_t v_isSharedCheck_2740_; 
lean_dec_ref(v___x_2715_);
lean_dec_ref(v_e_2699_);
v_a_2733_ = lean_ctor_get(v___x_2720_, 0);
v_isSharedCheck_2740_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2735_ = v___x_2720_;
v_isShared_2736_ = v_isSharedCheck_2740_;
goto v_resetjp_2734_;
}
else
{
lean_inc(v_a_2733_);
lean_dec(v___x_2720_);
v___x_2735_ = lean_box(0);
v_isShared_2736_ = v_isSharedCheck_2740_;
goto v_resetjp_2734_;
}
v_resetjp_2734_:
{
lean_object* v___x_2738_; 
if (v_isShared_2736_ == 0)
{
v___x_2738_ = v___x_2735_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v_a_2733_);
v___x_2738_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
return v___x_2738_;
}
}
}
}
}
}
else
{
lean_object* v_a_2742_; lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2749_; 
lean_dec_ref(v_e_2699_);
v_a_2742_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2744_ = v___x_2706_;
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
else
{
lean_inc(v_a_2742_);
lean_dec(v___x_2706_);
v___x_2744_ = lean_box(0);
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
v_resetjp_2743_:
{
lean_object* v___x_2747_; 
if (v_isShared_2745_ == 0)
{
v___x_2747_ = v___x_2744_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v_a_2742_);
v___x_2747_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
return v___x_2747_;
}
}
}
}
else
{
lean_object* v___x_2750_; lean_object* v___x_2751_; 
lean_dec_ref(v_e_2699_);
v___x_2750_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___closed__0));
v___x_2751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2750_);
return v___x_2751_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object* v_d_2752_, lean_object* v_e_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_){
_start:
{
lean_object* v_res_2759_; 
v_res_2759_ = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2752_, v_e_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_);
lean_dec(v_a_2757_);
lean_dec_ref(v_a_2756_);
lean_dec(v_a_2755_);
lean_dec_ref(v_a_2754_);
lean_dec_ref(v_d_2752_);
return v_res_2759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object* v_00_u03b1_2760_, lean_object* v_d_2761_, lean_object* v_e_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_){
_start:
{
lean_object* v___x_2768_; 
v___x_2768_ = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2761_, v_e_2762_, v_a_2763_, v_a_2764_, v_a_2765_, v_a_2766_);
return v___x_2768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object* v_00_u03b1_2769_, lean_object* v_d_2770_, lean_object* v_e_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Lean_Meta_DiscrTree_getMatchWithExtra(v_00_u03b1_2769_, v_d_2770_, v_e_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
lean_dec_ref(v_d_2770_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(lean_object* v_00_u03b1_2778_, size_t v_sz_2779_, size_t v_i_2780_, lean_object* v_bs_2781_){
_start:
{
lean_object* v___x_2782_; 
v___x_2782_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_2779_, v_i_2780_, v_bs_2781_);
return v___x_2782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___boxed(lean_object* v_00_u03b1_2783_, lean_object* v_sz_2784_, lean_object* v_i_2785_, lean_object* v_bs_2786_){
_start:
{
size_t v_sz_boxed_2787_; size_t v_i_boxed_2788_; lean_object* v_res_2789_; 
v_sz_boxed_2787_ = lean_unbox_usize(v_sz_2784_);
lean_dec(v_sz_2784_);
v_i_boxed_2788_ = lean_unbox_usize(v_i_2785_);
lean_dec(v_i_2785_);
v_res_2789_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(v_00_u03b1_2783_, v_sz_boxed_2787_, v_i_boxed_2788_, v_bs_2786_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object* v_e_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_){
_start:
{
uint8_t v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = 1;
v___x_2797_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_2790_, v___x_2796_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_);
if (lean_obj_tag(v___x_2797_) == 0)
{
lean_object* v_a_2798_; lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2821_; 
v_a_2798_ = lean_ctor_get(v___x_2797_, 0);
v_isSharedCheck_2821_ = !lean_is_exclusive(v___x_2797_);
if (v_isSharedCheck_2821_ == 0)
{
v___x_2800_ = v___x_2797_;
v_isShared_2801_ = v_isSharedCheck_2821_;
goto v_resetjp_2799_;
}
else
{
lean_inc(v_a_2798_);
lean_dec(v___x_2797_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2821_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2802_; lean_object* v___y_2804_; lean_object* v___x_2809_; 
v___x_2802_ = l_Lean_Expr_getAppNumArgs(v_a_2798_);
v___x_2809_ = l_Lean_Expr_getAppFn(v_a_2798_);
lean_dec(v_a_2798_);
switch(lean_obj_tag(v___x_2809_))
{
case 9:
{
lean_object* v_a_2810_; lean_object* v___x_2811_; 
v_a_2810_ = lean_ctor_get(v___x_2809_, 0);
lean_inc_ref(v_a_2810_);
lean_dec_ref_known(v___x_2809_, 1);
v___x_2811_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2811_, 0, v_a_2810_);
v___y_2804_ = v___x_2811_;
goto v___jp_2803_;
}
case 1:
{
lean_object* v_fvarId_2812_; lean_object* v___x_2813_; 
v_fvarId_2812_ = lean_ctor_get(v___x_2809_, 0);
lean_inc(v_fvarId_2812_);
lean_dec_ref_known(v___x_2809_, 1);
lean_inc(v___x_2802_);
v___x_2813_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2813_, 0, v_fvarId_2812_);
lean_ctor_set(v___x_2813_, 1, v___x_2802_);
v___y_2804_ = v___x_2813_;
goto v___jp_2803_;
}
case 11:
{
lean_object* v_typeName_2814_; lean_object* v_idx_2815_; lean_object* v___x_2816_; 
v_typeName_2814_ = lean_ctor_get(v___x_2809_, 0);
lean_inc(v_typeName_2814_);
v_idx_2815_ = lean_ctor_get(v___x_2809_, 1);
lean_inc(v_idx_2815_);
lean_dec_ref_known(v___x_2809_, 3);
lean_inc(v___x_2802_);
v___x_2816_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2816_, 0, v_typeName_2814_);
lean_ctor_set(v___x_2816_, 1, v_idx_2815_);
lean_ctor_set(v___x_2816_, 2, v___x_2802_);
v___y_2804_ = v___x_2816_;
goto v___jp_2803_;
}
case 7:
{
lean_object* v___x_2817_; 
lean_dec_ref_known(v___x_2809_, 3);
v___x_2817_ = lean_box(5);
v___y_2804_ = v___x_2817_;
goto v___jp_2803_;
}
case 4:
{
lean_object* v_declName_2818_; lean_object* v___x_2819_; 
v_declName_2818_ = lean_ctor_get(v___x_2809_, 0);
lean_inc(v_declName_2818_);
lean_dec_ref_known(v___x_2809_, 2);
lean_inc(v___x_2802_);
v___x_2819_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2819_, 0, v_declName_2818_);
lean_ctor_set(v___x_2819_, 1, v___x_2802_);
v___y_2804_ = v___x_2819_;
goto v___jp_2803_;
}
default: 
{
lean_object* v___x_2820_; 
lean_dec_ref(v___x_2809_);
v___x_2820_ = lean_box(1);
v___y_2804_ = v___x_2820_;
goto v___jp_2803_;
}
}
v___jp_2803_:
{
lean_object* v___x_2805_; lean_object* v___x_2807_; 
v___x_2805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2805_, 0, v___y_2804_);
lean_ctor_set(v___x_2805_, 1, v___x_2802_);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 0, v___x_2805_);
v___x_2807_ = v___x_2800_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2808_; 
v_reuseFailAlloc_2808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2808_, 0, v___x_2805_);
v___x_2807_ = v_reuseFailAlloc_2808_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
return v___x_2807_;
}
}
}
}
else
{
lean_object* v_a_2822_; lean_object* v___x_2824_; uint8_t v_isShared_2825_; uint8_t v_isSharedCheck_2829_; 
v_a_2822_ = lean_ctor_get(v___x_2797_, 0);
v_isSharedCheck_2829_ = !lean_is_exclusive(v___x_2797_);
if (v_isSharedCheck_2829_ == 0)
{
v___x_2824_ = v___x_2797_;
v_isShared_2825_ = v_isSharedCheck_2829_;
goto v_resetjp_2823_;
}
else
{
lean_inc(v_a_2822_);
lean_dec(v___x_2797_);
v___x_2824_ = lean_box(0);
v_isShared_2825_ = v_isSharedCheck_2829_;
goto v_resetjp_2823_;
}
v_resetjp_2823_:
{
lean_object* v___x_2827_; 
if (v_isShared_2825_ == 0)
{
v___x_2827_ = v___x_2824_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v_a_2822_);
v___x_2827_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
return v___x_2827_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed(lean_object* v_e_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_){
_start:
{
lean_object* v_res_2836_; 
v_res_2836_ = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_);
lean_dec(v_a_2834_);
lean_dec_ref(v_a_2833_);
lean_dec(v_a_2832_);
lean_dec_ref(v_a_2831_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(lean_object* v___x_2837_, lean_object* v_k_2838_, lean_object* v_range_2839_, lean_object* v_b_2840_, lean_object* v_i_2841_){
_start:
{
lean_object* v_stop_2842_; lean_object* v_step_2843_; uint8_t v___x_2844_; 
v_stop_2842_ = lean_ctor_get(v_range_2839_, 1);
v_step_2843_ = lean_ctor_get(v_range_2839_, 2);
v___x_2844_ = lean_nat_dec_lt(v_i_2841_, v_stop_2842_);
if (v___x_2844_ == 0)
{
lean_dec(v_i_2841_);
return v_b_2840_;
}
else
{
lean_object* v___x_2845_; lean_object* v_fst_2846_; lean_object* v_snd_2847_; lean_object* v_fst_2848_; lean_object* v_snd_2849_; lean_object* v___x_2851_; uint8_t v_isShared_2852_; uint8_t v_isSharedCheck_2869_; 
v___x_2845_ = lean_array_fget_borrowed(v___x_2837_, v_i_2841_);
v_fst_2846_ = lean_ctor_get(v___x_2845_, 0);
v_snd_2847_ = lean_ctor_get(v___x_2845_, 1);
v_fst_2848_ = lean_ctor_get(v_b_2840_, 0);
v_snd_2849_ = lean_ctor_get(v_b_2840_, 1);
v_isSharedCheck_2869_ = !lean_is_exclusive(v_b_2840_);
if (v_isSharedCheck_2869_ == 0)
{
v___x_2851_ = v_b_2840_;
v_isShared_2852_ = v_isSharedCheck_2869_;
goto v_resetjp_2850_;
}
else
{
lean_inc(v_snd_2849_);
lean_inc(v_fst_2848_);
lean_dec(v_b_2840_);
v___x_2851_ = lean_box(0);
v_isShared_2852_ = v_isSharedCheck_2869_;
goto v_resetjp_2850_;
}
v_resetjp_2850_:
{
uint8_t v___x_2853_; 
v___x_2853_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2838_, v_fst_2846_);
if (v___x_2853_ == 0)
{
lean_object* v___x_2854_; lean_object* v_i_2855_; uint8_t v___x_2856_; 
lean_dec(v_fst_2848_);
v___x_2854_ = lean_unsigned_to_nat(1u);
v_i_2855_ = lean_nat_add(v_i_2841_, v___x_2854_);
v___x_2856_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2838_, v_fst_2846_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; lean_object* v___x_2859_; 
lean_inc(v_snd_2847_);
v___x_2857_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2847_, v_snd_2849_);
if (v_isShared_2852_ == 0)
{
lean_ctor_set(v___x_2851_, 1, v___x_2857_);
lean_ctor_set(v___x_2851_, 0, v_i_2855_);
v___x_2859_ = v___x_2851_;
goto v_reusejp_2858_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_i_2855_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v___x_2857_);
v___x_2859_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2858_;
}
v_reusejp_2858_:
{
lean_object* v___x_2860_; 
v___x_2860_ = lean_nat_add(v_i_2841_, v_step_2843_);
lean_dec(v_i_2841_);
v_b_2840_ = v___x_2859_;
v_i_2841_ = v___x_2860_;
goto _start;
}
}
else
{
lean_object* v___x_2864_; 
lean_dec(v_i_2841_);
if (v_isShared_2852_ == 0)
{
lean_ctor_set(v___x_2851_, 0, v_i_2855_);
v___x_2864_ = v___x_2851_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v_i_2855_);
lean_ctor_set(v_reuseFailAlloc_2865_, 1, v_snd_2849_);
v___x_2864_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
return v___x_2864_;
}
}
}
else
{
lean_object* v___x_2867_; 
lean_dec(v_i_2841_);
if (v_isShared_2852_ == 0)
{
v___x_2867_ = v___x_2851_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v_fst_2848_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_snd_2849_);
v___x_2867_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
return v___x_2867_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(lean_object* v_cs_2870_, lean_object* v_init_2871_, lean_object* v_x_2872_){
_start:
{
if (lean_obj_tag(v_x_2872_) == 0)
{
lean_object* v_k_2873_; lean_object* v_v_2874_; lean_object* v_l_2875_; lean_object* v_r_2876_; lean_object* v___x_2877_; lean_object* v_fst_2878_; lean_object* v_base_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v_fst_2884_; lean_object* v_snd_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2894_; 
v_k_2873_ = lean_ctor_get(v_x_2872_, 1);
lean_inc(v_k_2873_);
v_v_2874_ = lean_ctor_get(v_x_2872_, 2);
lean_inc(v_v_2874_);
v_l_2875_ = lean_ctor_get(v_x_2872_, 3);
lean_inc(v_l_2875_);
v_r_2876_ = lean_ctor_get(v_x_2872_, 4);
lean_inc(v_r_2876_);
lean_dec_ref_known(v_x_2872_, 5);
v___x_2877_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2870_, v_init_2871_, v_l_2875_);
v_fst_2878_ = lean_ctor_get(v___x_2877_, 0);
lean_inc_n(v_fst_2878_, 2);
v_base_2879_ = lean_ctor_get(v_cs_2870_, 0);
v___x_2880_ = lean_array_get_size(v_base_2879_);
v___x_2881_ = lean_unsigned_to_nat(1u);
v___x_2882_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2882_, 0, v_fst_2878_);
lean_ctor_set(v___x_2882_, 1, v___x_2880_);
lean_ctor_set(v___x_2882_, 2, v___x_2881_);
v___x_2883_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v_base_2879_, v_k_2873_, v___x_2882_, v___x_2877_, v_fst_2878_);
lean_dec_ref_known(v___x_2882_, 3);
lean_dec(v_k_2873_);
v_fst_2884_ = lean_ctor_get(v___x_2883_, 0);
v_snd_2885_ = lean_ctor_get(v___x_2883_, 1);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2883_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2887_ = v___x_2883_;
v_isShared_2888_ = v_isSharedCheck_2894_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_snd_2885_);
lean_inc(v_fst_2884_);
lean_dec(v___x_2883_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2894_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v___x_2889_; lean_object* v___x_2891_; 
v___x_2889_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_v_2874_, v_snd_2885_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 1, v___x_2889_);
v___x_2891_ = v___x_2887_;
goto v_reusejp_2890_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v_fst_2884_);
lean_ctor_set(v_reuseFailAlloc_2893_, 1, v___x_2889_);
v___x_2891_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2890_;
}
v_reusejp_2890_:
{
v_init_2871_ = v___x_2891_;
v_x_2872_ = v_r_2876_;
goto _start;
}
}
}
else
{
return v_init_2871_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(lean_object* v_init_2895_, lean_object* v_cs_2896_){
_start:
{
lean_object* v_base_2897_; lean_object* v_updates_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v_fst_2902_; lean_object* v_snd_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; 
v_base_2897_ = lean_ctor_get(v_cs_2896_, 0);
lean_inc_ref(v_base_2897_);
v_updates_2898_ = lean_ctor_get(v_cs_2896_, 1);
lean_inc(v_updates_2898_);
v___x_2899_ = lean_unsigned_to_nat(0u);
v___x_2900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
lean_ctor_set(v___x_2900_, 1, v_init_2895_);
v___x_2901_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2896_, v___x_2900_, v_updates_2898_);
lean_dec_ref(v_cs_2896_);
v_fst_2902_ = lean_ctor_get(v___x_2901_, 0);
lean_inc(v_fst_2902_);
v_snd_2903_ = lean_ctor_get(v___x_2901_, 1);
lean_inc(v_snd_2903_);
lean_dec_ref(v___x_2901_);
v___x_2904_ = lean_array_get_size(v_base_2897_);
v___x_2905_ = lean_nat_dec_lt(v_fst_2902_, v___x_2904_);
if (v___x_2905_ == 0)
{
lean_dec(v_fst_2902_);
lean_dec_ref(v_base_2897_);
return v_snd_2903_;
}
else
{
size_t v___x_2906_; size_t v___x_2907_; lean_object* v___x_2908_; 
v___x_2906_ = lean_usize_of_nat(v_fst_2902_);
lean_dec(v_fst_2902_);
v___x_2907_ = lean_usize_of_nat(v___x_2904_);
v___x_2908_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_base_2897_, v___x_2906_, v___x_2907_, v_snd_2903_);
lean_dec_ref(v_base_2897_);
return v___x_2908_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(lean_object* v_trie_2909_, lean_object* v_result_2910_){
_start:
{
lean_object* v___y_2912_; lean_object* v_val_2913_; lean_object* v___y_2926_; lean_object* v_val_2931_; 
if (lean_obj_tag(v_trie_2909_) == 3)
{
lean_object* v_v_2934_; lean_object* v___x_2935_; 
v_v_2934_ = lean_ctor_get(v_trie_2909_, 2);
lean_inc(v_v_2934_);
lean_dec_ref_known(v_trie_2909_, 3);
v___x_2935_ = lean_array_push(v_result_2910_, v_v_2934_);
return v___x_2935_;
}
else
{
switch(lean_obj_tag(v_trie_2909_))
{
case 2:
{
lean_object* v___x_2936_; 
lean_inc_ref(v_trie_2909_);
v___x_2936_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2909_);
v_val_2931_ = v___x_2936_;
goto v___jp_2930_;
}
case 3:
{
lean_object* v___x_2937_; 
lean_inc_ref(v_trie_2909_);
v___x_2937_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2909_);
v_val_2931_ = v___x_2937_;
goto v___jp_2930_;
}
default: 
{
lean_inc_ref(v_trie_2909_);
v_val_2931_ = v_trie_2909_;
goto v___jp_2930_;
}
}
}
v___jp_2911_:
{
switch(lean_obj_tag(v_val_2913_))
{
case 0:
{
lean_object* v_child_2914_; 
v_child_2914_ = lean_ctor_get(v_val_2913_, 1);
lean_inc_ref(v_child_2914_);
lean_dec_ref_known(v_val_2913_, 2);
v_trie_2909_ = v_child_2914_;
v_result_2910_ = v___y_2912_;
goto _start;
}
case 1:
{
lean_object* v_children_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; uint8_t v___x_2919_; 
v_children_2916_ = lean_ctor_get(v_val_2913_, 1);
lean_inc_ref(v_children_2916_);
lean_dec_ref_known(v_val_2913_, 2);
v___x_2917_ = lean_unsigned_to_nat(0u);
v___x_2918_ = lean_array_get_size(v_children_2916_);
v___x_2919_ = lean_nat_dec_lt(v___x_2917_, v___x_2918_);
if (v___x_2919_ == 0)
{
lean_dec_ref(v_children_2916_);
return v___y_2912_;
}
else
{
size_t v___x_2920_; size_t v___x_2921_; lean_object* v___x_2922_; 
v___x_2920_ = ((size_t)0ULL);
v___x_2921_ = lean_usize_of_nat(v___x_2918_);
v___x_2922_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_children_2916_, v___x_2920_, v___x_2921_, v___y_2912_);
lean_dec_ref(v_children_2916_);
return v___x_2922_;
}
}
default: 
{
lean_object* v_children_2923_; lean_object* v___x_2924_; 
v_children_2923_ = lean_ctor_get(v_val_2913_, 1);
lean_inc_ref(v_children_2923_);
lean_dec_ref_known(v_val_2913_, 2);
v___x_2924_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(v___y_2912_, v_children_2923_);
return v___x_2924_;
}
}
}
v___jp_2925_:
{
lean_object* v___x_2927_; 
v___x_2927_ = l_Array_append___redArg(v_result_2910_, v___y_2926_);
lean_dec_ref(v___y_2926_);
switch(lean_obj_tag(v_trie_2909_))
{
case 2:
{
lean_object* v___x_2928_; 
v___x_2928_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2909_);
v___y_2912_ = v___x_2927_;
v_val_2913_ = v___x_2928_;
goto v___jp_2911_;
}
case 3:
{
lean_object* v___x_2929_; 
v___x_2929_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2909_);
v___y_2912_ = v___x_2927_;
v_val_2913_ = v___x_2929_;
goto v___jp_2911_;
}
default: 
{
v___y_2912_ = v___x_2927_;
v_val_2913_ = v_trie_2909_;
goto v___jp_2911_;
}
}
}
v___jp_2930_:
{
if (lean_obj_tag(v_val_2931_) == 0)
{
lean_object* v___x_2932_; 
lean_dec_ref_known(v_val_2931_, 2);
v___x_2932_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_2926_ = v___x_2932_;
goto v___jp_2925_;
}
else
{
lean_object* v_vs_2933_; 
v_vs_2933_ = lean_ctor_get(v_val_2931_, 0);
lean_inc_ref(v_vs_2933_);
lean_dec_ref(v_val_2931_);
v___y_2926_ = v_vs_2933_;
goto v___jp_2925_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(lean_object* v_as_2938_, size_t v_i_2939_, size_t v_stop_2940_, lean_object* v_b_2941_){
_start:
{
uint8_t v___x_2942_; 
v___x_2942_ = lean_usize_dec_eq(v_i_2939_, v_stop_2940_);
if (v___x_2942_ == 0)
{
lean_object* v___x_2943_; lean_object* v_snd_2944_; lean_object* v___x_2945_; size_t v___x_2946_; size_t v___x_2947_; 
v___x_2943_ = lean_array_uget_borrowed(v_as_2938_, v_i_2939_);
v_snd_2944_ = lean_ctor_get(v___x_2943_, 1);
lean_inc(v_snd_2944_);
v___x_2945_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2944_, v_b_2941_);
v___x_2946_ = ((size_t)1ULL);
v___x_2947_ = lean_usize_add(v_i_2939_, v___x_2946_);
v_i_2939_ = v___x_2947_;
v_b_2941_ = v___x_2945_;
goto _start;
}
else
{
return v_b_2941_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg___boxed(lean_object* v_as_2949_, lean_object* v_i_2950_, lean_object* v_stop_2951_, lean_object* v_b_2952_){
_start:
{
size_t v_i_boxed_2953_; size_t v_stop_boxed_2954_; lean_object* v_res_2955_; 
v_i_boxed_2953_ = lean_unbox_usize(v_i_2950_);
lean_dec(v_i_2950_);
v_stop_boxed_2954_ = lean_unbox_usize(v_stop_2951_);
lean_dec(v_stop_2951_);
v_res_2955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2949_, v_i_boxed_2953_, v_stop_boxed_2954_, v_b_2952_);
lean_dec_ref(v_as_2949_);
return v_res_2955_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg___boxed(lean_object* v_cs_2956_, lean_object* v_init_2957_, lean_object* v_x_2958_){
_start:
{
lean_object* v_res_2959_; 
v_res_2959_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2956_, v_init_2957_, v_x_2958_);
lean_dec_ref(v_cs_2956_);
return v_res_2959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg___boxed(lean_object* v___x_2960_, lean_object* v_k_2961_, lean_object* v_range_2962_, lean_object* v_b_2963_, lean_object* v_i_2964_){
_start:
{
lean_object* v_res_2965_; 
v_res_2965_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v___x_2960_, v_k_2961_, v_range_2962_, v_b_2963_, v_i_2964_);
lean_dec_ref(v_range_2962_);
lean_dec(v_k_2961_);
lean_dec_ref(v___x_2960_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go(lean_object* v_00_u03b1_2966_, lean_object* v_trie_2967_, lean_object* v_result_2968_){
_start:
{
lean_object* v___x_2969_; 
v___x_2969_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_trie_2967_, v_result_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(lean_object* v_00_u03b1_2970_, lean_object* v_as_2971_, size_t v_i_2972_, size_t v_stop_2973_, lean_object* v_b_2974_){
_start:
{
lean_object* v___x_2975_; 
v___x_2975_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2971_, v_i_2972_, v_stop_2973_, v_b_2974_);
return v___x_2975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___boxed(lean_object* v_00_u03b1_2976_, lean_object* v_as_2977_, lean_object* v_i_2978_, lean_object* v_stop_2979_, lean_object* v_b_2980_){
_start:
{
size_t v_i_boxed_2981_; size_t v_stop_boxed_2982_; lean_object* v_res_2983_; 
v_i_boxed_2981_ = lean_unbox_usize(v_i_2978_);
lean_dec(v_i_2978_);
v_stop_boxed_2982_ = lean_unbox_usize(v_stop_2979_);
lean_dec(v_stop_2979_);
v_res_2983_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(v_00_u03b1_2976_, v_as_2977_, v_i_boxed_2981_, v_stop_boxed_2982_, v_b_2980_);
lean_dec_ref(v_as_2977_);
return v_res_2983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1(lean_object* v_00_u03b1_2984_, lean_object* v_init_2985_, lean_object* v_cs_2986_){
_start:
{
lean_object* v___x_2987_; 
v___x_2987_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(v_init_2985_, v_cs_2986_);
return v___x_2987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(lean_object* v_00_u03b1_2988_, lean_object* v___x_2989_, lean_object* v_k_2990_, lean_object* v_range_2991_, lean_object* v_b_2992_, lean_object* v_i_2993_, lean_object* v_hs_2994_, lean_object* v_hl_2995_){
_start:
{
lean_object* v___x_2996_; 
v___x_2996_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v___x_2989_, v_k_2990_, v_range_2991_, v_b_2992_, v_i_2993_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2997_, lean_object* v___x_2998_, lean_object* v_k_2999_, lean_object* v_range_3000_, lean_object* v_b_3001_, lean_object* v_i_3002_, lean_object* v_hs_3003_, lean_object* v_hl_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(v_00_u03b1_2997_, v___x_2998_, v_k_2999_, v_range_3000_, v_b_3001_, v_i_3002_, v_hs_3003_, v_hl_3004_);
lean_dec_ref(v_range_3000_);
lean_dec(v_k_2999_);
lean_dec_ref(v___x_2998_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(lean_object* v_00_u03b1_3006_, lean_object* v_cs_3007_, lean_object* v_init_3008_, lean_object* v_x_3009_){
_start:
{
lean_object* v___x_3010_; 
v___x_3010_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_3007_, v_init_3008_, v_x_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3011_, lean_object* v_cs_3012_, lean_object* v_init_3013_, lean_object* v_x_3014_){
_start:
{
lean_object* v_res_3015_; 
v_res_3015_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(v_00_u03b1_3011_, v_cs_3012_, v_init_3013_, v_x_3014_);
lean_dec_ref(v_cs_3012_);
return v_res_3015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(lean_object* v_d_3016_, lean_object* v_k_3017_, lean_object* v_result_3018_){
_start:
{
lean_object* v___x_3019_; 
v___x_3019_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_3016_, v_k_3017_);
if (lean_obj_tag(v___x_3019_) == 0)
{
return v_result_3018_;
}
else
{
lean_object* v_val_3020_; lean_object* v___x_3021_; 
v_val_3020_ = lean_ctor_get(v___x_3019_, 0);
lean_inc(v_val_3020_);
lean_dec_ref_known(v___x_3019_, 1);
v___x_3021_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_val_3020_, v_result_3018_);
return v___x_3021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg___boxed(lean_object* v_d_3022_, lean_object* v_k_3023_, lean_object* v_result_3024_){
_start:
{
lean_object* v_res_3025_; 
v_res_3025_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_3022_, v_k_3023_, v_result_3024_);
lean_dec(v_k_3023_);
lean_dec_ref(v_d_3022_);
return v_res_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(lean_object* v_00_u03b1_3026_, lean_object* v_d_3027_, lean_object* v_k_3028_, lean_object* v_result_3029_){
_start:
{
lean_object* v___x_3030_; 
v___x_3030_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_3027_, v_k_3028_, v_result_3029_);
return v___x_3030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___boxed(lean_object* v_00_u03b1_3031_, lean_object* v_d_3032_, lean_object* v_k_3033_, lean_object* v_result_3034_){
_start:
{
lean_object* v_res_3035_; 
v_res_3035_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(v_00_u03b1_3031_, v_d_3032_, v_k_3033_, v_result_3034_);
lean_dec(v_k_3033_);
lean_dec_ref(v_d_3032_);
return v_res_3035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(lean_object* v_e_3036_, lean_object* v_result_3037_, lean_object* v_d_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
lean_object* v___x_3044_; 
v___x_3044_ = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_3036_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_);
if (lean_obj_tag(v___x_3044_) == 0)
{
lean_object* v_a_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3062_; 
v_a_3045_ = lean_ctor_get(v___x_3044_, 0);
v_isSharedCheck_3062_ = !lean_is_exclusive(v___x_3044_);
if (v_isSharedCheck_3062_ == 0)
{
v___x_3047_ = v___x_3044_;
v_isShared_3048_ = v_isSharedCheck_3062_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_a_3045_);
lean_dec(v___x_3044_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3062_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v_fst_3049_; lean_object* v_snd_3050_; lean_object* v___x_3052_; uint8_t v_isShared_3053_; uint8_t v_isSharedCheck_3061_; 
v_fst_3049_ = lean_ctor_get(v_a_3045_, 0);
v_snd_3050_ = lean_ctor_get(v_a_3045_, 1);
v_isSharedCheck_3061_ = !lean_is_exclusive(v_a_3045_);
if (v_isSharedCheck_3061_ == 0)
{
v___x_3052_ = v_a_3045_;
v_isShared_3053_ = v_isSharedCheck_3061_;
goto v_resetjp_3051_;
}
else
{
lean_inc(v_snd_3050_);
lean_inc(v_fst_3049_);
lean_dec(v_a_3045_);
v___x_3052_ = lean_box(0);
v_isShared_3053_ = v_isSharedCheck_3061_;
goto v_resetjp_3051_;
}
v_resetjp_3051_:
{
lean_object* v___x_3054_; lean_object* v___x_3056_; 
v___x_3054_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_3038_, v_fst_3049_, v_result_3037_);
lean_dec(v_fst_3049_);
if (v_isShared_3053_ == 0)
{
lean_ctor_set(v___x_3052_, 0, v___x_3054_);
v___x_3056_ = v___x_3052_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3060_; 
v_reuseFailAlloc_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3060_, 0, v___x_3054_);
lean_ctor_set(v_reuseFailAlloc_3060_, 1, v_snd_3050_);
v___x_3056_ = v_reuseFailAlloc_3060_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
lean_object* v___x_3058_; 
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 0, v___x_3056_);
v___x_3058_ = v___x_3047_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v___x_3056_);
v___x_3058_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
return v___x_3058_;
}
}
}
}
}
else
{
lean_object* v_a_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3070_; 
lean_dec_ref(v_result_3037_);
v_a_3063_ = lean_ctor_get(v___x_3044_, 0);
v_isSharedCheck_3070_ = !lean_is_exclusive(v___x_3044_);
if (v_isSharedCheck_3070_ == 0)
{
v___x_3065_ = v___x_3044_;
v_isShared_3066_ = v_isSharedCheck_3070_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_a_3063_);
lean_dec(v___x_3044_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3070_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3068_; 
if (v_isShared_3066_ == 0)
{
v___x_3068_ = v___x_3065_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3069_; 
v_reuseFailAlloc_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3069_, 0, v_a_3063_);
v___x_3068_ = v_reuseFailAlloc_3069_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
return v___x_3068_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0___boxed(lean_object* v_e_3071_, lean_object* v_result_3072_, lean_object* v_d_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
lean_object* v_res_3079_; 
v_res_3079_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_3071_, v_result_3072_, v_d_3073_, v___y_3074_, v___y_3075_, v___y_3076_, v___y_3077_);
lean_dec(v___y_3077_);
lean_dec_ref(v___y_3076_);
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3074_);
lean_dec_ref(v_d_3073_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(lean_object* v_d_3080_, lean_object* v_e_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_, lean_object* v_a_3085_){
_start:
{
lean_object* v___y_3088_; lean_object* v___x_3105_; uint8_t v_transparency_3106_; lean_object* v_result_3107_; uint8_t v___x_3108_; uint8_t v___x_3109_; 
v___x_3105_ = l_Lean_Meta_Context_config(v_a_3082_);
v_transparency_3106_ = lean_ctor_get_uint8(v___x_3105_, 9);
lean_dec_ref(v___x_3105_);
v_result_3107_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_3080_);
v___x_3108_ = 2;
v___x_3109_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3106_, v___x_3108_);
if (v___x_3109_ == 0)
{
lean_object* v_keyedConfig_3110_; uint8_t v_trackZetaDelta_3111_; lean_object* v_zetaDeltaSet_3112_; lean_object* v_lctx_3113_; lean_object* v_localInstances_3114_; lean_object* v_defEqCtx_x3f_3115_; lean_object* v_synthPendingDepth_3116_; lean_object* v_customCanUnfoldPredicate_x3f_3117_; uint8_t v_univApprox_3118_; uint8_t v_inTypeClassResolution_3119_; uint8_t v_cacheInferType_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v_keyedConfig_3110_ = lean_ctor_get(v_a_3082_, 0);
v_trackZetaDelta_3111_ = lean_ctor_get_uint8(v_a_3082_, sizeof(void*)*7);
v_zetaDeltaSet_3112_ = lean_ctor_get(v_a_3082_, 1);
v_lctx_3113_ = lean_ctor_get(v_a_3082_, 2);
v_localInstances_3114_ = lean_ctor_get(v_a_3082_, 3);
v_defEqCtx_x3f_3115_ = lean_ctor_get(v_a_3082_, 4);
v_synthPendingDepth_3116_ = lean_ctor_get(v_a_3082_, 5);
v_customCanUnfoldPredicate_x3f_3117_ = lean_ctor_get(v_a_3082_, 6);
v_univApprox_3118_ = lean_ctor_get_uint8(v_a_3082_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3119_ = lean_ctor_get_uint8(v_a_3082_, sizeof(void*)*7 + 2);
v_cacheInferType_3120_ = lean_ctor_get_uint8(v_a_3082_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3110_);
v___x_3121_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3108_, v_keyedConfig_3110_);
lean_inc(v_customCanUnfoldPredicate_x3f_3117_);
lean_inc(v_synthPendingDepth_3116_);
lean_inc(v_defEqCtx_x3f_3115_);
lean_inc_ref(v_localInstances_3114_);
lean_inc_ref(v_lctx_3113_);
lean_inc(v_zetaDeltaSet_3112_);
v___x_3122_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3122_, 0, v___x_3121_);
lean_ctor_set(v___x_3122_, 1, v_zetaDeltaSet_3112_);
lean_ctor_set(v___x_3122_, 2, v_lctx_3113_);
lean_ctor_set(v___x_3122_, 3, v_localInstances_3114_);
lean_ctor_set(v___x_3122_, 4, v_defEqCtx_x3f_3115_);
lean_ctor_set(v___x_3122_, 5, v_synthPendingDepth_3116_);
lean_ctor_set(v___x_3122_, 6, v_customCanUnfoldPredicate_x3f_3117_);
lean_ctor_set_uint8(v___x_3122_, sizeof(void*)*7, v_trackZetaDelta_3111_);
lean_ctor_set_uint8(v___x_3122_, sizeof(void*)*7 + 1, v_univApprox_3118_);
lean_ctor_set_uint8(v___x_3122_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3119_);
lean_ctor_set_uint8(v___x_3122_, sizeof(void*)*7 + 3, v_cacheInferType_3120_);
v___x_3123_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_3081_, v_result_3107_, v_d_3080_, v___x_3122_, v_a_3083_, v_a_3084_, v_a_3085_);
lean_dec_ref_known(v___x_3122_, 7);
v___y_3088_ = v___x_3123_;
goto v___jp_3087_;
}
else
{
lean_object* v___x_3124_; 
v___x_3124_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_3081_, v_result_3107_, v_d_3080_, v_a_3082_, v_a_3083_, v_a_3084_, v_a_3085_);
v___y_3088_ = v___x_3124_;
goto v___jp_3087_;
}
v___jp_3087_:
{
if (lean_obj_tag(v___y_3088_) == 0)
{
lean_object* v_a_3089_; lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3096_; 
v_a_3089_ = lean_ctor_get(v___y_3088_, 0);
v_isSharedCheck_3096_ = !lean_is_exclusive(v___y_3088_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3091_ = v___y_3088_;
v_isShared_3092_ = v_isSharedCheck_3096_;
goto v_resetjp_3090_;
}
else
{
lean_inc(v_a_3089_);
lean_dec(v___y_3088_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3096_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3094_; 
if (v_isShared_3092_ == 0)
{
v___x_3094_ = v___x_3091_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_a_3089_);
v___x_3094_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
return v___x_3094_;
}
}
}
else
{
lean_object* v_a_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3104_; 
v_a_3097_ = lean_ctor_get(v___y_3088_, 0);
v_isSharedCheck_3104_ = !lean_is_exclusive(v___y_3088_);
if (v_isSharedCheck_3104_ == 0)
{
v___x_3099_ = v___y_3088_;
v_isShared_3100_ = v_isSharedCheck_3104_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_a_3097_);
lean_dec(v___y_3088_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3104_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3102_; 
if (v_isShared_3100_ == 0)
{
v___x_3102_ = v___x_3099_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3103_; 
v_reuseFailAlloc_3103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3103_, 0, v_a_3097_);
v___x_3102_ = v_reuseFailAlloc_3103_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
return v___x_3102_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___boxed(lean_object* v_d_3125_, lean_object* v_e_3126_, lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_){
_start:
{
lean_object* v_res_3132_; 
v_res_3132_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_3125_, v_e_3126_, v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_);
lean_dec(v_a_3130_);
lean_dec_ref(v_a_3129_);
lean_dec(v_a_3128_);
lean_dec_ref(v_a_3127_);
lean_dec_ref(v_d_3125_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal(lean_object* v_00_u03b1_3133_, lean_object* v_d_3134_, lean_object* v_e_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_3134_, v_e_3135_, v_a_3136_, v_a_3137_, v_a_3138_, v_a_3139_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___boxed(lean_object* v_00_u03b1_3142_, lean_object* v_d_3143_, lean_object* v_e_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_){
_start:
{
lean_object* v_res_3150_; 
v_res_3150_ = l_Lean_Meta_DiscrTree_getMatchLiberal(v_00_u03b1_3142_, v_d_3143_, v_e_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
lean_dec(v_a_3148_);
lean_dec_ref(v_a_3147_);
lean_dec(v_a_3146_);
lean_dec_ref(v_a_3145_);
lean_dec_ref(v_d_3143_);
return v_res_3150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(lean_object* v_skip_3151_, lean_object* v_todo_3152_, lean_object* v_ks_3153_, lean_object* v_i_3154_, lean_object* v_v_3155_, lean_object* v_result_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_){
_start:
{
lean_object* v___x_3162_; uint8_t v___x_3163_; 
v___x_3162_ = lean_array_get_size(v_ks_3153_);
v___x_3163_ = lean_nat_dec_lt(v_i_3154_, v___x_3162_);
if (v___x_3163_ == 0)
{
lean_object* v___x_3164_; uint8_t v___x_3165_; 
lean_dec(v_i_3154_);
v___x_3164_ = lean_unsigned_to_nat(0u);
v___x_3165_ = lean_nat_dec_eq(v_skip_3151_, v___x_3164_);
lean_dec(v_skip_3151_);
if (v___x_3165_ == 0)
{
lean_object* v___x_3166_; 
lean_dec(v_v_3155_);
lean_dec_ref(v_todo_3152_);
v___x_3166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3166_, 0, v_result_3156_);
return v___x_3166_;
}
else
{
lean_object* v___x_3167_; uint8_t v___x_3168_; 
v___x_3167_ = lean_array_get_size(v_todo_3152_);
lean_dec_ref(v_todo_3152_);
v___x_3168_ = lean_nat_dec_eq(v___x_3167_, v___x_3164_);
if (v___x_3168_ == 0)
{
lean_object* v___x_3169_; 
lean_dec(v_v_3155_);
v___x_3169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3169_, 0, v_result_3156_);
return v___x_3169_;
}
else
{
lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3170_ = lean_array_push(v_result_3156_, v_v_3155_);
v___x_3171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3171_, 0, v___x_3170_);
return v___x_3171_;
}
}
}
else
{
lean_object* v_key_3172_; lean_object* v_zero_3173_; uint8_t v_isZero_3174_; 
v_key_3172_ = lean_array_fget_borrowed(v_ks_3153_, v_i_3154_);
v_zero_3173_ = lean_unsigned_to_nat(0u);
v_isZero_3174_ = lean_nat_dec_eq(v_skip_3151_, v_zero_3173_);
if (v_isZero_3174_ == 1)
{
lean_object* v___x_3175_; uint8_t v___x_3176_; 
lean_dec(v_skip_3151_);
v___x_3175_ = lean_array_get_size(v_todo_3152_);
v___x_3176_ = lean_nat_dec_eq(v___x_3175_, v_zero_3173_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v_e_3180_; lean_object* v_todo_3181_; lean_object* v___x_3182_; 
v___x_3177_ = l_Lean_instInhabitedExpr;
v___x_3178_ = lean_unsigned_to_nat(1u);
v___x_3179_ = lean_nat_sub(v___x_3175_, v___x_3178_);
v_e_3180_ = lean_array_get(v___x_3177_, v_todo_3152_, v___x_3179_);
lean_dec(v___x_3179_);
v_todo_3181_ = lean_array_pop(v_todo_3152_);
v___x_3182_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_3180_, v___x_3176_, v___x_3176_, v_a_3157_, v_a_3158_, v_a_3159_, v_a_3160_);
if (lean_obj_tag(v___x_3182_) == 0)
{
lean_object* v_a_3183_; lean_object* v___x_3185_; uint8_t v_isShared_3186_; uint8_t v_isSharedCheck_3210_; 
v_a_3183_ = lean_ctor_get(v___x_3182_, 0);
v_isSharedCheck_3210_ = !lean_is_exclusive(v___x_3182_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3185_ = v___x_3182_;
v_isShared_3186_ = v_isSharedCheck_3210_;
goto v_resetjp_3184_;
}
else
{
lean_inc(v_a_3183_);
lean_dec(v___x_3182_);
v___x_3185_ = lean_box(0);
v_isShared_3186_ = v_isSharedCheck_3210_;
goto v_resetjp_3184_;
}
v_resetjp_3184_:
{
lean_object* v_fst_3187_; lean_object* v_snd_3188_; lean_object* v_result_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; 
v_fst_3187_ = lean_ctor_get(v_a_3183_, 0);
lean_inc(v_fst_3187_);
v_snd_3188_ = lean_ctor_get(v_a_3183_, 1);
lean_inc(v_snd_3188_);
lean_dec(v_a_3183_);
if (lean_obj_tag(v_fst_3187_) == 0)
{
lean_object* v___x_3202_; lean_object* v___x_3203_; 
lean_dec(v_snd_3188_);
lean_del_object(v___x_3185_);
v___x_3202_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3172_);
v___x_3203_ = lean_nat_add(v_i_3154_, v___x_3178_);
lean_dec(v_i_3154_);
v_skip_3151_ = v___x_3202_;
v_todo_3152_ = v_todo_3181_;
v_i_3154_ = v___x_3203_;
goto _start;
}
else
{
lean_object* v___x_3205_; uint8_t v___x_3206_; 
v___x_3205_ = lean_box(0);
v___x_3206_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3172_, v___x_3205_);
if (v___x_3206_ == 0)
{
v_result_3190_ = v_result_3156_;
v___y_3191_ = v_a_3157_;
v___y_3192_ = v_a_3158_;
v___y_3193_ = v_a_3159_;
v___y_3194_ = v_a_3160_;
goto v___jp_3189_;
}
else
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = lean_nat_add(v_i_3154_, v___x_3178_);
lean_inc(v_v_3155_);
lean_inc_ref(v_todo_3181_);
v___x_3208_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_zero_3173_, v_todo_3181_, v_ks_3153_, v___x_3207_, v_v_3155_, v_result_3156_, v_a_3157_, v_a_3158_, v_a_3159_, v_a_3160_);
if (lean_obj_tag(v___x_3208_) == 0)
{
lean_object* v_a_3209_; 
v_a_3209_ = lean_ctor_get(v___x_3208_, 0);
lean_inc(v_a_3209_);
lean_dec_ref_known(v___x_3208_, 1);
v_result_3190_ = v_a_3209_;
v___y_3191_ = v_a_3157_;
v___y_3192_ = v_a_3158_;
v___y_3193_ = v_a_3159_;
v___y_3194_ = v_a_3160_;
goto v___jp_3189_;
}
else
{
lean_dec(v_snd_3188_);
lean_dec(v_fst_3187_);
lean_del_object(v___x_3185_);
lean_dec_ref(v_todo_3181_);
lean_dec(v_v_3155_);
lean_dec(v_i_3154_);
return v___x_3208_;
}
}
}
v___jp_3189_:
{
uint8_t v___x_3195_; 
v___x_3195_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3172_, v_fst_3187_);
lean_dec(v_fst_3187_);
if (v___x_3195_ == 0)
{
lean_object* v___x_3197_; 
lean_dec(v_snd_3188_);
lean_dec_ref(v_todo_3181_);
lean_dec(v_v_3155_);
lean_dec(v_i_3154_);
if (v_isShared_3186_ == 0)
{
lean_ctor_set(v___x_3185_, 0, v_result_3190_);
v___x_3197_ = v___x_3185_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v_result_3190_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
else
{
lean_object* v___x_3199_; lean_object* v___x_3200_; 
lean_del_object(v___x_3185_);
v___x_3199_ = l_Array_append___redArg(v_todo_3181_, v_snd_3188_);
lean_dec(v_snd_3188_);
v___x_3200_ = lean_nat_add(v_i_3154_, v___x_3178_);
lean_dec(v_i_3154_);
v_skip_3151_ = v_zero_3173_;
v_todo_3152_ = v___x_3199_;
v_i_3154_ = v___x_3200_;
v_result_3156_ = v_result_3190_;
v_a_3157_ = v___y_3191_;
v_a_3158_ = v___y_3192_;
v_a_3159_ = v___y_3193_;
v_a_3160_ = v___y_3194_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_3211_; lean_object* v___x_3213_; uint8_t v_isShared_3214_; uint8_t v_isSharedCheck_3218_; 
lean_dec_ref(v_todo_3181_);
lean_dec_ref(v_result_3156_);
lean_dec(v_v_3155_);
lean_dec(v_i_3154_);
v_a_3211_ = lean_ctor_get(v___x_3182_, 0);
v_isSharedCheck_3218_ = !lean_is_exclusive(v___x_3182_);
if (v_isSharedCheck_3218_ == 0)
{
v___x_3213_ = v___x_3182_;
v_isShared_3214_ = v_isSharedCheck_3218_;
goto v_resetjp_3212_;
}
else
{
lean_inc(v_a_3211_);
lean_dec(v___x_3182_);
v___x_3213_ = lean_box(0);
v_isShared_3214_ = v_isSharedCheck_3218_;
goto v_resetjp_3212_;
}
v_resetjp_3212_:
{
lean_object* v___x_3216_; 
if (v_isShared_3214_ == 0)
{
v___x_3216_ = v___x_3213_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_a_3211_);
v___x_3216_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
return v___x_3216_;
}
}
}
}
else
{
lean_object* v___x_3219_; 
lean_dec(v_v_3155_);
lean_dec(v_i_3154_);
lean_dec_ref(v_todo_3152_);
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v_result_3156_);
return v___x_3219_;
}
}
else
{
lean_object* v_one_3220_; lean_object* v_n_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; 
v_one_3220_ = lean_unsigned_to_nat(1u);
v_n_3221_ = lean_nat_sub(v_skip_3151_, v_one_3220_);
lean_dec(v_skip_3151_);
v___x_3222_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3172_);
v___x_3223_ = lean_nat_add(v_n_3221_, v___x_3222_);
lean_dec(v___x_3222_);
lean_dec(v_n_3221_);
v___x_3224_ = lean_nat_add(v_i_3154_, v_one_3220_);
lean_dec(v_i_3154_);
v_skip_3151_ = v___x_3223_;
v_i_3154_ = v___x_3224_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg___boxed(lean_object* v_skip_3226_, lean_object* v_todo_3227_, lean_object* v_ks_3228_, lean_object* v_i_3229_, lean_object* v_v_3230_, lean_object* v_result_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_){
_start:
{
lean_object* v_res_3237_; 
v_res_3237_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_3226_, v_todo_3227_, v_ks_3228_, v_i_3229_, v_v_3230_, v_result_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_);
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec_ref(v_a_3232_);
lean_dec_ref(v_ks_3228_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(lean_object* v_00_u03b1_3238_, lean_object* v_skip_3239_, lean_object* v_todo_3240_, lean_object* v_ks_3241_, lean_object* v_i_3242_, lean_object* v_v_3243_, lean_object* v_result_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_){
_start:
{
lean_object* v___x_3250_; 
v___x_3250_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_3239_, v_todo_3240_, v_ks_3241_, v_i_3242_, v_v_3243_, v_result_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
return v___x_3250_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___boxed(lean_object* v_00_u03b1_3251_, lean_object* v_skip_3252_, lean_object* v_todo_3253_, lean_object* v_ks_3254_, lean_object* v_i_3255_, lean_object* v_v_3256_, lean_object* v_result_3257_, lean_object* v_a_3258_, lean_object* v_a_3259_, lean_object* v_a_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_){
_start:
{
lean_object* v_res_3263_; 
v_res_3263_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(v_00_u03b1_3251_, v_skip_3252_, v_todo_3253_, v_ks_3254_, v_i_3255_, v_v_3256_, v_result_3257_, v_a_3258_, v_a_3259_, v_a_3260_, v_a_3261_);
lean_dec(v_a_3261_);
lean_dec_ref(v_a_3260_);
lean_dec(v_a_3259_);
lean_dec_ref(v_a_3258_);
lean_dec_ref(v_ks_3254_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(lean_object* v_todo_3264_, lean_object* v_as_3265_, size_t v_i_3266_, size_t v_stop_3267_, lean_object* v_b_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_){
_start:
{
uint8_t v___x_3274_; 
v___x_3274_ = lean_usize_dec_eq(v_i_3266_, v_stop_3267_);
if (v___x_3274_ == 0)
{
lean_object* v___x_3275_; lean_object* v_fst_3276_; lean_object* v_snd_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3275_ = lean_array_uget_borrowed(v_as_3265_, v_i_3266_);
v_fst_3276_ = lean_ctor_get(v___x_3275_, 0);
v_snd_3277_ = lean_ctor_get(v___x_3275_, 1);
v___x_3278_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3276_);
lean_inc(v_snd_3277_);
lean_inc_ref(v_todo_3264_);
v___x_3279_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3278_, v_todo_3264_, v_snd_3277_, v_b_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_);
if (lean_obj_tag(v___x_3279_) == 0)
{
lean_object* v_a_3280_; size_t v___x_3281_; size_t v___x_3282_; lean_object* v___x_3283_; 
v_a_3280_ = lean_ctor_get(v___x_3279_, 0);
lean_inc(v_a_3280_);
lean_dec_ref_known(v___x_3279_, 1);
v___x_3281_ = ((size_t)1ULL);
v___x_3282_ = lean_usize_add(v_i_3266_, v___x_3281_);
v___x_3283_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_3264_, v_as_3265_, v___x_3282_, v_stop_3267_, v_a_3280_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_);
return v___x_3283_;
}
else
{
lean_dec_ref(v_todo_3264_);
return v___x_3279_;
}
}
else
{
lean_object* v___x_3284_; 
lean_dec_ref(v_todo_3264_);
v___x_3284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3284_, 0, v_b_3268_);
return v___x_3284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(lean_object* v___x_3285_, lean_object* v_k_3286_, lean_object* v_todo_3287_, lean_object* v_range_3288_, lean_object* v_b_3289_, lean_object* v_i_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_){
_start:
{
lean_object* v_stop_3296_; lean_object* v_step_3297_; uint8_t v___x_3298_; 
v_stop_3296_ = lean_ctor_get(v_range_3288_, 1);
v_step_3297_ = lean_ctor_get(v_range_3288_, 2);
v___x_3298_ = lean_nat_dec_lt(v_i_3290_, v_stop_3296_);
if (v___x_3298_ == 0)
{
lean_object* v___x_3299_; 
lean_dec(v_i_3290_);
lean_dec_ref(v_todo_3287_);
v___x_3299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3299_, 0, v_b_3289_);
return v___x_3299_;
}
else
{
lean_object* v___x_3300_; lean_object* v_fst_3301_; lean_object* v_snd_3302_; lean_object* v_fst_3303_; lean_object* v_snd_3304_; lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3336_; 
v___x_3300_ = lean_array_fget_borrowed(v___x_3285_, v_i_3290_);
v_fst_3301_ = lean_ctor_get(v___x_3300_, 0);
v_snd_3302_ = lean_ctor_get(v___x_3300_, 1);
v_fst_3303_ = lean_ctor_get(v_b_3289_, 0);
v_snd_3304_ = lean_ctor_get(v_b_3289_, 1);
v_isSharedCheck_3336_ = !lean_is_exclusive(v_b_3289_);
if (v_isSharedCheck_3336_ == 0)
{
v___x_3306_ = v_b_3289_;
v_isShared_3307_ = v_isSharedCheck_3336_;
goto v_resetjp_3305_;
}
else
{
lean_inc(v_snd_3304_);
lean_inc(v_fst_3303_);
lean_dec(v_b_3289_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3336_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
uint8_t v___x_3308_; 
v___x_3308_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_3286_, v_fst_3301_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; lean_object* v_i_3310_; uint8_t v___x_3311_; 
lean_dec(v_fst_3303_);
v___x_3309_ = lean_unsigned_to_nat(1u);
v_i_3310_ = lean_nat_add(v_i_3290_, v___x_3309_);
v___x_3311_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3286_, v_fst_3301_);
if (v___x_3311_ == 0)
{
lean_object* v___x_3312_; lean_object* v___x_3313_; 
v___x_3312_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3301_);
lean_inc(v_snd_3302_);
lean_inc_ref(v_todo_3287_);
v___x_3313_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3312_, v_todo_3287_, v_snd_3302_, v_snd_3304_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_);
if (lean_obj_tag(v___x_3313_) == 0)
{
lean_object* v_a_3314_; lean_object* v___x_3316_; 
v_a_3314_ = lean_ctor_get(v___x_3313_, 0);
lean_inc(v_a_3314_);
lean_dec_ref_known(v___x_3313_, 1);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 1, v_a_3314_);
lean_ctor_set(v___x_3306_, 0, v_i_3310_);
v___x_3316_ = v___x_3306_;
goto v_reusejp_3315_;
}
else
{
lean_object* v_reuseFailAlloc_3319_; 
v_reuseFailAlloc_3319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3319_, 0, v_i_3310_);
lean_ctor_set(v_reuseFailAlloc_3319_, 1, v_a_3314_);
v___x_3316_ = v_reuseFailAlloc_3319_;
goto v_reusejp_3315_;
}
v_reusejp_3315_:
{
lean_object* v___x_3317_; 
v___x_3317_ = lean_nat_add(v_i_3290_, v_step_3297_);
lean_dec(v_i_3290_);
v_b_3289_ = v___x_3316_;
v_i_3290_ = v___x_3317_;
goto _start;
}
}
else
{
lean_object* v_a_3320_; lean_object* v___x_3322_; uint8_t v_isShared_3323_; uint8_t v_isSharedCheck_3327_; 
lean_dec(v_i_3310_);
lean_del_object(v___x_3306_);
lean_dec(v_i_3290_);
lean_dec_ref(v_todo_3287_);
v_a_3320_ = lean_ctor_get(v___x_3313_, 0);
v_isSharedCheck_3327_ = !lean_is_exclusive(v___x_3313_);
if (v_isSharedCheck_3327_ == 0)
{
v___x_3322_ = v___x_3313_;
v_isShared_3323_ = v_isSharedCheck_3327_;
goto v_resetjp_3321_;
}
else
{
lean_inc(v_a_3320_);
lean_dec(v___x_3313_);
v___x_3322_ = lean_box(0);
v_isShared_3323_ = v_isSharedCheck_3327_;
goto v_resetjp_3321_;
}
v_resetjp_3321_:
{
lean_object* v___x_3325_; 
if (v_isShared_3323_ == 0)
{
v___x_3325_ = v___x_3322_;
goto v_reusejp_3324_;
}
else
{
lean_object* v_reuseFailAlloc_3326_; 
v_reuseFailAlloc_3326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3326_, 0, v_a_3320_);
v___x_3325_ = v_reuseFailAlloc_3326_;
goto v_reusejp_3324_;
}
v_reusejp_3324_:
{
return v___x_3325_;
}
}
}
}
else
{
lean_object* v___x_3329_; 
lean_dec(v_i_3290_);
lean_dec_ref(v_todo_3287_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 0, v_i_3310_);
v___x_3329_ = v___x_3306_;
goto v_reusejp_3328_;
}
else
{
lean_object* v_reuseFailAlloc_3331_; 
v_reuseFailAlloc_3331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3331_, 0, v_i_3310_);
lean_ctor_set(v_reuseFailAlloc_3331_, 1, v_snd_3304_);
v___x_3329_ = v_reuseFailAlloc_3331_;
goto v_reusejp_3328_;
}
v_reusejp_3328_:
{
lean_object* v___x_3330_; 
v___x_3330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3330_, 0, v___x_3329_);
return v___x_3330_;
}
}
}
else
{
lean_object* v___x_3333_; 
lean_dec(v_i_3290_);
lean_dec_ref(v_todo_3287_);
if (v_isShared_3307_ == 0)
{
v___x_3333_ = v___x_3306_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3335_; 
v_reuseFailAlloc_3335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3335_, 0, v_fst_3303_);
lean_ctor_set(v_reuseFailAlloc_3335_, 1, v_snd_3304_);
v___x_3333_ = v_reuseFailAlloc_3335_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
lean_object* v___x_3334_; 
v___x_3334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3334_, 0, v___x_3333_);
return v___x_3334_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object* v___x_3337_, lean_object* v_k_3338_, lean_object* v_todo_3339_, lean_object* v_range_3340_, lean_object* v_b_3341_, lean_object* v_i_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_){
_start:
{
lean_object* v_stop_3348_; lean_object* v_step_3349_; uint8_t v___x_3350_; 
v_stop_3348_ = lean_ctor_get(v_range_3340_, 1);
v_step_3349_ = lean_ctor_get(v_range_3340_, 2);
v___x_3350_ = lean_nat_dec_lt(v_i_3342_, v_stop_3348_);
if (v___x_3350_ == 0)
{
lean_object* v___x_3351_; 
lean_dec_ref(v_todo_3339_);
v___x_3351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3351_, 0, v_b_3341_);
return v___x_3351_;
}
else
{
lean_object* v___x_3352_; lean_object* v_fst_3353_; lean_object* v_snd_3354_; lean_object* v_fst_3355_; lean_object* v_snd_3356_; lean_object* v___x_3358_; uint8_t v_isShared_3359_; uint8_t v_isSharedCheck_3388_; 
v___x_3352_ = lean_array_fget_borrowed(v___x_3337_, v_i_3342_);
v_fst_3353_ = lean_ctor_get(v___x_3352_, 0);
v_snd_3354_ = lean_ctor_get(v___x_3352_, 1);
v_fst_3355_ = lean_ctor_get(v_b_3341_, 0);
v_snd_3356_ = lean_ctor_get(v_b_3341_, 1);
v_isSharedCheck_3388_ = !lean_is_exclusive(v_b_3341_);
if (v_isSharedCheck_3388_ == 0)
{
v___x_3358_ = v_b_3341_;
v_isShared_3359_ = v_isSharedCheck_3388_;
goto v_resetjp_3357_;
}
else
{
lean_inc(v_snd_3356_);
lean_inc(v_fst_3355_);
lean_dec(v_b_3341_);
v___x_3358_ = lean_box(0);
v_isShared_3359_ = v_isSharedCheck_3388_;
goto v_resetjp_3357_;
}
v_resetjp_3357_:
{
uint8_t v___x_3360_; 
v___x_3360_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_3338_, v_fst_3353_);
if (v___x_3360_ == 0)
{
lean_object* v___x_3361_; lean_object* v_i_3362_; uint8_t v___x_3363_; 
lean_dec(v_fst_3355_);
v___x_3361_ = lean_unsigned_to_nat(1u);
v_i_3362_ = lean_nat_add(v_i_3342_, v___x_3361_);
v___x_3363_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3338_, v_fst_3353_);
if (v___x_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3364_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3353_);
lean_inc(v_snd_3354_);
lean_inc_ref(v_todo_3339_);
v___x_3365_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3364_, v_todo_3339_, v_snd_3354_, v_snd_3356_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_);
if (lean_obj_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v___x_3368_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3365_, 1);
if (v_isShared_3359_ == 0)
{
lean_ctor_set(v___x_3358_, 1, v_a_3366_);
lean_ctor_set(v___x_3358_, 0, v_i_3362_);
v___x_3368_ = v___x_3358_;
goto v_reusejp_3367_;
}
else
{
lean_object* v_reuseFailAlloc_3371_; 
v_reuseFailAlloc_3371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3371_, 0, v_i_3362_);
lean_ctor_set(v_reuseFailAlloc_3371_, 1, v_a_3366_);
v___x_3368_ = v_reuseFailAlloc_3371_;
goto v_reusejp_3367_;
}
v_reusejp_3367_:
{
lean_object* v___x_3369_; lean_object* v___x_3370_; 
v___x_3369_ = lean_nat_add(v_i_3342_, v_step_3349_);
v___x_3370_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_3337_, v_k_3338_, v_todo_3339_, v_range_3340_, v___x_3368_, v___x_3369_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_);
return v___x_3370_;
}
}
else
{
lean_object* v_a_3372_; lean_object* v___x_3374_; uint8_t v_isShared_3375_; uint8_t v_isSharedCheck_3379_; 
lean_dec(v_i_3362_);
lean_del_object(v___x_3358_);
lean_dec_ref(v_todo_3339_);
v_a_3372_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3379_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3379_ == 0)
{
v___x_3374_ = v___x_3365_;
v_isShared_3375_ = v_isSharedCheck_3379_;
goto v_resetjp_3373_;
}
else
{
lean_inc(v_a_3372_);
lean_dec(v___x_3365_);
v___x_3374_ = lean_box(0);
v_isShared_3375_ = v_isSharedCheck_3379_;
goto v_resetjp_3373_;
}
v_resetjp_3373_:
{
lean_object* v___x_3377_; 
if (v_isShared_3375_ == 0)
{
v___x_3377_ = v___x_3374_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3378_; 
v_reuseFailAlloc_3378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3378_, 0, v_a_3372_);
v___x_3377_ = v_reuseFailAlloc_3378_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
return v___x_3377_;
}
}
}
}
else
{
lean_object* v___x_3381_; 
lean_dec_ref(v_todo_3339_);
if (v_isShared_3359_ == 0)
{
lean_ctor_set(v___x_3358_, 0, v_i_3362_);
v___x_3381_ = v___x_3358_;
goto v_reusejp_3380_;
}
else
{
lean_object* v_reuseFailAlloc_3383_; 
v_reuseFailAlloc_3383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3383_, 0, v_i_3362_);
lean_ctor_set(v_reuseFailAlloc_3383_, 1, v_snd_3356_);
v___x_3381_ = v_reuseFailAlloc_3383_;
goto v_reusejp_3380_;
}
v_reusejp_3380_:
{
lean_object* v___x_3382_; 
v___x_3382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
return v___x_3382_;
}
}
}
else
{
lean_object* v___x_3385_; 
lean_dec_ref(v_todo_3339_);
if (v_isShared_3359_ == 0)
{
v___x_3385_ = v___x_3358_;
goto v_reusejp_3384_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v_fst_3355_);
lean_ctor_set(v_reuseFailAlloc_3387_, 1, v_snd_3356_);
v___x_3385_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3384_;
}
v_reusejp_3384_:
{
lean_object* v___x_3386_; 
v___x_3386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3385_);
return v___x_3386_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(lean_object* v_cs_3389_, lean_object* v_todo_3390_, lean_object* v_init_3391_, lean_object* v_x_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
if (lean_obj_tag(v_x_3392_) == 0)
{
lean_object* v_k_3398_; lean_object* v_v_3399_; lean_object* v_l_3400_; lean_object* v_r_3401_; lean_object* v___x_3402_; 
v_k_3398_ = lean_ctor_get(v_x_3392_, 1);
lean_inc(v_k_3398_);
v_v_3399_ = lean_ctor_get(v_x_3392_, 2);
lean_inc(v_v_3399_);
v_l_3400_ = lean_ctor_get(v_x_3392_, 3);
lean_inc(v_l_3400_);
v_r_3401_ = lean_ctor_get(v_x_3392_, 4);
lean_inc(v_r_3401_);
lean_dec_ref_known(v_x_3392_, 5);
lean_inc_ref(v_todo_3390_);
v___x_3402_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3389_, v_todo_3390_, v_init_3391_, v_l_3400_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
if (lean_obj_tag(v___x_3402_) == 0)
{
lean_object* v_a_3403_; lean_object* v_fst_3404_; lean_object* v_base_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; 
v_a_3403_ = lean_ctor_get(v___x_3402_, 0);
lean_inc(v_a_3403_);
lean_dec_ref_known(v___x_3402_, 1);
v_fst_3404_ = lean_ctor_get(v_a_3403_, 0);
lean_inc_n(v_fst_3404_, 2);
v_base_3405_ = lean_ctor_get(v_cs_3389_, 0);
v___x_3406_ = lean_array_get_size(v_base_3405_);
v___x_3407_ = lean_unsigned_to_nat(1u);
v___x_3408_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3408_, 0, v_fst_3404_);
lean_ctor_set(v___x_3408_, 1, v___x_3406_);
lean_ctor_set(v___x_3408_, 2, v___x_3407_);
lean_inc_ref(v_todo_3390_);
v___x_3409_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_base_3405_, v_k_3398_, v_todo_3390_, v___x_3408_, v_a_3403_, v_fst_3404_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
lean_dec(v_fst_3404_);
lean_dec_ref_known(v___x_3408_, 3);
if (lean_obj_tag(v___x_3409_) == 0)
{
lean_object* v_a_3410_; lean_object* v_fst_3411_; lean_object* v_snd_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3431_; 
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
lean_inc(v_a_3410_);
lean_dec_ref_known(v___x_3409_, 1);
v_fst_3411_ = lean_ctor_get(v_a_3410_, 0);
v_snd_3412_ = lean_ctor_get(v_a_3410_, 1);
v_isSharedCheck_3431_ = !lean_is_exclusive(v_a_3410_);
if (v_isSharedCheck_3431_ == 0)
{
v___x_3414_ = v_a_3410_;
v_isShared_3415_ = v_isSharedCheck_3431_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_snd_3412_);
lean_inc(v_fst_3411_);
lean_dec(v_a_3410_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3431_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3416_; lean_object* v___x_3417_; 
v___x_3416_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3398_);
lean_dec(v_k_3398_);
lean_inc_ref(v_todo_3390_);
v___x_3417_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3416_, v_todo_3390_, v_v_3399_, v_snd_3412_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
if (lean_obj_tag(v___x_3417_) == 0)
{
lean_object* v_a_3418_; lean_object* v___x_3420_; 
v_a_3418_ = lean_ctor_get(v___x_3417_, 0);
lean_inc(v_a_3418_);
lean_dec_ref_known(v___x_3417_, 1);
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 1, v_a_3418_);
v___x_3420_ = v___x_3414_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3422_; 
v_reuseFailAlloc_3422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3422_, 0, v_fst_3411_);
lean_ctor_set(v_reuseFailAlloc_3422_, 1, v_a_3418_);
v___x_3420_ = v_reuseFailAlloc_3422_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
v_init_3391_ = v___x_3420_;
v_x_3392_ = v_r_3401_;
goto _start;
}
}
else
{
lean_object* v_a_3423_; lean_object* v___x_3425_; uint8_t v_isShared_3426_; uint8_t v_isSharedCheck_3430_; 
lean_del_object(v___x_3414_);
lean_dec(v_fst_3411_);
lean_dec(v_r_3401_);
lean_dec_ref(v_todo_3390_);
v_a_3423_ = lean_ctor_get(v___x_3417_, 0);
v_isSharedCheck_3430_ = !lean_is_exclusive(v___x_3417_);
if (v_isSharedCheck_3430_ == 0)
{
v___x_3425_ = v___x_3417_;
v_isShared_3426_ = v_isSharedCheck_3430_;
goto v_resetjp_3424_;
}
else
{
lean_inc(v_a_3423_);
lean_dec(v___x_3417_);
v___x_3425_ = lean_box(0);
v_isShared_3426_ = v_isSharedCheck_3430_;
goto v_resetjp_3424_;
}
v_resetjp_3424_:
{
lean_object* v___x_3428_; 
if (v_isShared_3426_ == 0)
{
v___x_3428_ = v___x_3425_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v_a_3423_);
v___x_3428_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
return v___x_3428_;
}
}
}
}
}
else
{
lean_dec(v_r_3401_);
lean_dec(v_v_3399_);
lean_dec(v_k_3398_);
lean_dec_ref(v_todo_3390_);
return v___x_3409_;
}
}
else
{
lean_dec(v_r_3401_);
lean_dec(v_v_3399_);
lean_dec(v_k_3398_);
lean_dec_ref(v_todo_3390_);
return v___x_3402_;
}
}
else
{
lean_object* v___x_3432_; 
lean_dec_ref(v_todo_3390_);
v___x_3432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3432_, 0, v_init_3391_);
return v___x_3432_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(lean_object* v_cs_3433_, lean_object* v_todo_3434_, lean_object* v_init_3435_, lean_object* v_x_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_){
_start:
{
if (lean_obj_tag(v_x_3436_) == 0)
{
lean_object* v_k_3442_; lean_object* v_v_3443_; lean_object* v_l_3444_; lean_object* v_r_3445_; lean_object* v___x_3446_; 
v_k_3442_ = lean_ctor_get(v_x_3436_, 1);
lean_inc(v_k_3442_);
v_v_3443_ = lean_ctor_get(v_x_3436_, 2);
lean_inc(v_v_3443_);
v_l_3444_ = lean_ctor_get(v_x_3436_, 3);
lean_inc(v_l_3444_);
v_r_3445_ = lean_ctor_get(v_x_3436_, 4);
lean_inc(v_r_3445_);
lean_dec_ref_known(v_x_3436_, 5);
lean_inc_ref(v_todo_3434_);
v___x_3446_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3433_, v_todo_3434_, v_init_3435_, v_l_3444_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
if (lean_obj_tag(v___x_3446_) == 0)
{
lean_object* v_a_3447_; lean_object* v_fst_3448_; lean_object* v_base_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; 
v_a_3447_ = lean_ctor_get(v___x_3446_, 0);
lean_inc(v_a_3447_);
lean_dec_ref_known(v___x_3446_, 1);
v_fst_3448_ = lean_ctor_get(v_a_3447_, 0);
lean_inc_n(v_fst_3448_, 2);
v_base_3449_ = lean_ctor_get(v_cs_3433_, 0);
v___x_3450_ = lean_array_get_size(v_base_3449_);
v___x_3451_ = lean_unsigned_to_nat(1u);
v___x_3452_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3452_, 0, v_fst_3448_);
lean_ctor_set(v___x_3452_, 1, v___x_3450_);
lean_ctor_set(v___x_3452_, 2, v___x_3451_);
lean_inc_ref(v_todo_3434_);
v___x_3453_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_base_3449_, v_k_3442_, v_todo_3434_, v___x_3452_, v_a_3447_, v_fst_3448_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
lean_dec(v_fst_3448_);
lean_dec_ref_known(v___x_3452_, 3);
if (lean_obj_tag(v___x_3453_) == 0)
{
lean_object* v_a_3454_; lean_object* v_fst_3455_; lean_object* v_snd_3456_; lean_object* v___x_3458_; uint8_t v_isShared_3459_; uint8_t v_isSharedCheck_3475_; 
v_a_3454_ = lean_ctor_get(v___x_3453_, 0);
lean_inc(v_a_3454_);
lean_dec_ref_known(v___x_3453_, 1);
v_fst_3455_ = lean_ctor_get(v_a_3454_, 0);
v_snd_3456_ = lean_ctor_get(v_a_3454_, 1);
v_isSharedCheck_3475_ = !lean_is_exclusive(v_a_3454_);
if (v_isSharedCheck_3475_ == 0)
{
v___x_3458_ = v_a_3454_;
v_isShared_3459_ = v_isSharedCheck_3475_;
goto v_resetjp_3457_;
}
else
{
lean_inc(v_snd_3456_);
lean_inc(v_fst_3455_);
lean_dec(v_a_3454_);
v___x_3458_ = lean_box(0);
v_isShared_3459_ = v_isSharedCheck_3475_;
goto v_resetjp_3457_;
}
v_resetjp_3457_:
{
lean_object* v___x_3460_; lean_object* v___x_3461_; 
v___x_3460_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3442_);
lean_dec(v_k_3442_);
lean_inc_ref(v_todo_3434_);
v___x_3461_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3460_, v_todo_3434_, v_v_3443_, v_snd_3456_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
if (lean_obj_tag(v___x_3461_) == 0)
{
lean_object* v_a_3462_; lean_object* v___x_3464_; 
v_a_3462_ = lean_ctor_get(v___x_3461_, 0);
lean_inc(v_a_3462_);
lean_dec_ref_known(v___x_3461_, 1);
if (v_isShared_3459_ == 0)
{
lean_ctor_set(v___x_3458_, 1, v_a_3462_);
v___x_3464_ = v___x_3458_;
goto v_reusejp_3463_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_fst_3455_);
lean_ctor_set(v_reuseFailAlloc_3466_, 1, v_a_3462_);
v___x_3464_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3463_;
}
v_reusejp_3463_:
{
lean_object* v___x_3465_; 
v___x_3465_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3433_, v_todo_3434_, v___x_3464_, v_r_3445_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
return v___x_3465_;
}
}
else
{
lean_object* v_a_3467_; lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3474_; 
lean_del_object(v___x_3458_);
lean_dec(v_fst_3455_);
lean_dec(v_r_3445_);
lean_dec_ref(v_todo_3434_);
v_a_3467_ = lean_ctor_get(v___x_3461_, 0);
v_isSharedCheck_3474_ = !lean_is_exclusive(v___x_3461_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3469_ = v___x_3461_;
v_isShared_3470_ = v_isSharedCheck_3474_;
goto v_resetjp_3468_;
}
else
{
lean_inc(v_a_3467_);
lean_dec(v___x_3461_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3474_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___x_3472_; 
if (v_isShared_3470_ == 0)
{
v___x_3472_ = v___x_3469_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v_a_3467_);
v___x_3472_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
return v___x_3472_;
}
}
}
}
}
else
{
lean_dec(v_r_3445_);
lean_dec(v_v_3443_);
lean_dec(v_k_3442_);
lean_dec_ref(v_todo_3434_);
return v___x_3453_;
}
}
else
{
lean_dec(v_r_3445_);
lean_dec(v_v_3443_);
lean_dec(v_k_3442_);
lean_dec_ref(v_todo_3434_);
return v___x_3446_;
}
}
else
{
lean_object* v___x_3476_; 
lean_dec_ref(v_todo_3434_);
v___x_3476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3476_, 0, v_init_3435_);
return v___x_3476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object* v_todo_3477_, lean_object* v_init_3478_, lean_object* v_cs_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
lean_object* v_base_3485_; lean_object* v_updates_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; 
v_base_3485_ = lean_ctor_get(v_cs_3479_, 0);
lean_inc_ref(v_base_3485_);
v_updates_3486_ = lean_ctor_get(v_cs_3479_, 1);
lean_inc(v_updates_3486_);
v___x_3487_ = lean_unsigned_to_nat(0u);
v___x_3488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3488_, 0, v___x_3487_);
lean_ctor_set(v___x_3488_, 1, v_init_3478_);
lean_inc_ref(v_todo_3477_);
v___x_3489_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_3479_, v_todo_3477_, v___x_3488_, v_updates_3486_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_);
lean_dec_ref(v_cs_3479_);
if (lean_obj_tag(v___x_3489_) == 0)
{
lean_object* v_a_3490_; lean_object* v___x_3492_; uint8_t v_isShared_3493_; uint8_t v_isSharedCheck_3504_; 
v_a_3490_ = lean_ctor_get(v___x_3489_, 0);
v_isSharedCheck_3504_ = !lean_is_exclusive(v___x_3489_);
if (v_isSharedCheck_3504_ == 0)
{
v___x_3492_ = v___x_3489_;
v_isShared_3493_ = v_isSharedCheck_3504_;
goto v_resetjp_3491_;
}
else
{
lean_inc(v_a_3490_);
lean_dec(v___x_3489_);
v___x_3492_ = lean_box(0);
v_isShared_3493_ = v_isSharedCheck_3504_;
goto v_resetjp_3491_;
}
v_resetjp_3491_:
{
lean_object* v_fst_3494_; lean_object* v_snd_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; 
v_fst_3494_ = lean_ctor_get(v_a_3490_, 0);
lean_inc(v_fst_3494_);
v_snd_3495_ = lean_ctor_get(v_a_3490_, 1);
lean_inc(v_snd_3495_);
lean_dec(v_a_3490_);
v___x_3496_ = lean_array_get_size(v_base_3485_);
v___x_3497_ = lean_nat_dec_lt(v_fst_3494_, v___x_3496_);
if (v___x_3497_ == 0)
{
lean_object* v___x_3499_; 
lean_dec(v_fst_3494_);
lean_dec_ref(v_base_3485_);
lean_dec_ref(v_todo_3477_);
if (v_isShared_3493_ == 0)
{
lean_ctor_set(v___x_3492_, 0, v_snd_3495_);
v___x_3499_ = v___x_3492_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v_snd_3495_);
v___x_3499_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
return v___x_3499_;
}
}
else
{
size_t v___x_3501_; size_t v___x_3502_; lean_object* v___x_3503_; 
lean_del_object(v___x_3492_);
v___x_3501_ = lean_usize_of_nat(v_fst_3494_);
lean_dec(v_fst_3494_);
v___x_3502_ = lean_usize_of_nat(v___x_3496_);
v___x_3503_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3477_, v_base_3485_, v___x_3501_, v___x_3502_, v_snd_3495_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_);
lean_dec_ref(v_base_3485_);
return v___x_3503_;
}
}
}
else
{
lean_object* v_a_3505_; lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3512_; 
lean_dec_ref(v_base_3485_);
lean_dec_ref(v_todo_3477_);
v_a_3505_ = lean_ctor_get(v___x_3489_, 0);
v_isSharedCheck_3512_ = !lean_is_exclusive(v___x_3489_);
if (v_isSharedCheck_3512_ == 0)
{
v___x_3507_ = v___x_3489_;
v_isShared_3508_ = v_isSharedCheck_3512_;
goto v_resetjp_3506_;
}
else
{
lean_inc(v_a_3505_);
lean_dec(v___x_3489_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3512_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
lean_object* v___x_3510_; 
if (v_isShared_3508_ == 0)
{
v___x_3510_ = v___x_3507_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v_a_3505_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(lean_object* v_n_3513_, lean_object* v_todo_3514_, lean_object* v_as_3515_, size_t v_i_3516_, size_t v_stop_3517_, lean_object* v_b_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_){
_start:
{
uint8_t v___x_3524_; 
v___x_3524_ = lean_usize_dec_eq(v_i_3516_, v_stop_3517_);
if (v___x_3524_ == 0)
{
lean_object* v___x_3525_; lean_object* v_fst_3526_; lean_object* v_snd_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3525_ = lean_array_uget_borrowed(v_as_3515_, v_i_3516_);
v_fst_3526_ = lean_ctor_get(v___x_3525_, 0);
v_snd_3527_ = lean_ctor_get(v___x_3525_, 1);
v___x_3528_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3526_);
v___x_3529_ = lean_nat_add(v_n_3513_, v___x_3528_);
lean_dec(v___x_3528_);
lean_inc(v_snd_3527_);
lean_inc_ref(v_todo_3514_);
v___x_3530_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3529_, v_todo_3514_, v_snd_3527_, v_b_3518_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_);
if (lean_obj_tag(v___x_3530_) == 0)
{
lean_object* v_a_3531_; size_t v___x_3532_; size_t v___x_3533_; 
v_a_3531_ = lean_ctor_get(v___x_3530_, 0);
lean_inc(v_a_3531_);
lean_dec_ref_known(v___x_3530_, 1);
v___x_3532_ = ((size_t)1ULL);
v___x_3533_ = lean_usize_add(v_i_3516_, v___x_3532_);
v_i_3516_ = v___x_3533_;
v_b_3518_ = v_a_3531_;
goto _start;
}
else
{
lean_dec_ref(v_todo_3514_);
return v___x_3530_;
}
}
else
{
lean_object* v___x_3535_; 
lean_dec_ref(v_todo_3514_);
v___x_3535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3535_, 0, v_b_3518_);
return v___x_3535_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(lean_object* v_n_3536_, lean_object* v_todo_3537_, lean_object* v_as_3538_, size_t v_i_3539_, size_t v_stop_3540_, lean_object* v_b_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_){
_start:
{
uint8_t v___x_3547_; 
v___x_3547_ = lean_usize_dec_eq(v_i_3539_, v_stop_3540_);
if (v___x_3547_ == 0)
{
lean_object* v___x_3548_; lean_object* v_fst_3549_; lean_object* v_snd_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; 
v___x_3548_ = lean_array_uget_borrowed(v_as_3538_, v_i_3539_);
v_fst_3549_ = lean_ctor_get(v___x_3548_, 0);
v_snd_3550_ = lean_ctor_get(v___x_3548_, 1);
v___x_3551_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3549_);
v___x_3552_ = lean_nat_add(v_n_3536_, v___x_3551_);
lean_dec(v___x_3551_);
lean_inc(v_snd_3550_);
lean_inc_ref(v_todo_3537_);
v___x_3553_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3552_, v_todo_3537_, v_snd_3550_, v_b_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_);
if (lean_obj_tag(v___x_3553_) == 0)
{
lean_object* v_a_3554_; size_t v___x_3555_; size_t v___x_3556_; lean_object* v___x_3557_; 
v_a_3554_ = lean_ctor_get(v___x_3553_, 0);
lean_inc(v_a_3554_);
lean_dec_ref_known(v___x_3553_, 1);
v___x_3555_ = ((size_t)1ULL);
v___x_3556_ = lean_usize_add(v_i_3539_, v___x_3555_);
v___x_3557_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_3536_, v_todo_3537_, v_as_3538_, v___x_3556_, v_stop_3540_, v_a_3554_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_);
return v___x_3557_;
}
else
{
lean_dec_ref(v_todo_3537_);
return v___x_3553_;
}
}
else
{
lean_object* v___x_3558_; 
lean_dec_ref(v_todo_3537_);
v___x_3558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3558_, 0, v_b_3541_);
return v___x_3558_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(lean_object* v___x_3559_, lean_object* v_k_3560_, lean_object* v_n_3561_, lean_object* v_todo_3562_, lean_object* v_range_3563_, lean_object* v_b_3564_, lean_object* v_i_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_){
_start:
{
lean_object* v_stop_3571_; lean_object* v_step_3572_; uint8_t v___x_3573_; 
v_stop_3571_ = lean_ctor_get(v_range_3563_, 1);
v_step_3572_ = lean_ctor_get(v_range_3563_, 2);
v___x_3573_ = lean_nat_dec_lt(v_i_3565_, v_stop_3571_);
if (v___x_3573_ == 0)
{
lean_object* v___x_3574_; 
lean_dec(v_i_3565_);
lean_dec_ref(v_todo_3562_);
v___x_3574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3574_, 0, v_b_3564_);
return v___x_3574_;
}
else
{
lean_object* v___x_3575_; lean_object* v_fst_3576_; lean_object* v_snd_3577_; lean_object* v_fst_3578_; lean_object* v_snd_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3612_; 
v___x_3575_ = lean_array_fget_borrowed(v___x_3559_, v_i_3565_);
v_fst_3576_ = lean_ctor_get(v___x_3575_, 0);
v_snd_3577_ = lean_ctor_get(v___x_3575_, 1);
v_fst_3578_ = lean_ctor_get(v_b_3564_, 0);
v_snd_3579_ = lean_ctor_get(v_b_3564_, 1);
v_isSharedCheck_3612_ = !lean_is_exclusive(v_b_3564_);
if (v_isSharedCheck_3612_ == 0)
{
v___x_3581_ = v_b_3564_;
v_isShared_3582_ = v_isSharedCheck_3612_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_snd_3579_);
lean_inc(v_fst_3578_);
lean_dec(v_b_3564_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3612_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
uint8_t v___x_3583_; 
v___x_3583_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_3560_, v_fst_3576_);
if (v___x_3583_ == 0)
{
lean_object* v___x_3584_; lean_object* v_i_3585_; uint8_t v___x_3586_; 
lean_dec(v_fst_3578_);
v___x_3584_ = lean_unsigned_to_nat(1u);
v_i_3585_ = lean_nat_add(v_i_3565_, v___x_3584_);
v___x_3586_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3560_, v_fst_3576_);
if (v___x_3586_ == 0)
{
lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; 
v___x_3587_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3576_);
v___x_3588_ = lean_nat_add(v_n_3561_, v___x_3587_);
lean_dec(v___x_3587_);
lean_inc(v_snd_3577_);
lean_inc_ref(v_todo_3562_);
v___x_3589_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3588_, v_todo_3562_, v_snd_3577_, v_snd_3579_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_);
if (lean_obj_tag(v___x_3589_) == 0)
{
lean_object* v_a_3590_; lean_object* v___x_3592_; 
v_a_3590_ = lean_ctor_get(v___x_3589_, 0);
lean_inc(v_a_3590_);
lean_dec_ref_known(v___x_3589_, 1);
if (v_isShared_3582_ == 0)
{
lean_ctor_set(v___x_3581_, 1, v_a_3590_);
lean_ctor_set(v___x_3581_, 0, v_i_3585_);
v___x_3592_ = v___x_3581_;
goto v_reusejp_3591_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_i_3585_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v_a_3590_);
v___x_3592_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3591_;
}
v_reusejp_3591_:
{
lean_object* v___x_3593_; 
v___x_3593_ = lean_nat_add(v_i_3565_, v_step_3572_);
lean_dec(v_i_3565_);
v_b_3564_ = v___x_3592_;
v_i_3565_ = v___x_3593_;
goto _start;
}
}
else
{
lean_object* v_a_3596_; lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3603_; 
lean_dec(v_i_3585_);
lean_del_object(v___x_3581_);
lean_dec(v_i_3565_);
lean_dec_ref(v_todo_3562_);
v_a_3596_ = lean_ctor_get(v___x_3589_, 0);
v_isSharedCheck_3603_ = !lean_is_exclusive(v___x_3589_);
if (v_isSharedCheck_3603_ == 0)
{
v___x_3598_ = v___x_3589_;
v_isShared_3599_ = v_isSharedCheck_3603_;
goto v_resetjp_3597_;
}
else
{
lean_inc(v_a_3596_);
lean_dec(v___x_3589_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3603_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
lean_object* v___x_3601_; 
if (v_isShared_3599_ == 0)
{
v___x_3601_ = v___x_3598_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v_a_3596_);
v___x_3601_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
return v___x_3601_;
}
}
}
}
else
{
lean_object* v___x_3605_; 
lean_dec(v_i_3565_);
lean_dec_ref(v_todo_3562_);
if (v_isShared_3582_ == 0)
{
lean_ctor_set(v___x_3581_, 0, v_i_3585_);
v___x_3605_ = v___x_3581_;
goto v_reusejp_3604_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v_i_3585_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v_snd_3579_);
v___x_3605_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3604_;
}
v_reusejp_3604_:
{
lean_object* v___x_3606_; 
v___x_3606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3606_, 0, v___x_3605_);
return v___x_3606_;
}
}
}
else
{
lean_object* v___x_3609_; 
lean_dec(v_i_3565_);
lean_dec_ref(v_todo_3562_);
if (v_isShared_3582_ == 0)
{
v___x_3609_ = v___x_3581_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v_fst_3578_);
lean_ctor_set(v_reuseFailAlloc_3611_, 1, v_snd_3579_);
v___x_3609_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
lean_object* v___x_3610_; 
v___x_3610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3610_, 0, v___x_3609_);
return v___x_3610_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(lean_object* v___x_3613_, lean_object* v_k_3614_, lean_object* v_n_3615_, lean_object* v_todo_3616_, lean_object* v_range_3617_, lean_object* v_b_3618_, lean_object* v_i_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v_stop_3625_; lean_object* v_step_3626_; uint8_t v___x_3627_; 
v_stop_3625_ = lean_ctor_get(v_range_3617_, 1);
v_step_3626_ = lean_ctor_get(v_range_3617_, 2);
v___x_3627_ = lean_nat_dec_lt(v_i_3619_, v_stop_3625_);
if (v___x_3627_ == 0)
{
lean_object* v___x_3628_; 
lean_dec_ref(v_todo_3616_);
v___x_3628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3628_, 0, v_b_3618_);
return v___x_3628_;
}
else
{
lean_object* v___x_3629_; lean_object* v_fst_3630_; lean_object* v_snd_3631_; lean_object* v_fst_3632_; lean_object* v_snd_3633_; lean_object* v___x_3635_; uint8_t v_isShared_3636_; uint8_t v_isSharedCheck_3666_; 
v___x_3629_ = lean_array_fget_borrowed(v___x_3613_, v_i_3619_);
v_fst_3630_ = lean_ctor_get(v___x_3629_, 0);
v_snd_3631_ = lean_ctor_get(v___x_3629_, 1);
v_fst_3632_ = lean_ctor_get(v_b_3618_, 0);
v_snd_3633_ = lean_ctor_get(v_b_3618_, 1);
v_isSharedCheck_3666_ = !lean_is_exclusive(v_b_3618_);
if (v_isSharedCheck_3666_ == 0)
{
v___x_3635_ = v_b_3618_;
v_isShared_3636_ = v_isSharedCheck_3666_;
goto v_resetjp_3634_;
}
else
{
lean_inc(v_snd_3633_);
lean_inc(v_fst_3632_);
lean_dec(v_b_3618_);
v___x_3635_ = lean_box(0);
v_isShared_3636_ = v_isSharedCheck_3666_;
goto v_resetjp_3634_;
}
v_resetjp_3634_:
{
uint8_t v___x_3637_; 
v___x_3637_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_3614_, v_fst_3630_);
if (v___x_3637_ == 0)
{
lean_object* v___x_3638_; lean_object* v_i_3639_; uint8_t v___x_3640_; 
lean_dec(v_fst_3632_);
v___x_3638_ = lean_unsigned_to_nat(1u);
v_i_3639_ = lean_nat_add(v_i_3619_, v___x_3638_);
v___x_3640_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3614_, v_fst_3630_);
if (v___x_3640_ == 0)
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; 
v___x_3641_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3630_);
v___x_3642_ = lean_nat_add(v_n_3615_, v___x_3641_);
lean_dec(v___x_3641_);
lean_inc(v_snd_3631_);
lean_inc_ref(v_todo_3616_);
v___x_3643_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3642_, v_todo_3616_, v_snd_3631_, v_snd_3633_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_);
if (lean_obj_tag(v___x_3643_) == 0)
{
lean_object* v_a_3644_; lean_object* v___x_3646_; 
v_a_3644_ = lean_ctor_get(v___x_3643_, 0);
lean_inc(v_a_3644_);
lean_dec_ref_known(v___x_3643_, 1);
if (v_isShared_3636_ == 0)
{
lean_ctor_set(v___x_3635_, 1, v_a_3644_);
lean_ctor_set(v___x_3635_, 0, v_i_3639_);
v___x_3646_ = v___x_3635_;
goto v_reusejp_3645_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v_i_3639_);
lean_ctor_set(v_reuseFailAlloc_3649_, 1, v_a_3644_);
v___x_3646_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3645_;
}
v_reusejp_3645_:
{
lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3647_ = lean_nat_add(v_i_3619_, v_step_3626_);
v___x_3648_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_3613_, v_k_3614_, v_n_3615_, v_todo_3616_, v_range_3617_, v___x_3646_, v___x_3647_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_);
return v___x_3648_;
}
}
else
{
lean_object* v_a_3650_; lean_object* v___x_3652_; uint8_t v_isShared_3653_; uint8_t v_isSharedCheck_3657_; 
lean_dec(v_i_3639_);
lean_del_object(v___x_3635_);
lean_dec_ref(v_todo_3616_);
v_a_3650_ = lean_ctor_get(v___x_3643_, 0);
v_isSharedCheck_3657_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3657_ == 0)
{
v___x_3652_ = v___x_3643_;
v_isShared_3653_ = v_isSharedCheck_3657_;
goto v_resetjp_3651_;
}
else
{
lean_inc(v_a_3650_);
lean_dec(v___x_3643_);
v___x_3652_ = lean_box(0);
v_isShared_3653_ = v_isSharedCheck_3657_;
goto v_resetjp_3651_;
}
v_resetjp_3651_:
{
lean_object* v___x_3655_; 
if (v_isShared_3653_ == 0)
{
v___x_3655_ = v___x_3652_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3656_; 
v_reuseFailAlloc_3656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3656_, 0, v_a_3650_);
v___x_3655_ = v_reuseFailAlloc_3656_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
return v___x_3655_;
}
}
}
}
else
{
lean_object* v___x_3659_; 
lean_dec_ref(v_todo_3616_);
if (v_isShared_3636_ == 0)
{
lean_ctor_set(v___x_3635_, 0, v_i_3639_);
v___x_3659_ = v___x_3635_;
goto v_reusejp_3658_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v_i_3639_);
lean_ctor_set(v_reuseFailAlloc_3661_, 1, v_snd_3633_);
v___x_3659_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3658_;
}
v_reusejp_3658_:
{
lean_object* v___x_3660_; 
v___x_3660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3660_, 0, v___x_3659_);
return v___x_3660_;
}
}
}
else
{
lean_object* v___x_3663_; 
lean_dec_ref(v_todo_3616_);
if (v_isShared_3636_ == 0)
{
v___x_3663_ = v___x_3635_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_fst_3632_);
lean_ctor_set(v_reuseFailAlloc_3665_, 1, v_snd_3633_);
v___x_3663_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
lean_object* v___x_3664_; 
v___x_3664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3664_, 0, v___x_3663_);
return v___x_3664_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(lean_object* v_cs_3667_, lean_object* v_n_3668_, lean_object* v_todo_3669_, lean_object* v_init_3670_, lean_object* v_x_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_){
_start:
{
if (lean_obj_tag(v_x_3671_) == 0)
{
lean_object* v_k_3677_; lean_object* v_v_3678_; lean_object* v_l_3679_; lean_object* v_r_3680_; lean_object* v___x_3681_; 
v_k_3677_ = lean_ctor_get(v_x_3671_, 1);
lean_inc(v_k_3677_);
v_v_3678_ = lean_ctor_get(v_x_3671_, 2);
lean_inc(v_v_3678_);
v_l_3679_ = lean_ctor_get(v_x_3671_, 3);
lean_inc(v_l_3679_);
v_r_3680_ = lean_ctor_get(v_x_3671_, 4);
lean_inc(v_r_3680_);
lean_dec_ref_known(v_x_3671_, 5);
lean_inc_ref(v_todo_3669_);
v___x_3681_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3667_, v_n_3668_, v_todo_3669_, v_init_3670_, v_l_3679_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_);
if (lean_obj_tag(v___x_3681_) == 0)
{
lean_object* v_a_3682_; lean_object* v_fst_3683_; lean_object* v_base_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v_a_3682_ = lean_ctor_get(v___x_3681_, 0);
lean_inc(v_a_3682_);
lean_dec_ref_known(v___x_3681_, 1);
v_fst_3683_ = lean_ctor_get(v_a_3682_, 0);
lean_inc_n(v_fst_3683_, 2);
v_base_3684_ = lean_ctor_get(v_cs_3667_, 0);
v___x_3685_ = lean_array_get_size(v_base_3684_);
v___x_3686_ = lean_unsigned_to_nat(1u);
v___x_3687_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3687_, 0, v_fst_3683_);
lean_ctor_set(v___x_3687_, 1, v___x_3685_);
lean_ctor_set(v___x_3687_, 2, v___x_3686_);
lean_inc_ref(v_todo_3669_);
v___x_3688_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v_base_3684_, v_k_3677_, v_n_3668_, v_todo_3669_, v___x_3687_, v_a_3682_, v_fst_3683_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_);
lean_dec(v_fst_3683_);
lean_dec_ref_known(v___x_3687_, 3);
if (lean_obj_tag(v___x_3688_) == 0)
{
lean_object* v_a_3689_; lean_object* v_fst_3690_; lean_object* v_snd_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3711_; 
v_a_3689_ = lean_ctor_get(v___x_3688_, 0);
lean_inc(v_a_3689_);
lean_dec_ref_known(v___x_3688_, 1);
v_fst_3690_ = lean_ctor_get(v_a_3689_, 0);
v_snd_3691_ = lean_ctor_get(v_a_3689_, 1);
v_isSharedCheck_3711_ = !lean_is_exclusive(v_a_3689_);
if (v_isSharedCheck_3711_ == 0)
{
v___x_3693_ = v_a_3689_;
v_isShared_3694_ = v_isSharedCheck_3711_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_snd_3691_);
lean_inc(v_fst_3690_);
lean_dec(v_a_3689_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3711_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3695_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3677_);
lean_dec(v_k_3677_);
v___x_3696_ = lean_nat_add(v_n_3668_, v___x_3695_);
lean_dec(v___x_3695_);
lean_inc_ref(v_todo_3669_);
v___x_3697_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3696_, v_todo_3669_, v_v_3678_, v_snd_3691_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_);
if (lean_obj_tag(v___x_3697_) == 0)
{
lean_object* v_a_3698_; lean_object* v___x_3700_; 
v_a_3698_ = lean_ctor_get(v___x_3697_, 0);
lean_inc(v_a_3698_);
lean_dec_ref_known(v___x_3697_, 1);
if (v_isShared_3694_ == 0)
{
lean_ctor_set(v___x_3693_, 1, v_a_3698_);
v___x_3700_ = v___x_3693_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3702_; 
v_reuseFailAlloc_3702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3702_, 0, v_fst_3690_);
lean_ctor_set(v_reuseFailAlloc_3702_, 1, v_a_3698_);
v___x_3700_ = v_reuseFailAlloc_3702_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
v_init_3670_ = v___x_3700_;
v_x_3671_ = v_r_3680_;
goto _start;
}
}
else
{
lean_object* v_a_3703_; lean_object* v___x_3705_; uint8_t v_isShared_3706_; uint8_t v_isSharedCheck_3710_; 
lean_del_object(v___x_3693_);
lean_dec(v_fst_3690_);
lean_dec(v_r_3680_);
lean_dec_ref(v_todo_3669_);
v_a_3703_ = lean_ctor_get(v___x_3697_, 0);
v_isSharedCheck_3710_ = !lean_is_exclusive(v___x_3697_);
if (v_isSharedCheck_3710_ == 0)
{
v___x_3705_ = v___x_3697_;
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
else
{
lean_inc(v_a_3703_);
lean_dec(v___x_3697_);
v___x_3705_ = lean_box(0);
v_isShared_3706_ = v_isSharedCheck_3710_;
goto v_resetjp_3704_;
}
v_resetjp_3704_:
{
lean_object* v___x_3708_; 
if (v_isShared_3706_ == 0)
{
v___x_3708_ = v___x_3705_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_a_3703_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
return v___x_3708_;
}
}
}
}
}
else
{
lean_dec(v_r_3680_);
lean_dec(v_v_3678_);
lean_dec(v_k_3677_);
lean_dec_ref(v_todo_3669_);
return v___x_3688_;
}
}
else
{
lean_dec(v_r_3680_);
lean_dec(v_v_3678_);
lean_dec(v_k_3677_);
lean_dec_ref(v_todo_3669_);
return v___x_3681_;
}
}
else
{
lean_object* v___x_3712_; 
lean_dec_ref(v_todo_3669_);
v___x_3712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3712_, 0, v_init_3670_);
return v___x_3712_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(lean_object* v_cs_3713_, lean_object* v_n_3714_, lean_object* v_todo_3715_, lean_object* v_init_3716_, lean_object* v_x_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
if (lean_obj_tag(v_x_3717_) == 0)
{
lean_object* v_k_3723_; lean_object* v_v_3724_; lean_object* v_l_3725_; lean_object* v_r_3726_; lean_object* v___x_3727_; 
v_k_3723_ = lean_ctor_get(v_x_3717_, 1);
lean_inc(v_k_3723_);
v_v_3724_ = lean_ctor_get(v_x_3717_, 2);
lean_inc(v_v_3724_);
v_l_3725_ = lean_ctor_get(v_x_3717_, 3);
lean_inc(v_l_3725_);
v_r_3726_ = lean_ctor_get(v_x_3717_, 4);
lean_inc(v_r_3726_);
lean_dec_ref_known(v_x_3717_, 5);
lean_inc_ref(v_todo_3715_);
v___x_3727_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3713_, v_n_3714_, v_todo_3715_, v_init_3716_, v_l_3725_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
if (lean_obj_tag(v___x_3727_) == 0)
{
lean_object* v_a_3728_; lean_object* v_fst_3729_; lean_object* v_base_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; 
v_a_3728_ = lean_ctor_get(v___x_3727_, 0);
lean_inc(v_a_3728_);
lean_dec_ref_known(v___x_3727_, 1);
v_fst_3729_ = lean_ctor_get(v_a_3728_, 0);
lean_inc_n(v_fst_3729_, 2);
v_base_3730_ = lean_ctor_get(v_cs_3713_, 0);
v___x_3731_ = lean_array_get_size(v_base_3730_);
v___x_3732_ = lean_unsigned_to_nat(1u);
v___x_3733_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3733_, 0, v_fst_3729_);
lean_ctor_set(v___x_3733_, 1, v___x_3731_);
lean_ctor_set(v___x_3733_, 2, v___x_3732_);
lean_inc_ref(v_todo_3715_);
v___x_3734_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v_base_3730_, v_k_3723_, v_n_3714_, v_todo_3715_, v___x_3733_, v_a_3728_, v_fst_3729_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
lean_dec(v_fst_3729_);
lean_dec_ref_known(v___x_3733_, 3);
if (lean_obj_tag(v___x_3734_) == 0)
{
lean_object* v_a_3735_; lean_object* v_fst_3736_; lean_object* v_snd_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3757_; 
v_a_3735_ = lean_ctor_get(v___x_3734_, 0);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3734_, 1);
v_fst_3736_ = lean_ctor_get(v_a_3735_, 0);
v_snd_3737_ = lean_ctor_get(v_a_3735_, 1);
v_isSharedCheck_3757_ = !lean_is_exclusive(v_a_3735_);
if (v_isSharedCheck_3757_ == 0)
{
v___x_3739_ = v_a_3735_;
v_isShared_3740_ = v_isSharedCheck_3757_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_snd_3737_);
lean_inc(v_fst_3736_);
lean_dec(v_a_3735_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3757_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v___x_3741_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3723_);
lean_dec(v_k_3723_);
v___x_3742_ = lean_nat_add(v_n_3714_, v___x_3741_);
lean_dec(v___x_3741_);
lean_inc_ref(v_todo_3715_);
v___x_3743_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3742_, v_todo_3715_, v_v_3724_, v_snd_3737_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
if (lean_obj_tag(v___x_3743_) == 0)
{
lean_object* v_a_3744_; lean_object* v___x_3746_; 
v_a_3744_ = lean_ctor_get(v___x_3743_, 0);
lean_inc(v_a_3744_);
lean_dec_ref_known(v___x_3743_, 1);
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 1, v_a_3744_);
v___x_3746_ = v___x_3739_;
goto v_reusejp_3745_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v_fst_3736_);
lean_ctor_set(v_reuseFailAlloc_3748_, 1, v_a_3744_);
v___x_3746_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3745_;
}
v_reusejp_3745_:
{
lean_object* v___x_3747_; 
v___x_3747_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3713_, v_n_3714_, v_todo_3715_, v___x_3746_, v_r_3726_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
return v___x_3747_;
}
}
else
{
lean_object* v_a_3749_; lean_object* v___x_3751_; uint8_t v_isShared_3752_; uint8_t v_isSharedCheck_3756_; 
lean_del_object(v___x_3739_);
lean_dec(v_fst_3736_);
lean_dec(v_r_3726_);
lean_dec_ref(v_todo_3715_);
v_a_3749_ = lean_ctor_get(v___x_3743_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v___x_3743_);
if (v_isSharedCheck_3756_ == 0)
{
v___x_3751_ = v___x_3743_;
v_isShared_3752_ = v_isSharedCheck_3756_;
goto v_resetjp_3750_;
}
else
{
lean_inc(v_a_3749_);
lean_dec(v___x_3743_);
v___x_3751_ = lean_box(0);
v_isShared_3752_ = v_isSharedCheck_3756_;
goto v_resetjp_3750_;
}
v_resetjp_3750_:
{
lean_object* v___x_3754_; 
if (v_isShared_3752_ == 0)
{
v___x_3754_ = v___x_3751_;
goto v_reusejp_3753_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v_a_3749_);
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
}
else
{
lean_dec(v_r_3726_);
lean_dec(v_v_3724_);
lean_dec(v_k_3723_);
lean_dec_ref(v_todo_3715_);
return v___x_3734_;
}
}
else
{
lean_dec(v_r_3726_);
lean_dec(v_v_3724_);
lean_dec(v_k_3723_);
lean_dec_ref(v_todo_3715_);
return v___x_3727_;
}
}
else
{
lean_object* v___x_3758_; 
lean_dec_ref(v_todo_3715_);
v___x_3758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3758_, 0, v_init_3716_);
return v___x_3758_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(lean_object* v_n_3759_, lean_object* v_todo_3760_, lean_object* v_init_3761_, lean_object* v_cs_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_){
_start:
{
lean_object* v_base_3768_; lean_object* v_updates_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; 
v_base_3768_ = lean_ctor_get(v_cs_3762_, 0);
lean_inc_ref(v_base_3768_);
v_updates_3769_ = lean_ctor_get(v_cs_3762_, 1);
lean_inc(v_updates_3769_);
v___x_3770_ = lean_unsigned_to_nat(0u);
v___x_3771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3771_, 0, v___x_3770_);
lean_ctor_set(v___x_3771_, 1, v_init_3761_);
lean_inc_ref(v_todo_3760_);
v___x_3772_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_3762_, v_n_3759_, v_todo_3760_, v___x_3771_, v_updates_3769_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_);
lean_dec_ref(v_cs_3762_);
if (lean_obj_tag(v___x_3772_) == 0)
{
lean_object* v_a_3773_; lean_object* v___x_3775_; uint8_t v_isShared_3776_; uint8_t v_isSharedCheck_3787_; 
v_a_3773_ = lean_ctor_get(v___x_3772_, 0);
v_isSharedCheck_3787_ = !lean_is_exclusive(v___x_3772_);
if (v_isSharedCheck_3787_ == 0)
{
v___x_3775_ = v___x_3772_;
v_isShared_3776_ = v_isSharedCheck_3787_;
goto v_resetjp_3774_;
}
else
{
lean_inc(v_a_3773_);
lean_dec(v___x_3772_);
v___x_3775_ = lean_box(0);
v_isShared_3776_ = v_isSharedCheck_3787_;
goto v_resetjp_3774_;
}
v_resetjp_3774_:
{
lean_object* v_fst_3777_; lean_object* v_snd_3778_; lean_object* v___x_3779_; uint8_t v___x_3780_; 
v_fst_3777_ = lean_ctor_get(v_a_3773_, 0);
lean_inc(v_fst_3777_);
v_snd_3778_ = lean_ctor_get(v_a_3773_, 1);
lean_inc(v_snd_3778_);
lean_dec(v_a_3773_);
v___x_3779_ = lean_array_get_size(v_base_3768_);
v___x_3780_ = lean_nat_dec_lt(v_fst_3777_, v___x_3779_);
if (v___x_3780_ == 0)
{
lean_object* v___x_3782_; 
lean_dec(v_fst_3777_);
lean_dec_ref(v_base_3768_);
lean_dec_ref(v_todo_3760_);
if (v_isShared_3776_ == 0)
{
lean_ctor_set(v___x_3775_, 0, v_snd_3778_);
v___x_3782_ = v___x_3775_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v_snd_3778_);
v___x_3782_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
return v___x_3782_;
}
}
else
{
size_t v___x_3784_; size_t v___x_3785_; lean_object* v___x_3786_; 
lean_del_object(v___x_3775_);
v___x_3784_ = lean_usize_of_nat(v_fst_3777_);
lean_dec(v_fst_3777_);
v___x_3785_ = lean_usize_of_nat(v___x_3779_);
v___x_3786_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3759_, v_todo_3760_, v_base_3768_, v___x_3784_, v___x_3785_, v_snd_3778_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_);
lean_dec_ref(v_base_3768_);
return v___x_3786_;
}
}
}
else
{
lean_object* v_a_3788_; lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3795_; 
lean_dec_ref(v_base_3768_);
lean_dec_ref(v_todo_3760_);
v_a_3788_ = lean_ctor_get(v___x_3772_, 0);
v_isSharedCheck_3795_ = !lean_is_exclusive(v___x_3772_);
if (v_isSharedCheck_3795_ == 0)
{
v___x_3790_ = v___x_3772_;
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
else
{
lean_inc(v_a_3788_);
lean_dec(v___x_3772_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v___x_3793_; 
if (v_isShared_3791_ == 0)
{
v___x_3793_ = v___x_3790_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v_a_3788_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object* v_skip_3796_, lean_object* v_todo_3797_, lean_object* v_c_3798_, lean_object* v_result_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_, lean_object* v_a_3802_, lean_object* v_a_3803_){
_start:
{
lean_object* v___y_3806_; lean_object* v_val_3810_; 
if (lean_obj_tag(v_c_3798_) == 3)
{
lean_object* v_keys_3813_; lean_object* v_i_3814_; lean_object* v_v_3815_; lean_object* v___x_3816_; 
v_keys_3813_ = lean_ctor_get(v_c_3798_, 0);
lean_inc_ref(v_keys_3813_);
v_i_3814_ = lean_ctor_get(v_c_3798_, 1);
lean_inc(v_i_3814_);
v_v_3815_ = lean_ctor_get(v_c_3798_, 2);
lean_inc(v_v_3815_);
lean_dec_ref_known(v_c_3798_, 3);
v___x_3816_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_3796_, v_todo_3797_, v_keys_3813_, v_i_3814_, v_v_3815_, v_result_3799_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
lean_dec_ref(v_keys_3813_);
return v___x_3816_;
}
else
{
lean_object* v_zero_3817_; uint8_t v_isZero_3818_; 
v_zero_3817_ = lean_unsigned_to_nat(0u);
v_isZero_3818_ = lean_nat_dec_eq(v_skip_3796_, v_zero_3817_);
if (v_isZero_3818_ == 1)
{
lean_object* v___x_3819_; lean_object* v___y_3821_; lean_object* v_val_3822_; lean_object* v___y_3837_; lean_object* v___y_3838_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v_val_3844_; lean_object* v___y_3848_; lean_object* v___y_3849_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v_val_3858_; lean_object* v___y_3888_; lean_object* v___y_3889_; lean_object* v___y_3890_; lean_object* v___y_3891_; lean_object* v_result_3892_; lean_object* v___y_3893_; lean_object* v___y_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v___y_3901_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v_val_3905_; lean_object* v___y_3909_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v_val_3914_; uint8_t v___x_3931_; 
lean_dec(v_skip_3796_);
v___x_3819_ = lean_array_get_size(v_todo_3797_);
v___x_3931_ = lean_nat_dec_eq(v___x_3819_, v_zero_3817_);
if (v___x_3931_ == 0)
{
lean_object* v___x_3932_; lean_object* v_val_3956_; 
v___x_3932_ = l_Lean_instInhabitedExpr;
switch(lean_obj_tag(v_c_3798_))
{
case 2:
{
lean_object* v___x_3967_; 
lean_inc_ref(v_c_3798_);
v___x_3967_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v_val_3956_ = v___x_3967_;
goto v___jp_3955_;
}
case 3:
{
lean_object* v___x_3968_; 
lean_inc_ref(v_c_3798_);
v___x_3968_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v_val_3956_ = v___x_3968_;
goto v___jp_3955_;
}
default: 
{
lean_inc_ref(v_c_3798_);
v_val_3956_ = v_c_3798_;
goto v___jp_3955_;
}
}
v___jp_3933_:
{
lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v_e_3936_; lean_object* v_todo_3937_; lean_object* v___x_3938_; 
v___x_3934_ = lean_unsigned_to_nat(1u);
v___x_3935_ = lean_nat_sub(v___x_3819_, v___x_3934_);
v_e_3936_ = lean_array_get(v___x_3932_, v_todo_3797_, v___x_3935_);
lean_dec(v___x_3935_);
v_todo_3937_ = lean_array_pop(v_todo_3797_);
v___x_3938_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_3936_, v___x_3931_, v___x_3931_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
if (lean_obj_tag(v___x_3938_) == 0)
{
lean_object* v_a_3939_; lean_object* v_fst_3940_; 
v_a_3939_ = lean_ctor_get(v___x_3938_, 0);
lean_inc(v_a_3939_);
lean_dec_ref_known(v___x_3938_, 1);
v_fst_3940_ = lean_ctor_get(v_a_3939_, 0);
lean_inc(v_fst_3940_);
if (lean_obj_tag(v_fst_3940_) == 0)
{
lean_dec(v_a_3939_);
switch(lean_obj_tag(v_c_3798_))
{
case 2:
{
lean_object* v___x_3941_; 
v___x_3941_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v___y_3821_ = v_todo_3937_;
v_val_3822_ = v___x_3941_;
goto v___jp_3820_;
}
case 3:
{
lean_object* v___x_3942_; 
v___x_3942_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v___y_3821_ = v_todo_3937_;
v_val_3822_ = v___x_3942_;
goto v___jp_3820_;
}
default: 
{
v___y_3821_ = v_todo_3937_;
v_val_3822_ = v_c_3798_;
goto v___jp_3820_;
}
}
}
else
{
lean_object* v_snd_3943_; lean_object* v___x_3944_; 
v_snd_3943_ = lean_ctor_get(v_a_3939_, 1);
lean_inc(v_snd_3943_);
lean_dec(v_a_3939_);
v___x_3944_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_obj_tag(v_c_3798_))
{
case 2:
{
lean_object* v___x_3945_; 
lean_inc_ref(v_c_3798_);
v___x_3945_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v___y_3909_ = v___x_3934_;
v___y_3910_ = v___x_3944_;
v___y_3911_ = v_fst_3940_;
v___y_3912_ = v_todo_3937_;
v___y_3913_ = v_snd_3943_;
v_val_3914_ = v___x_3945_;
goto v___jp_3908_;
}
case 3:
{
lean_object* v___x_3946_; 
lean_inc_ref(v_c_3798_);
v___x_3946_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v___y_3909_ = v___x_3934_;
v___y_3910_ = v___x_3944_;
v___y_3911_ = v_fst_3940_;
v___y_3912_ = v_todo_3937_;
v___y_3913_ = v_snd_3943_;
v_val_3914_ = v___x_3946_;
goto v___jp_3908_;
}
default: 
{
lean_inc_ref(v_c_3798_);
v___y_3909_ = v___x_3934_;
v___y_3910_ = v___x_3944_;
v___y_3911_ = v_fst_3940_;
v___y_3912_ = v_todo_3937_;
v___y_3913_ = v_snd_3943_;
v_val_3914_ = v_c_3798_;
goto v___jp_3908_;
}
}
}
}
else
{
lean_object* v_a_3947_; lean_object* v___x_3949_; uint8_t v_isShared_3950_; uint8_t v_isSharedCheck_3954_; 
lean_dec_ref(v_todo_3937_);
lean_dec_ref(v_result_3799_);
lean_dec_ref(v_c_3798_);
v_a_3947_ = lean_ctor_get(v___x_3938_, 0);
v_isSharedCheck_3954_ = !lean_is_exclusive(v___x_3938_);
if (v_isSharedCheck_3954_ == 0)
{
v___x_3949_ = v___x_3938_;
v_isShared_3950_ = v_isSharedCheck_3954_;
goto v_resetjp_3948_;
}
else
{
lean_inc(v_a_3947_);
lean_dec(v___x_3938_);
v___x_3949_ = lean_box(0);
v_isShared_3950_ = v_isSharedCheck_3954_;
goto v_resetjp_3948_;
}
v_resetjp_3948_:
{
lean_object* v___x_3952_; 
if (v_isShared_3950_ == 0)
{
v___x_3952_ = v___x_3949_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3953_; 
v_reuseFailAlloc_3953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3953_, 0, v_a_3947_);
v___x_3952_ = v_reuseFailAlloc_3953_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
return v___x_3952_;
}
}
}
}
v___jp_3955_:
{
switch(lean_obj_tag(v_val_3956_))
{
case 0:
{
lean_dec_ref_known(v_val_3956_, 2);
goto v___jp_3933_;
}
case 1:
{
lean_object* v_children_3957_; lean_object* v___x_3958_; uint8_t v___x_3959_; 
v_children_3957_ = lean_ctor_get(v_val_3956_, 1);
lean_inc_ref(v_children_3957_);
lean_dec_ref_known(v_val_3956_, 2);
v___x_3958_ = lean_array_get_size(v_children_3957_);
lean_dec_ref(v_children_3957_);
v___x_3959_ = lean_nat_dec_eq(v___x_3958_, v_zero_3817_);
if (v___x_3959_ == 0)
{
goto v___jp_3933_;
}
else
{
lean_object* v___x_3960_; 
lean_dec_ref(v_c_3798_);
lean_dec_ref(v_todo_3797_);
v___x_3960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3960_, 0, v_result_3799_);
return v___x_3960_;
}
}
default: 
{
lean_object* v_children_3961_; lean_object* v_base_3962_; lean_object* v_updates_3963_; lean_object* v___x_3964_; uint8_t v___x_3965_; 
v_children_3961_ = lean_ctor_get(v_val_3956_, 1);
lean_inc_ref(v_children_3961_);
lean_dec_ref_known(v_val_3956_, 2);
v_base_3962_ = lean_ctor_get(v_children_3961_, 0);
lean_inc_ref(v_base_3962_);
v_updates_3963_ = lean_ctor_get(v_children_3961_, 1);
lean_inc(v_updates_3963_);
lean_dec_ref(v_children_3961_);
v___x_3964_ = lean_array_get_size(v_base_3962_);
lean_dec_ref(v_base_3962_);
v___x_3965_ = lean_nat_dec_eq(v___x_3964_, v_zero_3817_);
if (v___x_3965_ == 0)
{
lean_dec(v_updates_3963_);
goto v___jp_3933_;
}
else
{
if (lean_obj_tag(v_updates_3963_) == 0)
{
lean_dec_ref_known(v_updates_3963_, 5);
goto v___jp_3933_;
}
else
{
lean_object* v___x_3966_; 
lean_dec_ref(v_c_3798_);
lean_dec_ref(v_todo_3797_);
v___x_3966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3966_, 0, v_result_3799_);
return v___x_3966_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_todo_3797_);
switch(lean_obj_tag(v_c_3798_))
{
case 2:
{
lean_object* v___x_3969_; 
v___x_3969_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v_val_3810_ = v___x_3969_;
goto v___jp_3809_;
}
case 3:
{
lean_object* v___x_3970_; 
v___x_3970_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v_val_3810_ = v___x_3970_;
goto v___jp_3809_;
}
default: 
{
v_val_3810_ = v_c_3798_;
goto v___jp_3809_;
}
}
}
v___jp_3820_:
{
switch(lean_obj_tag(v_val_3822_))
{
case 0:
{
lean_object* v_key_3823_; lean_object* v_child_3824_; lean_object* v___x_3825_; 
v_key_3823_ = lean_ctor_get(v_val_3822_, 0);
lean_inc(v_key_3823_);
v_child_3824_ = lean_ctor_get(v_val_3822_, 1);
lean_inc_ref(v_child_3824_);
lean_dec_ref_known(v_val_3822_, 2);
v___x_3825_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3823_);
lean_dec(v_key_3823_);
v_skip_3796_ = v___x_3825_;
v_todo_3797_ = v___y_3821_;
v_c_3798_ = v_child_3824_;
goto _start;
}
case 1:
{
lean_object* v_children_3827_; lean_object* v___x_3828_; uint8_t v___x_3829_; 
v_children_3827_ = lean_ctor_get(v_val_3822_, 1);
lean_inc_ref(v_children_3827_);
lean_dec_ref_known(v_val_3822_, 2);
v___x_3828_ = lean_array_get_size(v_children_3827_);
v___x_3829_ = lean_nat_dec_lt(v_zero_3817_, v___x_3828_);
if (v___x_3829_ == 0)
{
lean_object* v___x_3830_; 
lean_dec_ref(v_children_3827_);
lean_dec_ref(v___y_3821_);
v___x_3830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3830_, 0, v_result_3799_);
return v___x_3830_;
}
else
{
size_t v___x_3831_; size_t v___x_3832_; lean_object* v___x_3833_; 
v___x_3831_ = ((size_t)0ULL);
v___x_3832_ = lean_usize_of_nat(v___x_3828_);
v___x_3833_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v___y_3821_, v_children_3827_, v___x_3831_, v___x_3832_, v_result_3799_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
lean_dec_ref(v_children_3827_);
return v___x_3833_;
}
}
default: 
{
lean_object* v_children_3834_; lean_object* v___x_3835_; 
v_children_3834_ = lean_ctor_get(v_val_3822_, 1);
lean_inc_ref(v_children_3834_);
lean_dec_ref_known(v_val_3822_, 2);
v___x_3835_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v___y_3821_, v_result_3799_, v_children_3834_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
return v___x_3835_;
}
}
}
v___jp_3836_:
{
lean_object* v___x_3845_; 
v___x_3845_ = l_Array_append___redArg(v___y_3838_, v___y_3841_);
lean_dec_ref(v___y_3841_);
v_skip_3796_ = v_zero_3817_;
v_todo_3797_ = v___x_3845_;
v_c_3798_ = v_val_3844_;
v_result_3799_ = v___y_3843_;
v_a_3800_ = v___y_3842_;
v_a_3801_ = v___y_3837_;
v_a_3802_ = v___y_3839_;
v_a_3803_ = v___y_3840_;
goto _start;
}
v___jp_3847_:
{
switch(lean_obj_tag(v_val_3858_))
{
case 0:
{
lean_object* v_key_3859_; lean_object* v_child_3860_; uint8_t v___x_3861_; 
v_key_3859_ = lean_ctor_get(v_val_3858_, 0);
lean_inc(v_key_3859_);
v_child_3860_ = lean_ctor_get(v_val_3858_, 1);
lean_inc_ref(v_child_3860_);
lean_dec_ref_known(v_val_3858_, 2);
v___x_3861_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3859_, v___y_3850_);
lean_dec(v___y_3850_);
lean_dec(v_key_3859_);
if (v___x_3861_ == 0)
{
lean_object* v___x_3862_; 
lean_dec_ref(v_child_3860_);
lean_dec_ref(v___y_3855_);
lean_dec_ref(v___y_3851_);
v___x_3862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3862_, 0, v___y_3857_);
return v___x_3862_;
}
else
{
v___y_3837_ = v___y_3852_;
v___y_3838_ = v___y_3851_;
v___y_3839_ = v___y_3853_;
v___y_3840_ = v___y_3854_;
v___y_3841_ = v___y_3855_;
v___y_3842_ = v___y_3856_;
v___y_3843_ = v___y_3857_;
v_val_3844_ = v_child_3860_;
goto v___jp_3836_;
}
}
case 1:
{
lean_object* v_children_3863_; lean_object* v___x_3865_; uint8_t v_isShared_3866_; uint8_t v_isSharedCheck_3881_; 
v_children_3863_ = lean_ctor_get(v_val_3858_, 1);
v_isSharedCheck_3881_ = !lean_is_exclusive(v_val_3858_);
if (v_isSharedCheck_3881_ == 0)
{
lean_object* v_unused_3882_; 
v_unused_3882_ = lean_ctor_get(v_val_3858_, 0);
lean_dec(v_unused_3882_);
v___x_3865_ = v_val_3858_;
v_isShared_3866_ = v_isSharedCheck_3881_;
goto v_resetjp_3864_;
}
else
{
lean_inc(v_children_3863_);
lean_dec(v_val_3858_);
v___x_3865_ = lean_box(0);
v_isShared_3866_ = v_isSharedCheck_3881_;
goto v_resetjp_3864_;
}
v_resetjp_3864_:
{
lean_object* v___x_3867_; uint8_t v___x_3868_; 
v___x_3867_ = lean_array_get_size(v_children_3863_);
v___x_3868_ = lean_nat_dec_lt(v_zero_3817_, v___x_3867_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; 
lean_del_object(v___x_3865_);
lean_dec_ref(v_children_3863_);
lean_dec_ref(v___y_3855_);
lean_dec_ref(v___y_3851_);
lean_dec(v___y_3850_);
v___x_3869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3869_, 0, v___y_3857_);
return v___x_3869_;
}
else
{
lean_object* v___x_3870_; uint8_t v___x_3871_; 
v___x_3870_ = lean_nat_sub(v___x_3867_, v___y_3848_);
v___x_3871_ = lean_nat_dec_le(v_zero_3817_, v___x_3870_);
if (v___x_3871_ == 0)
{
lean_object* v___x_3872_; 
lean_dec(v___x_3870_);
lean_del_object(v___x_3865_);
lean_dec_ref(v_children_3863_);
lean_dec_ref(v___y_3855_);
lean_dec_ref(v___y_3851_);
lean_dec(v___y_3850_);
v___x_3872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3872_, 0, v___y_3857_);
return v___x_3872_;
}
else
{
lean_object* v___x_3873_; lean_object* v___x_3875_; 
v___x_3873_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_3866_ == 0)
{
lean_ctor_set_tag(v___x_3865_, 0);
lean_ctor_set(v___x_3865_, 1, v___x_3873_);
lean_ctor_set(v___x_3865_, 0, v___y_3850_);
v___x_3875_ = v___x_3865_;
goto v_reusejp_3874_;
}
else
{
lean_object* v_reuseFailAlloc_3880_; 
v_reuseFailAlloc_3880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3880_, 0, v___y_3850_);
lean_ctor_set(v_reuseFailAlloc_3880_, 1, v___x_3873_);
v___x_3875_ = v_reuseFailAlloc_3880_;
goto v_reusejp_3874_;
}
v_reusejp_3874_:
{
lean_object* v___x_3876_; 
v___x_3876_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_3863_, v___x_3875_, v_zero_3817_, v___x_3870_);
lean_dec_ref(v___x_3875_);
lean_dec_ref(v_children_3863_);
if (lean_obj_tag(v___x_3876_) == 0)
{
lean_object* v___x_3877_; 
lean_dec_ref(v___y_3855_);
lean_dec_ref(v___y_3851_);
v___x_3877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3877_, 0, v___y_3857_);
return v___x_3877_;
}
else
{
lean_object* v_val_3878_; lean_object* v_snd_3879_; 
v_val_3878_ = lean_ctor_get(v___x_3876_, 0);
lean_inc(v_val_3878_);
lean_dec_ref_known(v___x_3876_, 1);
v_snd_3879_ = lean_ctor_get(v_val_3878_, 1);
lean_inc(v_snd_3879_);
lean_dec(v_val_3878_);
v___y_3837_ = v___y_3852_;
v___y_3838_ = v___y_3851_;
v___y_3839_ = v___y_3853_;
v___y_3840_ = v___y_3854_;
v___y_3841_ = v___y_3855_;
v___y_3842_ = v___y_3856_;
v___y_3843_ = v___y_3857_;
v_val_3844_ = v_snd_3879_;
goto v___jp_3836_;
}
}
}
}
}
}
default: 
{
lean_object* v_children_3883_; lean_object* v___x_3884_; 
v_children_3883_ = lean_ctor_get(v_val_3858_, 1);
lean_inc_ref(v_children_3883_);
lean_dec_ref_known(v_val_3858_, 2);
lean_inc_ref(v___y_3849_);
v___x_3884_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_3849_, v_children_3883_, v___y_3850_);
if (lean_obj_tag(v___x_3884_) == 0)
{
lean_object* v___x_3885_; 
lean_dec_ref(v___y_3855_);
lean_dec_ref(v___y_3851_);
v___x_3885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3885_, 0, v___y_3857_);
return v___x_3885_;
}
else
{
lean_object* v_val_3886_; 
v_val_3886_ = lean_ctor_get(v___x_3884_, 0);
lean_inc(v_val_3886_);
lean_dec_ref_known(v___x_3884_, 1);
v___y_3837_ = v___y_3852_;
v___y_3838_ = v___y_3851_;
v___y_3839_ = v___y_3853_;
v___y_3840_ = v___y_3854_;
v___y_3841_ = v___y_3855_;
v___y_3842_ = v___y_3856_;
v___y_3843_ = v___y_3857_;
v_val_3844_ = v_val_3886_;
goto v___jp_3836_;
}
}
}
}
v___jp_3887_:
{
lean_object* v___x_3897_; 
v___x_3897_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_obj_tag(v_c_3798_))
{
case 2:
{
lean_object* v___x_3898_; 
v___x_3898_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v___y_3848_ = v___y_3888_;
v___y_3849_ = v___x_3897_;
v___y_3850_ = v___y_3889_;
v___y_3851_ = v___y_3890_;
v___y_3852_ = v___y_3894_;
v___y_3853_ = v___y_3895_;
v___y_3854_ = v___y_3896_;
v___y_3855_ = v___y_3891_;
v___y_3856_ = v___y_3893_;
v___y_3857_ = v_result_3892_;
v_val_3858_ = v___x_3898_;
goto v___jp_3847_;
}
case 3:
{
lean_object* v___x_3899_; 
v___x_3899_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v___y_3848_ = v___y_3888_;
v___y_3849_ = v___x_3897_;
v___y_3850_ = v___y_3889_;
v___y_3851_ = v___y_3890_;
v___y_3852_ = v___y_3894_;
v___y_3853_ = v___y_3895_;
v___y_3854_ = v___y_3896_;
v___y_3855_ = v___y_3891_;
v___y_3856_ = v___y_3893_;
v___y_3857_ = v_result_3892_;
v_val_3858_ = v___x_3899_;
goto v___jp_3847_;
}
default: 
{
v___y_3848_ = v___y_3888_;
v___y_3849_ = v___x_3897_;
v___y_3850_ = v___y_3889_;
v___y_3851_ = v___y_3890_;
v___y_3852_ = v___y_3894_;
v___y_3853_ = v___y_3895_;
v___y_3854_ = v___y_3896_;
v___y_3855_ = v___y_3891_;
v___y_3856_ = v___y_3893_;
v___y_3857_ = v_result_3892_;
v_val_3858_ = v_c_3798_;
goto v___jp_3847_;
}
}
}
v___jp_3900_:
{
lean_object* v___x_3906_; 
lean_inc_ref(v___y_3903_);
v___x_3906_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_zero_3817_, v___y_3903_, v_val_3905_, v_result_3799_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
if (lean_obj_tag(v___x_3906_) == 0)
{
lean_object* v_a_3907_; 
v_a_3907_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_a_3907_);
lean_dec_ref_known(v___x_3906_, 1);
v___y_3888_ = v___y_3901_;
v___y_3889_ = v___y_3902_;
v___y_3890_ = v___y_3903_;
v___y_3891_ = v___y_3904_;
v_result_3892_ = v_a_3907_;
v___y_3893_ = v_a_3800_;
v___y_3894_ = v_a_3801_;
v___y_3895_ = v_a_3802_;
v___y_3896_ = v_a_3803_;
goto v___jp_3887_;
}
else
{
lean_dec_ref(v___y_3904_);
lean_dec_ref(v___y_3903_);
lean_dec(v___y_3902_);
lean_dec_ref(v_c_3798_);
return v___x_3906_;
}
}
v___jp_3908_:
{
switch(lean_obj_tag(v_val_3914_))
{
case 0:
{
lean_object* v_key_3915_; lean_object* v_child_3916_; lean_object* v___x_3917_; uint8_t v___x_3918_; 
v_key_3915_ = lean_ctor_get(v_val_3914_, 0);
lean_inc(v_key_3915_);
v_child_3916_ = lean_ctor_get(v_val_3914_, 1);
lean_inc_ref(v_child_3916_);
lean_dec_ref_known(v_val_3914_, 2);
v___x_3917_ = lean_box(0);
v___x_3918_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3915_, v___x_3917_);
lean_dec(v_key_3915_);
if (v___x_3918_ == 0)
{
lean_dec_ref(v_child_3916_);
v___y_3888_ = v___y_3909_;
v___y_3889_ = v___y_3911_;
v___y_3890_ = v___y_3912_;
v___y_3891_ = v___y_3913_;
v_result_3892_ = v_result_3799_;
v___y_3893_ = v_a_3800_;
v___y_3894_ = v_a_3801_;
v___y_3895_ = v_a_3802_;
v___y_3896_ = v_a_3803_;
goto v___jp_3887_;
}
else
{
v___y_3901_ = v___y_3909_;
v___y_3902_ = v___y_3911_;
v___y_3903_ = v___y_3912_;
v___y_3904_ = v___y_3913_;
v_val_3905_ = v_child_3916_;
goto v___jp_3900_;
}
}
case 1:
{
lean_object* v_children_3919_; lean_object* v___x_3920_; uint8_t v___x_3921_; 
v_children_3919_ = lean_ctor_get(v_val_3914_, 1);
lean_inc_ref(v_children_3919_);
lean_dec_ref_known(v_val_3914_, 2);
v___x_3920_ = lean_array_get_size(v_children_3919_);
v___x_3921_ = lean_nat_dec_lt(v_zero_3817_, v___x_3920_);
if (v___x_3921_ == 0)
{
lean_dec_ref(v_children_3919_);
v___y_3888_ = v___y_3909_;
v___y_3889_ = v___y_3911_;
v___y_3890_ = v___y_3912_;
v___y_3891_ = v___y_3913_;
v_result_3892_ = v_result_3799_;
v___y_3893_ = v_a_3800_;
v___y_3894_ = v_a_3801_;
v___y_3895_ = v_a_3802_;
v___y_3896_ = v_a_3803_;
goto v___jp_3887_;
}
else
{
lean_object* v___x_3922_; lean_object* v_fst_3923_; lean_object* v_snd_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; 
v___x_3922_ = lean_array_fget(v_children_3919_, v_zero_3817_);
lean_dec_ref(v_children_3919_);
v_fst_3923_ = lean_ctor_get(v___x_3922_, 0);
lean_inc(v_fst_3923_);
v_snd_3924_ = lean_ctor_get(v___x_3922_, 1);
lean_inc(v_snd_3924_);
lean_dec(v___x_3922_);
v___x_3925_ = lean_box(0);
v___x_3926_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_3923_, v___x_3925_);
lean_dec(v_fst_3923_);
if (v___x_3926_ == 0)
{
lean_dec(v_snd_3924_);
v___y_3888_ = v___y_3909_;
v___y_3889_ = v___y_3911_;
v___y_3890_ = v___y_3912_;
v___y_3891_ = v___y_3913_;
v_result_3892_ = v_result_3799_;
v___y_3893_ = v_a_3800_;
v___y_3894_ = v_a_3801_;
v___y_3895_ = v_a_3802_;
v___y_3896_ = v_a_3803_;
goto v___jp_3887_;
}
else
{
v___y_3901_ = v___y_3909_;
v___y_3902_ = v___y_3911_;
v___y_3903_ = v___y_3912_;
v___y_3904_ = v___y_3913_;
v_val_3905_ = v_snd_3924_;
goto v___jp_3900_;
}
}
}
default: 
{
lean_object* v_children_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; 
v_children_3927_ = lean_ctor_get(v_val_3914_, 1);
lean_inc_ref(v_children_3927_);
lean_dec_ref_known(v_val_3914_, 2);
v___x_3928_ = lean_box(0);
lean_inc_ref(v___y_3910_);
v___x_3929_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_3910_, v_children_3927_, v___x_3928_);
if (lean_obj_tag(v___x_3929_) == 0)
{
v___y_3888_ = v___y_3909_;
v___y_3889_ = v___y_3911_;
v___y_3890_ = v___y_3912_;
v___y_3891_ = v___y_3913_;
v_result_3892_ = v_result_3799_;
v___y_3893_ = v_a_3800_;
v___y_3894_ = v_a_3801_;
v___y_3895_ = v_a_3802_;
v___y_3896_ = v_a_3803_;
goto v___jp_3887_;
}
else
{
lean_object* v_val_3930_; 
v_val_3930_ = lean_ctor_get(v___x_3929_, 0);
lean_inc(v_val_3930_);
lean_dec_ref_known(v___x_3929_, 1);
v___y_3901_ = v___y_3909_;
v___y_3902_ = v___y_3911_;
v___y_3903_ = v___y_3912_;
v___y_3904_ = v___y_3913_;
v_val_3905_ = v_val_3930_;
goto v___jp_3900_;
}
}
}
}
}
else
{
lean_object* v_one_3971_; lean_object* v_n_3972_; lean_object* v_val_3974_; 
v_one_3971_ = lean_unsigned_to_nat(1u);
v_n_3972_ = lean_nat_sub(v_skip_3796_, v_one_3971_);
lean_dec(v_skip_3796_);
switch(lean_obj_tag(v_c_3798_))
{
case 2:
{
lean_object* v___x_3989_; 
v___x_3989_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v_val_3974_ = v___x_3989_;
goto v___jp_3973_;
}
case 3:
{
lean_object* v___x_3990_; 
v___x_3990_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3798_);
v_val_3974_ = v___x_3990_;
goto v___jp_3973_;
}
default: 
{
v_val_3974_ = v_c_3798_;
goto v___jp_3973_;
}
}
v___jp_3973_:
{
switch(lean_obj_tag(v_val_3974_))
{
case 0:
{
lean_object* v_key_3975_; lean_object* v_child_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; 
v_key_3975_ = lean_ctor_get(v_val_3974_, 0);
lean_inc(v_key_3975_);
v_child_3976_ = lean_ctor_get(v_val_3974_, 1);
lean_inc_ref(v_child_3976_);
lean_dec_ref_known(v_val_3974_, 2);
v___x_3977_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3975_);
lean_dec(v_key_3975_);
v___x_3978_ = lean_nat_add(v_n_3972_, v___x_3977_);
lean_dec(v___x_3977_);
lean_dec(v_n_3972_);
v_skip_3796_ = v___x_3978_;
v_c_3798_ = v_child_3976_;
goto _start;
}
case 1:
{
lean_object* v_children_3980_; lean_object* v___x_3981_; uint8_t v___x_3982_; 
v_children_3980_ = lean_ctor_get(v_val_3974_, 1);
lean_inc_ref(v_children_3980_);
lean_dec_ref_known(v_val_3974_, 2);
v___x_3981_ = lean_array_get_size(v_children_3980_);
v___x_3982_ = lean_nat_dec_lt(v_zero_3817_, v___x_3981_);
if (v___x_3982_ == 0)
{
lean_object* v___x_3983_; 
lean_dec_ref(v_children_3980_);
lean_dec(v_n_3972_);
lean_dec_ref(v_todo_3797_);
v___x_3983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3983_, 0, v_result_3799_);
return v___x_3983_;
}
else
{
size_t v___x_3984_; size_t v___x_3985_; lean_object* v___x_3986_; 
v___x_3984_ = ((size_t)0ULL);
v___x_3985_ = lean_usize_of_nat(v___x_3981_);
v___x_3986_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3972_, v_todo_3797_, v_children_3980_, v___x_3984_, v___x_3985_, v_result_3799_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
lean_dec_ref(v_children_3980_);
lean_dec(v_n_3972_);
return v___x_3986_;
}
}
default: 
{
lean_object* v_children_3987_; lean_object* v___x_3988_; 
v_children_3987_ = lean_ctor_get(v_val_3974_, 1);
lean_inc_ref(v_children_3987_);
lean_dec_ref_known(v_val_3974_, 2);
v___x_3988_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3972_, v_todo_3797_, v_result_3799_, v_children_3987_, v_a_3800_, v_a_3801_, v_a_3802_, v_a_3803_);
lean_dec(v_n_3972_);
return v___x_3988_;
}
}
}
}
}
v___jp_3805_:
{
lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3807_ = l_Array_append___redArg(v_result_3799_, v___y_3806_);
lean_dec_ref(v___y_3806_);
v___x_3808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3808_, 0, v___x_3807_);
return v___x_3808_;
}
v___jp_3809_:
{
if (lean_obj_tag(v_val_3810_) == 0)
{
lean_object* v___x_3811_; 
lean_dec_ref_known(v_val_3810_, 2);
v___x_3811_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_3806_ = v___x_3811_;
goto v___jp_3805_;
}
else
{
lean_object* v_vs_3812_; 
v_vs_3812_ = lean_ctor_get(v_val_3810_, 0);
lean_inc_ref(v_vs_3812_);
lean_dec_ref(v_val_3810_);
v___y_3806_ = v_vs_3812_;
goto v___jp_3805_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object* v_todo_3991_, lean_object* v_as_3992_, size_t v_i_3993_, size_t v_stop_3994_, lean_object* v_b_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_){
_start:
{
uint8_t v___x_4001_; 
v___x_4001_ = lean_usize_dec_eq(v_i_3993_, v_stop_3994_);
if (v___x_4001_ == 0)
{
lean_object* v___x_4002_; lean_object* v_fst_4003_; lean_object* v_snd_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4002_ = lean_array_uget_borrowed(v_as_3992_, v_i_3993_);
v_fst_4003_ = lean_ctor_get(v___x_4002_, 0);
v_snd_4004_ = lean_ctor_get(v___x_4002_, 1);
v___x_4005_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_4003_);
lean_inc(v_snd_4004_);
lean_inc_ref(v_todo_3991_);
v___x_4006_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_4005_, v_todo_3991_, v_snd_4004_, v_b_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_);
if (lean_obj_tag(v___x_4006_) == 0)
{
lean_object* v_a_4007_; size_t v___x_4008_; size_t v___x_4009_; 
v_a_4007_ = lean_ctor_get(v___x_4006_, 0);
lean_inc(v_a_4007_);
lean_dec_ref_known(v___x_4006_, 1);
v___x_4008_ = ((size_t)1ULL);
v___x_4009_ = lean_usize_add(v_i_3993_, v___x_4008_);
v_i_3993_ = v___x_4009_;
v_b_3995_ = v_a_4007_;
goto _start;
}
else
{
lean_dec_ref(v_todo_3991_);
return v___x_4006_;
}
}
else
{
lean_object* v___x_4011_; 
lean_dec_ref(v_todo_3991_);
v___x_4011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4011_, 0, v_b_3995_);
return v___x_4011_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg___boxed(lean_object* v_todo_4012_, lean_object* v_as_4013_, lean_object* v_i_4014_, lean_object* v_stop_4015_, lean_object* v_b_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_){
_start:
{
size_t v_i_boxed_4022_; size_t v_stop_boxed_4023_; lean_object* v_res_4024_; 
v_i_boxed_4022_ = lean_unbox_usize(v_i_4014_);
lean_dec(v_i_4014_);
v_stop_boxed_4023_ = lean_unbox_usize(v_stop_4015_);
lean_dec(v_stop_4015_);
v_res_4024_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_4012_, v_as_4013_, v_i_boxed_4022_, v_stop_boxed_4023_, v_b_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_);
lean_dec(v___y_4020_);
lean_dec_ref(v___y_4019_);
lean_dec(v___y_4018_);
lean_dec_ref(v___y_4017_);
lean_dec_ref(v_as_4013_);
return v_res_4024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg___boxed(lean_object* v_todo_4025_, lean_object* v_as_4026_, lean_object* v_i_4027_, lean_object* v_stop_4028_, lean_object* v_b_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_){
_start:
{
size_t v_i_boxed_4035_; size_t v_stop_boxed_4036_; lean_object* v_res_4037_; 
v_i_boxed_4035_ = lean_unbox_usize(v_i_4027_);
lean_dec(v_i_4027_);
v_stop_boxed_4036_ = lean_unbox_usize(v_stop_4028_);
lean_dec(v_stop_4028_);
v_res_4037_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_4025_, v_as_4026_, v_i_boxed_4035_, v_stop_boxed_4036_, v_b_4029_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_);
lean_dec(v___y_4033_);
lean_dec_ref(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec_ref(v___y_4030_);
lean_dec_ref(v_as_4026_);
return v_res_4037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg___boxed(lean_object* v_n_4038_, lean_object* v_todo_4039_, lean_object* v_as_4040_, lean_object* v_i_4041_, lean_object* v_stop_4042_, lean_object* v_b_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_){
_start:
{
size_t v_i_boxed_4049_; size_t v_stop_boxed_4050_; lean_object* v_res_4051_; 
v_i_boxed_4049_ = lean_unbox_usize(v_i_4041_);
lean_dec(v_i_4041_);
v_stop_boxed_4050_ = lean_unbox_usize(v_stop_4042_);
lean_dec(v_stop_4042_);
v_res_4051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_4038_, v_todo_4039_, v_as_4040_, v_i_boxed_4049_, v_stop_boxed_4050_, v_b_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_);
lean_dec(v___y_4047_);
lean_dec_ref(v___y_4046_);
lean_dec(v___y_4045_);
lean_dec_ref(v___y_4044_);
lean_dec_ref(v_as_4040_);
lean_dec(v_n_4038_);
return v_res_4051_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg___boxed(lean_object* v_n_4052_, lean_object* v_todo_4053_, lean_object* v_as_4054_, lean_object* v_i_4055_, lean_object* v_stop_4056_, lean_object* v_b_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
size_t v_i_boxed_4063_; size_t v_stop_boxed_4064_; lean_object* v_res_4065_; 
v_i_boxed_4063_ = lean_unbox_usize(v_i_4055_);
lean_dec(v_i_4055_);
v_stop_boxed_4064_ = lean_unbox_usize(v_stop_4056_);
lean_dec(v_stop_4056_);
v_res_4065_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_4052_, v_todo_4053_, v_as_4054_, v_i_boxed_4063_, v_stop_boxed_4064_, v_b_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_);
lean_dec(v___y_4061_);
lean_dec_ref(v___y_4060_);
lean_dec(v___y_4059_);
lean_dec_ref(v___y_4058_);
lean_dec_ref(v_as_4054_);
lean_dec(v_n_4052_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg___boxed(lean_object* v_todo_4066_, lean_object* v_init_4067_, lean_object* v_cs_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_){
_start:
{
lean_object* v_res_4074_; 
v_res_4074_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_todo_4066_, v_init_4067_, v_cs_4068_, v___y_4069_, v___y_4070_, v___y_4071_, v___y_4072_);
lean_dec(v___y_4072_);
lean_dec_ref(v___y_4071_);
lean_dec(v___y_4070_);
lean_dec_ref(v___y_4069_);
return v_res_4074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg___boxed(lean_object* v_n_4075_, lean_object* v_todo_4076_, lean_object* v_init_4077_, lean_object* v_cs_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_){
_start:
{
lean_object* v_res_4084_; 
v_res_4084_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_4075_, v_todo_4076_, v_init_4077_, v_cs_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_);
lean_dec(v___y_4082_);
lean_dec_ref(v___y_4081_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
lean_dec(v_n_4075_);
return v_res_4084_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg___boxed(lean_object* v_cs_4085_, lean_object* v_todo_4086_, lean_object* v_init_4087_, lean_object* v_x_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_){
_start:
{
lean_object* v_res_4094_; 
v_res_4094_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_4085_, v_todo_4086_, v_init_4087_, v_x_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_);
lean_dec(v___y_4092_);
lean_dec_ref(v___y_4091_);
lean_dec(v___y_4090_);
lean_dec_ref(v___y_4089_);
lean_dec_ref(v_cs_4085_);
return v_res_4094_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_cs_4095_, lean_object* v_todo_4096_, lean_object* v_init_4097_, lean_object* v_x_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_){
_start:
{
lean_object* v_res_4104_; 
v_res_4104_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_4095_, v_todo_4096_, v_init_4097_, v_x_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_);
lean_dec(v___y_4102_);
lean_dec_ref(v___y_4101_);
lean_dec(v___y_4100_);
lean_dec_ref(v___y_4099_);
lean_dec_ref(v_cs_4095_);
return v_res_4104_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg___boxed(lean_object* v_cs_4105_, lean_object* v_n_4106_, lean_object* v_todo_4107_, lean_object* v_init_4108_, lean_object* v_x_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_){
_start:
{
lean_object* v_res_4115_; 
v_res_4115_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_4105_, v_n_4106_, v_todo_4107_, v_init_4108_, v_x_4109_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_);
lean_dec(v___y_4113_);
lean_dec_ref(v___y_4112_);
lean_dec(v___y_4111_);
lean_dec_ref(v___y_4110_);
lean_dec(v_n_4106_);
lean_dec_ref(v_cs_4105_);
return v_res_4115_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg___boxed(lean_object* v_cs_4116_, lean_object* v_n_4117_, lean_object* v_todo_4118_, lean_object* v_init_4119_, lean_object* v_x_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_){
_start:
{
lean_object* v_res_4126_; 
v_res_4126_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_4116_, v_n_4117_, v_todo_4118_, v_init_4119_, v_x_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v_n_4117_);
lean_dec_ref(v_cs_4116_);
return v_res_4126_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg___boxed(lean_object* v___x_4127_, lean_object* v_k_4128_, lean_object* v_todo_4129_, lean_object* v_range_4130_, lean_object* v_b_4131_, lean_object* v_i_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_){
_start:
{
lean_object* v_res_4138_; 
v_res_4138_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v___x_4127_, v_k_4128_, v_todo_4129_, v_range_4130_, v_b_4131_, v_i_4132_, v___y_4133_, v___y_4134_, v___y_4135_, v___y_4136_);
lean_dec(v___y_4136_);
lean_dec_ref(v___y_4135_);
lean_dec(v___y_4134_);
lean_dec_ref(v___y_4133_);
lean_dec(v_i_4132_);
lean_dec_ref(v_range_4130_);
lean_dec(v_k_4128_);
lean_dec_ref(v___x_4127_);
return v_res_4138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v___x_4139_, lean_object* v_k_4140_, lean_object* v_todo_4141_, lean_object* v_range_4142_, lean_object* v_b_4143_, lean_object* v_i_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_){
_start:
{
lean_object* v_res_4150_; 
v_res_4150_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_4139_, v_k_4140_, v_todo_4141_, v_range_4142_, v_b_4143_, v_i_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_);
lean_dec(v___y_4148_);
lean_dec_ref(v___y_4147_);
lean_dec(v___y_4146_);
lean_dec_ref(v___y_4145_);
lean_dec_ref(v_range_4142_);
lean_dec(v_k_4140_);
lean_dec_ref(v___x_4139_);
return v_res_4150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg___boxed(lean_object* v___x_4151_, lean_object* v_k_4152_, lean_object* v_n_4153_, lean_object* v_todo_4154_, lean_object* v_range_4155_, lean_object* v_b_4156_, lean_object* v_i_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_){
_start:
{
lean_object* v_res_4163_; 
v_res_4163_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v___x_4151_, v_k_4152_, v_n_4153_, v_todo_4154_, v_range_4155_, v_b_4156_, v_i_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v_i_4157_);
lean_dec_ref(v_range_4155_);
lean_dec(v_n_4153_);
lean_dec(v_k_4152_);
lean_dec_ref(v___x_4151_);
return v_res_4163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v___x_4164_, lean_object* v_k_4165_, lean_object* v_n_4166_, lean_object* v_todo_4167_, lean_object* v_range_4168_, lean_object* v_b_4169_, lean_object* v_i_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_){
_start:
{
lean_object* v_res_4176_; 
v_res_4176_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_4164_, v_k_4165_, v_n_4166_, v_todo_4167_, v_range_4168_, v_b_4169_, v_i_4170_, v___y_4171_, v___y_4172_, v___y_4173_, v___y_4174_);
lean_dec(v___y_4174_);
lean_dec_ref(v___y_4173_);
lean_dec(v___y_4172_);
lean_dec_ref(v___y_4171_);
lean_dec_ref(v_range_4168_);
lean_dec(v_n_4166_);
lean_dec(v_k_4165_);
lean_dec_ref(v___x_4164_);
return v_res_4176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg___boxed(lean_object* v_skip_4177_, lean_object* v_todo_4178_, lean_object* v_c_4179_, lean_object* v_result_4180_, lean_object* v_a_4181_, lean_object* v_a_4182_, lean_object* v_a_4183_, lean_object* v_a_4184_, lean_object* v_a_4185_){
_start:
{
lean_object* v_res_4186_; 
v_res_4186_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_4177_, v_todo_4178_, v_c_4179_, v_result_4180_, v_a_4181_, v_a_4182_, v_a_4183_, v_a_4184_);
lean_dec(v_a_4184_);
lean_dec_ref(v_a_4183_);
lean_dec(v_a_4182_);
lean_dec_ref(v_a_4181_);
return v_res_4186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object* v_00_u03b1_4187_, lean_object* v_skip_4188_, lean_object* v_todo_4189_, lean_object* v_c_4190_, lean_object* v_result_4191_, lean_object* v_a_4192_, lean_object* v_a_4193_, lean_object* v_a_4194_, lean_object* v_a_4195_){
_start:
{
lean_object* v___x_4197_; 
v___x_4197_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_4188_, v_todo_4189_, v_c_4190_, v_result_4191_, v_a_4192_, v_a_4193_, v_a_4194_, v_a_4195_);
return v___x_4197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object* v_00_u03b1_4198_, lean_object* v_skip_4199_, lean_object* v_todo_4200_, lean_object* v_c_4201_, lean_object* v_result_4202_, lean_object* v_a_4203_, lean_object* v_a_4204_, lean_object* v_a_4205_, lean_object* v_a_4206_, lean_object* v_a_4207_){
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(v_00_u03b1_4198_, v_skip_4199_, v_todo_4200_, v_c_4201_, v_result_4202_, v_a_4203_, v_a_4204_, v_a_4205_, v_a_4206_);
lean_dec(v_a_4206_);
lean_dec_ref(v_a_4205_);
lean_dec(v_a_4204_);
lean_dec_ref(v_a_4203_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object* v_00_u03b1_4209_, lean_object* v_todo_4210_, lean_object* v_as_4211_, size_t v_i_4212_, size_t v_stop_4213_, lean_object* v_b_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_){
_start:
{
lean_object* v___x_4220_; 
v___x_4220_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_4210_, v_as_4211_, v_i_4212_, v_stop_4213_, v_b_4214_, v___y_4215_, v___y_4216_, v___y_4217_, v___y_4218_);
return v___x_4220_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object* v_00_u03b1_4221_, lean_object* v_todo_4222_, lean_object* v_as_4223_, lean_object* v_i_4224_, lean_object* v_stop_4225_, lean_object* v_b_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_){
_start:
{
size_t v_i_boxed_4232_; size_t v_stop_boxed_4233_; lean_object* v_res_4234_; 
v_i_boxed_4232_ = lean_unbox_usize(v_i_4224_);
lean_dec(v_i_4224_);
v_stop_boxed_4233_ = lean_unbox_usize(v_stop_4225_);
lean_dec(v_stop_4225_);
v_res_4234_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(v_00_u03b1_4221_, v_todo_4222_, v_as_4223_, v_i_boxed_4232_, v_stop_boxed_4233_, v_b_4226_, v___y_4227_, v___y_4228_, v___y_4229_, v___y_4230_);
lean_dec(v___y_4230_);
lean_dec_ref(v___y_4229_);
lean_dec(v___y_4228_);
lean_dec_ref(v___y_4227_);
lean_dec_ref(v_as_4223_);
return v_res_4234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object* v_00_u03b1_4235_, lean_object* v_todo_4236_, lean_object* v_init_4237_, lean_object* v_cs_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_){
_start:
{
lean_object* v___x_4244_; 
v___x_4244_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_todo_4236_, v_init_4237_, v_cs_4238_, v___y_4239_, v___y_4240_, v___y_4241_, v___y_4242_);
return v___x_4244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object* v_00_u03b1_4245_, lean_object* v_todo_4246_, lean_object* v_init_4247_, lean_object* v_cs_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_){
_start:
{
lean_object* v_res_4254_; 
v_res_4254_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(v_00_u03b1_4245_, v_todo_4246_, v_init_4247_, v_cs_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
return v_res_4254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(lean_object* v_00_u03b1_4255_, lean_object* v_n_4256_, lean_object* v_todo_4257_, lean_object* v_as_4258_, size_t v_i_4259_, size_t v_stop_4260_, lean_object* v_b_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_){
_start:
{
lean_object* v___x_4267_; 
v___x_4267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_4256_, v_todo_4257_, v_as_4258_, v_i_4259_, v_stop_4260_, v_b_4261_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___boxed(lean_object* v_00_u03b1_4268_, lean_object* v_n_4269_, lean_object* v_todo_4270_, lean_object* v_as_4271_, lean_object* v_i_4272_, lean_object* v_stop_4273_, lean_object* v_b_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_){
_start:
{
size_t v_i_boxed_4280_; size_t v_stop_boxed_4281_; lean_object* v_res_4282_; 
v_i_boxed_4280_ = lean_unbox_usize(v_i_4272_);
lean_dec(v_i_4272_);
v_stop_boxed_4281_ = lean_unbox_usize(v_stop_4273_);
lean_dec(v_stop_4273_);
v_res_4282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(v_00_u03b1_4268_, v_n_4269_, v_todo_4270_, v_as_4271_, v_i_boxed_4280_, v_stop_boxed_4281_, v_b_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_);
lean_dec(v___y_4278_);
lean_dec_ref(v___y_4277_);
lean_dec(v___y_4276_);
lean_dec_ref(v___y_4275_);
lean_dec_ref(v_as_4271_);
lean_dec(v_n_4269_);
return v_res_4282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(lean_object* v_00_u03b1_4283_, lean_object* v_n_4284_, lean_object* v_todo_4285_, lean_object* v_init_4286_, lean_object* v_cs_4287_, lean_object* v___y_4288_, lean_object* v___y_4289_, lean_object* v___y_4290_, lean_object* v___y_4291_){
_start:
{
lean_object* v___x_4293_; 
v___x_4293_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_4284_, v_todo_4285_, v_init_4286_, v_cs_4287_, v___y_4288_, v___y_4289_, v___y_4290_, v___y_4291_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___boxed(lean_object* v_00_u03b1_4294_, lean_object* v_n_4295_, lean_object* v_todo_4296_, lean_object* v_init_4297_, lean_object* v_cs_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_){
_start:
{
lean_object* v_res_4304_; 
v_res_4304_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(v_00_u03b1_4294_, v_n_4295_, v_todo_4296_, v_init_4297_, v_cs_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_);
lean_dec(v___y_4302_);
lean_dec_ref(v___y_4301_);
lean_dec(v___y_4300_);
lean_dec_ref(v___y_4299_);
lean_dec(v_n_4295_);
return v_res_4304_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object* v_00_u03b1_4305_, lean_object* v_todo_4306_, lean_object* v_as_4307_, size_t v_i_4308_, size_t v_stop_4309_, lean_object* v_b_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
lean_object* v___x_4316_; 
v___x_4316_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_4306_, v_as_4307_, v_i_4308_, v_stop_4309_, v_b_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object* v_00_u03b1_4317_, lean_object* v_todo_4318_, lean_object* v_as_4319_, lean_object* v_i_4320_, lean_object* v_stop_4321_, lean_object* v_b_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_){
_start:
{
size_t v_i_boxed_4328_; size_t v_stop_boxed_4329_; lean_object* v_res_4330_; 
v_i_boxed_4328_ = lean_unbox_usize(v_i_4320_);
lean_dec(v_i_4320_);
v_stop_boxed_4329_ = lean_unbox_usize(v_stop_4321_);
lean_dec(v_stop_4321_);
v_res_4330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(v_00_u03b1_4317_, v_todo_4318_, v_as_4319_, v_i_boxed_4328_, v_stop_boxed_4329_, v_b_4322_, v___y_4323_, v___y_4324_, v___y_4325_, v___y_4326_);
lean_dec(v___y_4326_);
lean_dec_ref(v___y_4325_);
lean_dec(v___y_4324_);
lean_dec_ref(v___y_4323_);
lean_dec_ref(v_as_4319_);
return v_res_4330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object* v_00_u03b1_4331_, lean_object* v___x_4332_, lean_object* v_k_4333_, lean_object* v_todo_4334_, lean_object* v_range_4335_, lean_object* v_b_4336_, lean_object* v_i_4337_, lean_object* v_hs_4338_, lean_object* v_hl_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_){
_start:
{
lean_object* v___x_4345_; 
v___x_4345_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v___x_4332_, v_k_4333_, v_todo_4334_, v_range_4335_, v_b_4336_, v_i_4337_, v___y_4340_, v___y_4341_, v___y_4342_, v___y_4343_);
return v___x_4345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4346_, lean_object* v___x_4347_, lean_object* v_k_4348_, lean_object* v_todo_4349_, lean_object* v_range_4350_, lean_object* v_b_4351_, lean_object* v_i_4352_, lean_object* v_hs_4353_, lean_object* v_hl_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_){
_start:
{
lean_object* v_res_4360_; 
v_res_4360_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(v_00_u03b1_4346_, v___x_4347_, v_k_4348_, v_todo_4349_, v_range_4350_, v_b_4351_, v_i_4352_, v_hs_4353_, v_hl_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
lean_dec(v___y_4358_);
lean_dec_ref(v___y_4357_);
lean_dec(v___y_4356_);
lean_dec_ref(v___y_4355_);
lean_dec(v_i_4352_);
lean_dec_ref(v_range_4350_);
lean_dec(v_k_4348_);
lean_dec_ref(v___x_4347_);
return v_res_4360_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(lean_object* v_00_u03b1_4361_, lean_object* v_cs_4362_, lean_object* v_todo_4363_, lean_object* v_init_4364_, lean_object* v_x_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_){
_start:
{
lean_object* v___x_4371_; 
v___x_4371_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_4362_, v_todo_4363_, v_init_4364_, v_x_4365_, v___y_4366_, v___y_4367_, v___y_4368_, v___y_4369_);
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4372_, lean_object* v_cs_4373_, lean_object* v_todo_4374_, lean_object* v_init_4375_, lean_object* v_x_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_){
_start:
{
lean_object* v_res_4382_; 
v_res_4382_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(v_00_u03b1_4372_, v_cs_4373_, v_todo_4374_, v_init_4375_, v_x_4376_, v___y_4377_, v___y_4378_, v___y_4379_, v___y_4380_);
lean_dec(v___y_4380_);
lean_dec_ref(v___y_4379_);
lean_dec(v___y_4378_);
lean_dec_ref(v___y_4377_);
lean_dec_ref(v_cs_4373_);
return v_res_4382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(lean_object* v_00_u03b1_4383_, lean_object* v_n_4384_, lean_object* v_todo_4385_, lean_object* v_as_4386_, size_t v_i_4387_, size_t v_stop_4388_, lean_object* v_b_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_, lean_object* v___y_4393_){
_start:
{
lean_object* v___x_4395_; 
v___x_4395_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_4384_, v_todo_4385_, v_as_4386_, v_i_4387_, v_stop_4388_, v_b_4389_, v___y_4390_, v___y_4391_, v___y_4392_, v___y_4393_);
return v___x_4395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___boxed(lean_object* v_00_u03b1_4396_, lean_object* v_n_4397_, lean_object* v_todo_4398_, lean_object* v_as_4399_, lean_object* v_i_4400_, lean_object* v_stop_4401_, lean_object* v_b_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_){
_start:
{
size_t v_i_boxed_4408_; size_t v_stop_boxed_4409_; lean_object* v_res_4410_; 
v_i_boxed_4408_ = lean_unbox_usize(v_i_4400_);
lean_dec(v_i_4400_);
v_stop_boxed_4409_ = lean_unbox_usize(v_stop_4401_);
lean_dec(v_stop_4401_);
v_res_4410_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(v_00_u03b1_4396_, v_n_4397_, v_todo_4398_, v_as_4399_, v_i_boxed_4408_, v_stop_boxed_4409_, v_b_4402_, v___y_4403_, v___y_4404_, v___y_4405_, v___y_4406_);
lean_dec(v___y_4406_);
lean_dec_ref(v___y_4405_);
lean_dec(v___y_4404_);
lean_dec_ref(v___y_4403_);
lean_dec_ref(v_as_4399_);
lean_dec(v_n_4397_);
return v_res_4410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(lean_object* v_00_u03b1_4411_, lean_object* v___x_4412_, lean_object* v_k_4413_, lean_object* v_n_4414_, lean_object* v_todo_4415_, lean_object* v_range_4416_, lean_object* v_b_4417_, lean_object* v_i_4418_, lean_object* v_hs_4419_, lean_object* v_hl_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_){
_start:
{
lean_object* v___x_4426_; 
v___x_4426_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v___x_4412_, v_k_4413_, v_n_4414_, v_todo_4415_, v_range_4416_, v_b_4417_, v_i_4418_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_);
return v___x_4426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___boxed(lean_object* v_00_u03b1_4427_, lean_object* v___x_4428_, lean_object* v_k_4429_, lean_object* v_n_4430_, lean_object* v_todo_4431_, lean_object* v_range_4432_, lean_object* v_b_4433_, lean_object* v_i_4434_, lean_object* v_hs_4435_, lean_object* v_hl_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_){
_start:
{
lean_object* v_res_4442_; 
v_res_4442_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(v_00_u03b1_4427_, v___x_4428_, v_k_4429_, v_n_4430_, v_todo_4431_, v_range_4432_, v_b_4433_, v_i_4434_, v_hs_4435_, v_hl_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
lean_dec(v___y_4440_);
lean_dec_ref(v___y_4439_);
lean_dec(v___y_4438_);
lean_dec_ref(v___y_4437_);
lean_dec(v_i_4434_);
lean_dec_ref(v_range_4432_);
lean_dec(v_n_4430_);
lean_dec(v_k_4429_);
lean_dec_ref(v___x_4428_);
return v_res_4442_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(lean_object* v_00_u03b1_4443_, lean_object* v_cs_4444_, lean_object* v_n_4445_, lean_object* v_todo_4446_, lean_object* v_init_4447_, lean_object* v_x_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_){
_start:
{
lean_object* v___x_4454_; 
v___x_4454_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_4444_, v_n_4445_, v_todo_4446_, v_init_4447_, v_x_4448_, v___y_4449_, v___y_4450_, v___y_4451_, v___y_4452_);
return v___x_4454_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___boxed(lean_object* v_00_u03b1_4455_, lean_object* v_cs_4456_, lean_object* v_n_4457_, lean_object* v_todo_4458_, lean_object* v_init_4459_, lean_object* v_x_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(v_00_u03b1_4455_, v_cs_4456_, v_n_4457_, v_todo_4458_, v_init_4459_, v_x_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_);
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
lean_dec(v_n_4457_);
lean_dec_ref(v_cs_4456_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_4467_, lean_object* v___x_4468_, lean_object* v_k_4469_, lean_object* v_todo_4470_, lean_object* v_range_4471_, lean_object* v_b_4472_, lean_object* v_i_4473_, lean_object* v_hs_4474_, lean_object* v_hl_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_){
_start:
{
lean_object* v___x_4481_; 
v___x_4481_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_4468_, v_k_4469_, v_todo_4470_, v_range_4471_, v_b_4472_, v_i_4473_, v___y_4476_, v___y_4477_, v___y_4478_, v___y_4479_);
return v___x_4481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4482_, lean_object* v___x_4483_, lean_object* v_k_4484_, lean_object* v_todo_4485_, lean_object* v_range_4486_, lean_object* v_b_4487_, lean_object* v_i_4488_, lean_object* v_hs_4489_, lean_object* v_hl_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_){
_start:
{
lean_object* v_res_4496_; 
v_res_4496_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(v_00_u03b1_4482_, v___x_4483_, v_k_4484_, v_todo_4485_, v_range_4486_, v_b_4487_, v_i_4488_, v_hs_4489_, v_hl_4490_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_);
lean_dec(v___y_4494_);
lean_dec_ref(v___y_4493_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
lean_dec_ref(v_range_4486_);
lean_dec(v_k_4484_);
lean_dec_ref(v___x_4483_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_4497_, lean_object* v_cs_4498_, lean_object* v_todo_4499_, lean_object* v_init_4500_, lean_object* v_x_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_){
_start:
{
lean_object* v___x_4507_; 
v___x_4507_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_4498_, v_todo_4499_, v_init_4500_, v_x_4501_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_4508_, lean_object* v_cs_4509_, lean_object* v_todo_4510_, lean_object* v_init_4511_, lean_object* v_x_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_, lean_object* v___y_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_){
_start:
{
lean_object* v_res_4518_; 
v_res_4518_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(v_00_u03b1_4508_, v_cs_4509_, v_todo_4510_, v_init_4511_, v_x_4512_, v___y_4513_, v___y_4514_, v___y_4515_, v___y_4516_);
lean_dec(v___y_4516_);
lean_dec_ref(v___y_4515_);
lean_dec(v___y_4514_);
lean_dec_ref(v___y_4513_);
lean_dec_ref(v_cs_4509_);
return v_res_4518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_4519_, lean_object* v___x_4520_, lean_object* v_k_4521_, lean_object* v_n_4522_, lean_object* v_todo_4523_, lean_object* v_range_4524_, lean_object* v_b_4525_, lean_object* v_i_4526_, lean_object* v_hs_4527_, lean_object* v_hl_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_){
_start:
{
lean_object* v___x_4534_; 
v___x_4534_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_4520_, v_k_4521_, v_n_4522_, v_todo_4523_, v_range_4524_, v_b_4525_, v_i_4526_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_);
return v___x_4534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b1_4535_, lean_object* v___x_4536_, lean_object* v_k_4537_, lean_object* v_n_4538_, lean_object* v_todo_4539_, lean_object* v_range_4540_, lean_object* v_b_4541_, lean_object* v_i_4542_, lean_object* v_hs_4543_, lean_object* v_hl_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_){
_start:
{
lean_object* v_res_4550_; 
v_res_4550_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(v_00_u03b1_4535_, v___x_4536_, v_k_4537_, v_n_4538_, v_todo_4539_, v_range_4540_, v_b_4541_, v_i_4542_, v_hs_4543_, v_hl_4544_, v___y_4545_, v___y_4546_, v___y_4547_, v___y_4548_);
lean_dec(v___y_4548_);
lean_dec_ref(v___y_4547_);
lean_dec(v___y_4546_);
lean_dec_ref(v___y_4545_);
lean_dec_ref(v_range_4540_);
lean_dec(v_n_4538_);
lean_dec(v_k_4537_);
lean_dec_ref(v___x_4536_);
return v_res_4550_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(lean_object* v_00_u03b1_4551_, lean_object* v_cs_4552_, lean_object* v_n_4553_, lean_object* v_todo_4554_, lean_object* v_init_4555_, lean_object* v_x_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_){
_start:
{
lean_object* v___x_4562_; 
v___x_4562_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_4552_, v_n_4553_, v_todo_4554_, v_init_4555_, v_x_4556_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_);
return v___x_4562_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___boxed(lean_object* v_00_u03b1_4563_, lean_object* v_cs_4564_, lean_object* v_n_4565_, lean_object* v_todo_4566_, lean_object* v_init_4567_, lean_object* v_x_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_){
_start:
{
lean_object* v_res_4574_; 
v_res_4574_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(v_00_u03b1_4563_, v_cs_4564_, v_n_4565_, v_todo_4566_, v_init_4567_, v_x_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_);
lean_dec(v___y_4572_);
lean_dec_ref(v___y_4571_);
lean_dec(v___y_4570_);
lean_dec_ref(v___y_4569_);
lean_dec(v_n_4565_);
lean_dec_ref(v_cs_4564_);
return v_res_4574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(lean_object* v_result_4575_, lean_object* v_k_4576_, lean_object* v_c_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_){
_start:
{
lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; 
v___x_4583_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_4576_);
v___x_4584_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_4585_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_4583_, v___x_4584_, v_c_4577_, v_result_4575_, v___y_4578_, v___y_4579_, v___y_4580_, v___y_4581_);
return v___x_4585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed(lean_object* v_result_4586_, lean_object* v_k_4587_, lean_object* v_c_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_){
_start:
{
lean_object* v_res_4594_; 
v_res_4594_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(v_result_4586_, v_k_4587_, v_c_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_);
lean_dec(v___y_4592_);
lean_dec_ref(v___y_4591_);
lean_dec(v___y_4590_);
lean_dec_ref(v___y_4589_);
lean_dec(v_k_4587_);
return v_res_4594_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(lean_object* v_f_4595_, lean_object* v_keys_4596_, lean_object* v_vals_4597_, lean_object* v_i_4598_, lean_object* v_acc_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_){
_start:
{
lean_object* v___x_4605_; uint8_t v___x_4606_; 
v___x_4605_ = lean_array_get_size(v_keys_4596_);
v___x_4606_ = lean_nat_dec_lt(v_i_4598_, v___x_4605_);
if (v___x_4606_ == 0)
{
lean_object* v___x_4607_; 
lean_dec(v_i_4598_);
lean_dec_ref(v_f_4595_);
v___x_4607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4607_, 0, v_acc_4599_);
return v___x_4607_;
}
else
{
lean_object* v_k_4608_; lean_object* v_v_4609_; lean_object* v___x_4610_; 
v_k_4608_ = lean_array_fget_borrowed(v_keys_4596_, v_i_4598_);
v_v_4609_ = lean_array_fget_borrowed(v_vals_4597_, v_i_4598_);
lean_inc_ref(v_f_4595_);
lean_inc(v___y_4603_);
lean_inc_ref(v___y_4602_);
lean_inc(v___y_4601_);
lean_inc_ref(v___y_4600_);
lean_inc(v_v_4609_);
lean_inc(v_k_4608_);
v___x_4610_ = lean_apply_8(v_f_4595_, v_acc_4599_, v_k_4608_, v_v_4609_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, lean_box(0));
if (lean_obj_tag(v___x_4610_) == 0)
{
lean_object* v_a_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; 
v_a_4611_ = lean_ctor_get(v___x_4610_, 0);
lean_inc(v_a_4611_);
lean_dec_ref_known(v___x_4610_, 1);
v___x_4612_ = lean_unsigned_to_nat(1u);
v___x_4613_ = lean_nat_add(v_i_4598_, v___x_4612_);
lean_dec(v_i_4598_);
v_i_4598_ = v___x_4613_;
v_acc_4599_ = v_a_4611_;
goto _start;
}
else
{
lean_dec(v_i_4598_);
lean_dec_ref(v_f_4595_);
return v___x_4610_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_4615_, lean_object* v_keys_4616_, lean_object* v_vals_4617_, lean_object* v_i_4618_, lean_object* v_acc_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_){
_start:
{
lean_object* v_res_4625_; 
v_res_4625_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4615_, v_keys_4616_, v_vals_4617_, v_i_4618_, v_acc_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_);
lean_dec(v___y_4623_);
lean_dec_ref(v___y_4622_);
lean_dec(v___y_4621_);
lean_dec_ref(v___y_4620_);
lean_dec_ref(v_vals_4617_);
lean_dec_ref(v_keys_4616_);
return v_res_4625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4626_, lean_object* v_as_4627_, size_t v_i_4628_, size_t v_stop_4629_, lean_object* v_b_4630_, lean_object* v___y_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_){
_start:
{
lean_object* v_a_4637_; lean_object* v___y_4642_; uint8_t v___x_4644_; 
v___x_4644_ = lean_usize_dec_eq(v_i_4628_, v_stop_4629_);
if (v___x_4644_ == 0)
{
lean_object* v___x_4645_; 
v___x_4645_ = lean_array_uget_borrowed(v_as_4627_, v_i_4628_);
switch(lean_obj_tag(v___x_4645_))
{
case 0:
{
lean_object* v_key_4646_; lean_object* v_val_4647_; lean_object* v___x_4648_; 
v_key_4646_ = lean_ctor_get(v___x_4645_, 0);
v_val_4647_ = lean_ctor_get(v___x_4645_, 1);
lean_inc_ref(v_f_4626_);
lean_inc(v___y_4634_);
lean_inc_ref(v___y_4633_);
lean_inc(v___y_4632_);
lean_inc_ref(v___y_4631_);
lean_inc(v_val_4647_);
lean_inc(v_key_4646_);
v___x_4648_ = lean_apply_8(v_f_4626_, v_b_4630_, v_key_4646_, v_val_4647_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_, lean_box(0));
v___y_4642_ = v___x_4648_;
goto v___jp_4641_;
}
case 1:
{
lean_object* v_node_4649_; lean_object* v___x_4650_; 
v_node_4649_ = lean_ctor_get(v___x_4645_, 0);
lean_inc(v_node_4649_);
lean_inc_ref(v_f_4626_);
v___x_4650_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4626_, v_node_4649_, v_b_4630_, v___y_4631_, v___y_4632_, v___y_4633_, v___y_4634_);
v___y_4642_ = v___x_4650_;
goto v___jp_4641_;
}
default: 
{
v_a_4637_ = v_b_4630_;
goto v___jp_4636_;
}
}
}
else
{
lean_object* v___x_4651_; 
lean_dec_ref(v_f_4626_);
v___x_4651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4651_, 0, v_b_4630_);
return v___x_4651_;
}
v___jp_4636_:
{
size_t v___x_4638_; size_t v___x_4639_; 
v___x_4638_ = ((size_t)1ULL);
v___x_4639_ = lean_usize_add(v_i_4628_, v___x_4638_);
v_i_4628_ = v___x_4639_;
v_b_4630_ = v_a_4637_;
goto _start;
}
v___jp_4641_:
{
if (lean_obj_tag(v___y_4642_) == 0)
{
lean_object* v_a_4643_; 
v_a_4643_ = lean_ctor_get(v___y_4642_, 0);
lean_inc(v_a_4643_);
lean_dec_ref_known(v___y_4642_, 1);
v_a_4637_ = v_a_4643_;
goto v___jp_4636_;
}
else
{
lean_dec_ref(v_f_4626_);
return v___y_4642_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(lean_object* v_f_4652_, lean_object* v_x_4653_, lean_object* v_x_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_){
_start:
{
if (lean_obj_tag(v_x_4653_) == 0)
{
lean_object* v_es_4660_; lean_object* v___x_4662_; uint8_t v_isShared_4663_; uint8_t v_isSharedCheck_4673_; 
v_es_4660_ = lean_ctor_get(v_x_4653_, 0);
v_isSharedCheck_4673_ = !lean_is_exclusive(v_x_4653_);
if (v_isSharedCheck_4673_ == 0)
{
v___x_4662_ = v_x_4653_;
v_isShared_4663_ = v_isSharedCheck_4673_;
goto v_resetjp_4661_;
}
else
{
lean_inc(v_es_4660_);
lean_dec(v_x_4653_);
v___x_4662_ = lean_box(0);
v_isShared_4663_ = v_isSharedCheck_4673_;
goto v_resetjp_4661_;
}
v_resetjp_4661_:
{
lean_object* v___x_4664_; lean_object* v___x_4665_; uint8_t v___x_4666_; 
v___x_4664_ = lean_unsigned_to_nat(0u);
v___x_4665_ = lean_array_get_size(v_es_4660_);
v___x_4666_ = lean_nat_dec_lt(v___x_4664_, v___x_4665_);
if (v___x_4666_ == 0)
{
lean_object* v___x_4668_; 
lean_dec_ref(v_es_4660_);
lean_dec_ref(v_f_4652_);
if (v_isShared_4663_ == 0)
{
lean_ctor_set(v___x_4662_, 0, v_x_4654_);
v___x_4668_ = v___x_4662_;
goto v_reusejp_4667_;
}
else
{
lean_object* v_reuseFailAlloc_4669_; 
v_reuseFailAlloc_4669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4669_, 0, v_x_4654_);
v___x_4668_ = v_reuseFailAlloc_4669_;
goto v_reusejp_4667_;
}
v_reusejp_4667_:
{
return v___x_4668_;
}
}
else
{
size_t v___x_4670_; size_t v___x_4671_; lean_object* v___x_4672_; 
lean_del_object(v___x_4662_);
v___x_4670_ = ((size_t)0ULL);
v___x_4671_ = lean_usize_of_nat(v___x_4665_);
v___x_4672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4652_, v_es_4660_, v___x_4670_, v___x_4671_, v_x_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_);
lean_dec_ref(v_es_4660_);
return v___x_4672_;
}
}
}
else
{
lean_object* v_ks_4674_; lean_object* v_vs_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; 
v_ks_4674_ = lean_ctor_get(v_x_4653_, 0);
lean_inc_ref(v_ks_4674_);
v_vs_4675_ = lean_ctor_get(v_x_4653_, 1);
lean_inc_ref(v_vs_4675_);
lean_dec_ref_known(v_x_4653_, 2);
v___x_4676_ = lean_unsigned_to_nat(0u);
v___x_4677_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4652_, v_ks_4674_, v_vs_4675_, v___x_4676_, v_x_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_);
lean_dec_ref(v_vs_4675_);
lean_dec_ref(v_ks_4674_);
return v___x_4677_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg___boxed(lean_object* v_f_4678_, lean_object* v_x_4679_, lean_object* v_x_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_){
_start:
{
lean_object* v_res_4686_; 
v_res_4686_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4678_, v_x_4679_, v_x_4680_, v___y_4681_, v___y_4682_, v___y_4683_, v___y_4684_);
lean_dec(v___y_4684_);
lean_dec_ref(v___y_4683_);
lean_dec(v___y_4682_);
lean_dec_ref(v___y_4681_);
return v_res_4686_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_4687_, lean_object* v_as_4688_, lean_object* v_i_4689_, lean_object* v_stop_4690_, lean_object* v_b_4691_, lean_object* v___y_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_){
_start:
{
size_t v_i_boxed_4697_; size_t v_stop_boxed_4698_; lean_object* v_res_4699_; 
v_i_boxed_4697_ = lean_unbox_usize(v_i_4689_);
lean_dec(v_i_4689_);
v_stop_boxed_4698_ = lean_unbox_usize(v_stop_4690_);
lean_dec(v_stop_4690_);
v_res_4699_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4687_, v_as_4688_, v_i_boxed_4697_, v_stop_boxed_4698_, v_b_4691_, v___y_4692_, v___y_4693_, v___y_4694_, v___y_4695_);
lean_dec(v___y_4695_);
lean_dec_ref(v___y_4694_);
lean_dec(v___y_4693_);
lean_dec_ref(v___y_4692_);
lean_dec_ref(v_as_4688_);
return v_res_4699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(lean_object* v_e_4700_, uint8_t v___x_4701_, lean_object* v___f_4702_, lean_object* v_d_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_){
_start:
{
uint8_t v___x_4709_; lean_object* v___x_4710_; 
v___x_4709_ = 0;
v___x_4710_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_4700_, v___x_4709_, v___x_4701_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
if (lean_obj_tag(v___x_4710_) == 0)
{
lean_object* v_a_4711_; lean_object* v___x_4713_; uint8_t v_isShared_4714_; uint8_t v_isSharedCheck_4727_; 
v_a_4711_ = lean_ctor_get(v___x_4710_, 0);
v_isSharedCheck_4727_ = !lean_is_exclusive(v___x_4710_);
if (v_isSharedCheck_4727_ == 0)
{
v___x_4713_ = v___x_4710_;
v_isShared_4714_ = v_isSharedCheck_4727_;
goto v_resetjp_4712_;
}
else
{
lean_inc(v_a_4711_);
lean_dec(v___x_4710_);
v___x_4713_ = lean_box(0);
v_isShared_4714_ = v_isSharedCheck_4727_;
goto v_resetjp_4712_;
}
v_resetjp_4712_:
{
lean_object* v_fst_4715_; 
v_fst_4715_ = lean_ctor_get(v_a_4711_, 0);
lean_inc(v_fst_4715_);
if (lean_obj_tag(v_fst_4715_) == 0)
{
lean_object* v___x_4716_; lean_object* v___x_4717_; 
lean_del_object(v___x_4713_);
lean_dec(v_a_4711_);
v___x_4716_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_4717_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v___f_4702_, v_d_4703_, v___x_4716_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
return v___x_4717_;
}
else
{
lean_object* v_snd_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; 
lean_dec_ref(v___f_4702_);
v_snd_4718_ = lean_ctor_get(v_a_4711_, 1);
lean_inc(v_snd_4718_);
lean_dec(v_a_4711_);
v___x_4719_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_4703_);
v___x_4720_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_4703_, v_fst_4715_);
lean_dec(v_fst_4715_);
lean_dec_ref(v_d_4703_);
if (lean_obj_tag(v___x_4720_) == 0)
{
lean_object* v___x_4722_; 
lean_dec(v_snd_4718_);
if (v_isShared_4714_ == 0)
{
lean_ctor_set(v___x_4713_, 0, v___x_4719_);
v___x_4722_ = v___x_4713_;
goto v_reusejp_4721_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4719_);
v___x_4722_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4721_;
}
v_reusejp_4721_:
{
return v___x_4722_;
}
}
else
{
lean_object* v_val_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; 
lean_del_object(v___x_4713_);
v_val_4724_ = lean_ctor_get(v___x_4720_, 0);
lean_inc(v_val_4724_);
lean_dec_ref_known(v___x_4720_, 1);
v___x_4725_ = lean_unsigned_to_nat(0u);
v___x_4726_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_4725_, v_snd_4718_, v_val_4724_, v___x_4719_, v___y_4704_, v___y_4705_, v___y_4706_, v___y_4707_);
return v___x_4726_;
}
}
}
}
else
{
lean_object* v_a_4728_; lean_object* v___x_4730_; uint8_t v_isShared_4731_; uint8_t v_isSharedCheck_4735_; 
lean_dec_ref(v_d_4703_);
lean_dec_ref(v___f_4702_);
v_a_4728_ = lean_ctor_get(v___x_4710_, 0);
v_isSharedCheck_4735_ = !lean_is_exclusive(v___x_4710_);
if (v_isSharedCheck_4735_ == 0)
{
v___x_4730_ = v___x_4710_;
v_isShared_4731_ = v_isSharedCheck_4735_;
goto v_resetjp_4729_;
}
else
{
lean_inc(v_a_4728_);
lean_dec(v___x_4710_);
v___x_4730_ = lean_box(0);
v_isShared_4731_ = v_isSharedCheck_4735_;
goto v_resetjp_4729_;
}
v_resetjp_4729_:
{
lean_object* v___x_4733_; 
if (v_isShared_4731_ == 0)
{
v___x_4733_ = v___x_4730_;
goto v_reusejp_4732_;
}
else
{
lean_object* v_reuseFailAlloc_4734_; 
v_reuseFailAlloc_4734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4734_, 0, v_a_4728_);
v___x_4733_ = v_reuseFailAlloc_4734_;
goto v_reusejp_4732_;
}
v_reusejp_4732_:
{
return v___x_4733_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1___boxed(lean_object* v_e_4736_, lean_object* v___x_4737_, lean_object* v___f_4738_, lean_object* v_d_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_){
_start:
{
uint8_t v___x_1524__boxed_4745_; lean_object* v_res_4746_; 
v___x_1524__boxed_4745_ = lean_unbox(v___x_4737_);
v_res_4746_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_4736_, v___x_1524__boxed_4745_, v___f_4738_, v_d_4739_, v___y_4740_, v___y_4741_, v___y_4742_, v___y_4743_);
lean_dec(v___y_4743_);
lean_dec_ref(v___y_4742_);
lean_dec(v___y_4741_);
lean_dec_ref(v___y_4740_);
return v_res_4746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg(lean_object* v_d_4748_, lean_object* v_e_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_, lean_object* v_a_4752_, lean_object* v_a_4753_){
_start:
{
lean_object* v___y_4756_; lean_object* v___x_4773_; uint8_t v_transparency_4774_; lean_object* v___f_4775_; uint8_t v___x_4776_; uint8_t v___x_4777_; uint8_t v___x_4778_; 
v___x_4773_ = l_Lean_Meta_Context_config(v_a_4750_);
v_transparency_4774_ = lean_ctor_get_uint8(v___x_4773_, 9);
lean_dec_ref(v___x_4773_);
v___f_4775_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0));
v___x_4776_ = 1;
v___x_4777_ = 2;
v___x_4778_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4774_, v___x_4777_);
if (v___x_4778_ == 0)
{
lean_object* v_keyedConfig_4779_; uint8_t v_trackZetaDelta_4780_; lean_object* v_zetaDeltaSet_4781_; lean_object* v_lctx_4782_; lean_object* v_localInstances_4783_; lean_object* v_defEqCtx_x3f_4784_; lean_object* v_synthPendingDepth_4785_; lean_object* v_customCanUnfoldPredicate_x3f_4786_; uint8_t v_univApprox_4787_; uint8_t v_inTypeClassResolution_4788_; uint8_t v_cacheInferType_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; 
v_keyedConfig_4779_ = lean_ctor_get(v_a_4750_, 0);
v_trackZetaDelta_4780_ = lean_ctor_get_uint8(v_a_4750_, sizeof(void*)*7);
v_zetaDeltaSet_4781_ = lean_ctor_get(v_a_4750_, 1);
v_lctx_4782_ = lean_ctor_get(v_a_4750_, 2);
v_localInstances_4783_ = lean_ctor_get(v_a_4750_, 3);
v_defEqCtx_x3f_4784_ = lean_ctor_get(v_a_4750_, 4);
v_synthPendingDepth_4785_ = lean_ctor_get(v_a_4750_, 5);
v_customCanUnfoldPredicate_x3f_4786_ = lean_ctor_get(v_a_4750_, 6);
v_univApprox_4787_ = lean_ctor_get_uint8(v_a_4750_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4788_ = lean_ctor_get_uint8(v_a_4750_, sizeof(void*)*7 + 2);
v_cacheInferType_4789_ = lean_ctor_get_uint8(v_a_4750_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4779_);
v___x_4790_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4777_, v_keyedConfig_4779_);
lean_inc(v_customCanUnfoldPredicate_x3f_4786_);
lean_inc(v_synthPendingDepth_4785_);
lean_inc(v_defEqCtx_x3f_4784_);
lean_inc_ref(v_localInstances_4783_);
lean_inc_ref(v_lctx_4782_);
lean_inc(v_zetaDeltaSet_4781_);
v___x_4791_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4791_, 0, v___x_4790_);
lean_ctor_set(v___x_4791_, 1, v_zetaDeltaSet_4781_);
lean_ctor_set(v___x_4791_, 2, v_lctx_4782_);
lean_ctor_set(v___x_4791_, 3, v_localInstances_4783_);
lean_ctor_set(v___x_4791_, 4, v_defEqCtx_x3f_4784_);
lean_ctor_set(v___x_4791_, 5, v_synthPendingDepth_4785_);
lean_ctor_set(v___x_4791_, 6, v_customCanUnfoldPredicate_x3f_4786_);
lean_ctor_set_uint8(v___x_4791_, sizeof(void*)*7, v_trackZetaDelta_4780_);
lean_ctor_set_uint8(v___x_4791_, sizeof(void*)*7 + 1, v_univApprox_4787_);
lean_ctor_set_uint8(v___x_4791_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4788_);
lean_ctor_set_uint8(v___x_4791_, sizeof(void*)*7 + 3, v_cacheInferType_4789_);
v___x_4792_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_4749_, v___x_4776_, v___f_4775_, v_d_4748_, v___x_4791_, v_a_4751_, v_a_4752_, v_a_4753_);
lean_dec_ref_known(v___x_4791_, 7);
v___y_4756_ = v___x_4792_;
goto v___jp_4755_;
}
else
{
lean_object* v___x_4793_; 
v___x_4793_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_4749_, v___x_4776_, v___f_4775_, v_d_4748_, v_a_4750_, v_a_4751_, v_a_4752_, v_a_4753_);
v___y_4756_ = v___x_4793_;
goto v___jp_4755_;
}
v___jp_4755_:
{
if (lean_obj_tag(v___y_4756_) == 0)
{
lean_object* v_a_4757_; lean_object* v___x_4759_; uint8_t v_isShared_4760_; uint8_t v_isSharedCheck_4764_; 
v_a_4757_ = lean_ctor_get(v___y_4756_, 0);
v_isSharedCheck_4764_ = !lean_is_exclusive(v___y_4756_);
if (v_isSharedCheck_4764_ == 0)
{
v___x_4759_ = v___y_4756_;
v_isShared_4760_ = v_isSharedCheck_4764_;
goto v_resetjp_4758_;
}
else
{
lean_inc(v_a_4757_);
lean_dec(v___y_4756_);
v___x_4759_ = lean_box(0);
v_isShared_4760_ = v_isSharedCheck_4764_;
goto v_resetjp_4758_;
}
v_resetjp_4758_:
{
lean_object* v___x_4762_; 
if (v_isShared_4760_ == 0)
{
v___x_4762_ = v___x_4759_;
goto v_reusejp_4761_;
}
else
{
lean_object* v_reuseFailAlloc_4763_; 
v_reuseFailAlloc_4763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4763_, 0, v_a_4757_);
v___x_4762_ = v_reuseFailAlloc_4763_;
goto v_reusejp_4761_;
}
v_reusejp_4761_:
{
return v___x_4762_;
}
}
}
else
{
lean_object* v_a_4765_; lean_object* v___x_4767_; uint8_t v_isShared_4768_; uint8_t v_isSharedCheck_4772_; 
v_a_4765_ = lean_ctor_get(v___y_4756_, 0);
v_isSharedCheck_4772_ = !lean_is_exclusive(v___y_4756_);
if (v_isSharedCheck_4772_ == 0)
{
v___x_4767_ = v___y_4756_;
v_isShared_4768_ = v_isSharedCheck_4772_;
goto v_resetjp_4766_;
}
else
{
lean_inc(v_a_4765_);
lean_dec(v___y_4756_);
v___x_4767_ = lean_box(0);
v_isShared_4768_ = v_isSharedCheck_4772_;
goto v_resetjp_4766_;
}
v_resetjp_4766_:
{
lean_object* v___x_4770_; 
if (v_isShared_4768_ == 0)
{
v___x_4770_ = v___x_4767_;
goto v_reusejp_4769_;
}
else
{
lean_object* v_reuseFailAlloc_4771_; 
v_reuseFailAlloc_4771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4771_, 0, v_a_4765_);
v___x_4770_ = v_reuseFailAlloc_4771_;
goto v_reusejp_4769_;
}
v_reusejp_4769_:
{
return v___x_4770_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___boxed(lean_object* v_d_4794_, lean_object* v_e_4795_, lean_object* v_a_4796_, lean_object* v_a_4797_, lean_object* v_a_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_){
_start:
{
lean_object* v_res_4801_; 
v_res_4801_ = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_4794_, v_e_4795_, v_a_4796_, v_a_4797_, v_a_4798_, v_a_4799_);
lean_dec(v_a_4799_);
lean_dec_ref(v_a_4798_);
lean_dec(v_a_4797_);
lean_dec_ref(v_a_4796_);
return v_res_4801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify(lean_object* v_00_u03b1_4802_, lean_object* v_d_4803_, lean_object* v_e_4804_, lean_object* v_a_4805_, lean_object* v_a_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_){
_start:
{
lean_object* v___x_4810_; 
v___x_4810_ = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_4803_, v_e_4804_, v_a_4805_, v_a_4806_, v_a_4807_, v_a_4808_);
return v___x_4810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___boxed(lean_object* v_00_u03b1_4811_, lean_object* v_d_4812_, lean_object* v_e_4813_, lean_object* v_a_4814_, lean_object* v_a_4815_, lean_object* v_a_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_){
_start:
{
lean_object* v_res_4819_; 
v_res_4819_ = l_Lean_Meta_DiscrTree_getUnify(v_00_u03b1_4811_, v_d_4812_, v_e_4813_, v_a_4814_, v_a_4815_, v_a_4816_, v_a_4817_);
lean_dec(v_a_4817_);
lean_dec_ref(v_a_4816_);
lean_dec(v_a_4815_);
lean_dec_ref(v_a_4814_);
return v_res_4819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(lean_object* v_map_4820_, lean_object* v_f_4821_, lean_object* v_init_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_){
_start:
{
lean_object* v___x_4828_; 
v___x_4828_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4821_, v_map_4820_, v_init_4822_, v___y_4823_, v___y_4824_, v___y_4825_, v___y_4826_);
return v___x_4828_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg___boxed(lean_object* v_map_4829_, lean_object* v_f_4830_, lean_object* v_init_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_){
_start:
{
lean_object* v_res_4837_; 
v_res_4837_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(v_map_4829_, v_f_4830_, v_init_4831_, v___y_4832_, v___y_4833_, v___y_4834_, v___y_4835_);
lean_dec(v___y_4835_);
lean_dec_ref(v___y_4834_);
lean_dec(v___y_4833_);
lean_dec_ref(v___y_4832_);
return v_res_4837_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(lean_object* v_00_u03c3_4838_, lean_object* v_00_u03b2_4839_, lean_object* v_map_4840_, lean_object* v_f_4841_, lean_object* v_init_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_){
_start:
{
lean_object* v___x_4848_; 
v___x_4848_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4841_, v_map_4840_, v_init_4842_, v___y_4843_, v___y_4844_, v___y_4845_, v___y_4846_);
return v___x_4848_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___boxed(lean_object* v_00_u03c3_4849_, lean_object* v_00_u03b2_4850_, lean_object* v_map_4851_, lean_object* v_f_4852_, lean_object* v_init_4853_, lean_object* v___y_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_, lean_object* v___y_4857_, lean_object* v___y_4858_){
_start:
{
lean_object* v_res_4859_; 
v_res_4859_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(v_00_u03c3_4849_, v_00_u03b2_4850_, v_map_4851_, v_f_4852_, v_init_4853_, v___y_4854_, v___y_4855_, v___y_4856_, v___y_4857_);
lean_dec(v___y_4857_);
lean_dec_ref(v___y_4856_);
lean_dec(v___y_4855_);
lean_dec_ref(v___y_4854_);
return v_res_4859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(lean_object* v_00_u03c3_4860_, lean_object* v_00_u03b1_4861_, lean_object* v_00_u03b2_4862_, lean_object* v_f_4863_, lean_object* v_x_4864_, lean_object* v_x_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_){
_start:
{
lean_object* v___x_4871_; 
v___x_4871_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4863_, v_x_4864_, v_x_4865_, v___y_4866_, v___y_4867_, v___y_4868_, v___y_4869_);
return v___x_4871_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___boxed(lean_object* v_00_u03c3_4872_, lean_object* v_00_u03b1_4873_, lean_object* v_00_u03b2_4874_, lean_object* v_f_4875_, lean_object* v_x_4876_, lean_object* v_x_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_, lean_object* v___y_4880_, lean_object* v___y_4881_, lean_object* v___y_4882_){
_start:
{
lean_object* v_res_4883_; 
v_res_4883_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(v_00_u03c3_4872_, v_00_u03b1_4873_, v_00_u03b2_4874_, v_f_4875_, v_x_4876_, v_x_4877_, v___y_4878_, v___y_4879_, v___y_4880_, v___y_4881_);
lean_dec(v___y_4881_);
lean_dec_ref(v___y_4880_);
lean_dec(v___y_4879_);
lean_dec_ref(v___y_4878_);
return v_res_4883_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4884_, lean_object* v_00_u03b2_4885_, lean_object* v_00_u03c3_4886_, lean_object* v_f_4887_, lean_object* v_as_4888_, size_t v_i_4889_, size_t v_stop_4890_, lean_object* v_b_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_, lean_object* v___y_4894_, lean_object* v___y_4895_){
_start:
{
lean_object* v___x_4897_; 
v___x_4897_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4887_, v_as_4888_, v_i_4889_, v_stop_4890_, v_b_4891_, v___y_4892_, v___y_4893_, v___y_4894_, v___y_4895_);
return v___x_4897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4898_, lean_object* v_00_u03b2_4899_, lean_object* v_00_u03c3_4900_, lean_object* v_f_4901_, lean_object* v_as_4902_, lean_object* v_i_4903_, lean_object* v_stop_4904_, lean_object* v_b_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_, lean_object* v___y_4909_, lean_object* v___y_4910_){
_start:
{
size_t v_i_boxed_4911_; size_t v_stop_boxed_4912_; lean_object* v_res_4913_; 
v_i_boxed_4911_ = lean_unbox_usize(v_i_4903_);
lean_dec(v_i_4903_);
v_stop_boxed_4912_ = lean_unbox_usize(v_stop_4904_);
lean_dec(v_stop_4904_);
v_res_4913_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(v_00_u03b1_4898_, v_00_u03b2_4899_, v_00_u03c3_4900_, v_f_4901_, v_as_4902_, v_i_boxed_4911_, v_stop_boxed_4912_, v_b_4905_, v___y_4906_, v___y_4907_, v___y_4908_, v___y_4909_);
lean_dec(v___y_4909_);
lean_dec_ref(v___y_4908_);
lean_dec(v___y_4907_);
lean_dec_ref(v___y_4906_);
lean_dec_ref(v_as_4902_);
return v_res_4913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(lean_object* v_00_u03c3_4914_, lean_object* v_00_u03b1_4915_, lean_object* v_00_u03b2_4916_, lean_object* v_f_4917_, lean_object* v_keys_4918_, lean_object* v_vals_4919_, lean_object* v_heq_4920_, lean_object* v_i_4921_, lean_object* v_acc_4922_, lean_object* v___y_4923_, lean_object* v___y_4924_, lean_object* v___y_4925_, lean_object* v___y_4926_){
_start:
{
lean_object* v___x_4928_; 
v___x_4928_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4917_, v_keys_4918_, v_vals_4919_, v_i_4921_, v_acc_4922_, v___y_4923_, v___y_4924_, v___y_4925_, v___y_4926_);
return v___x_4928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03c3_4929_, lean_object* v_00_u03b1_4930_, lean_object* v_00_u03b2_4931_, lean_object* v_f_4932_, lean_object* v_keys_4933_, lean_object* v_vals_4934_, lean_object* v_heq_4935_, lean_object* v_i_4936_, lean_object* v_acc_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_){
_start:
{
lean_object* v_res_4943_; 
v_res_4943_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(v_00_u03c3_4929_, v_00_u03b1_4930_, v_00_u03b2_4931_, v_f_4932_, v_keys_4933_, v_vals_4934_, v_heq_4935_, v_i_4936_, v_acc_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_);
lean_dec(v___y_4941_);
lean_dec_ref(v___y_4940_);
lean_dec(v___y_4939_);
lean_dec_ref(v___y_4938_);
lean_dec_ref(v_vals_4934_);
lean_dec_ref(v_keys_4933_);
return v_res_4943_;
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
