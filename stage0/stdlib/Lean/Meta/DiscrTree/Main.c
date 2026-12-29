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
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_ptr_tag(v___x_33_) == 0)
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
if (lean_ptr_tag(v_x_64_) == 5)
{
lean_object* v_fn_71_; lean_object* v_arg_72_; lean_object* v___x_73_; 
v_fn_71_ = lean_ctor_get(v_x_64_, 0);
lean_inc_ref(v_fn_71_);
v_arg_72_ = lean_ctor_get(v_x_64_, 1);
lean_inc_ref_n(v_arg_72_, 2);
lean_dec_ref_known(v_x_64_, 2);
v___x_73_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_ignoreArg(v_arg_72_, v_x_63_, v_infos_62_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
if (lean_ptr_tag(v___x_73_) == 0)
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
switch(lean_ptr_tag(v_f_154_))
{
case 9:
{
lean_object* v_a_155_; 
lean_dec_ref(v_e_153_);
v_a_155_ = lean_ctor_get(v_f_154_, 0);
lean_inc_ref(v_a_155_);
lean_dec_ref_known(v_f_154_, 1);
if (lean_ptr_tag(v_a_155_) == 0)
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
if (!lean_is_scalar(v___x_192_))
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
else
{
return v___x_192_;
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
if (lean_ptr_tag(v___x_225_) == 0)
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
if (lean_ptr_tag(v___x_292_) == 0)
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
if (lean_ptr_tag(v___x_315_) == 0)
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
if (lean_ptr_tag(v___x_368_) == 0)
{
lean_object* v_a_369_; uint8_t v___x_370_; lean_object* v___x_371_; 
v_a_369_ = lean_ctor_get(v___x_368_, 0);
lean_inc_n(v_a_369_, 2);
lean_dec_ref_known(v___x_368_, 1);
v___x_370_ = 0;
v___x_371_ = l_Lean_Meta_unfoldDefinition_x3f(v_a_369_, v___x_370_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
if (lean_ptr_tag(v___x_371_) == 0)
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
if (!lean_is_scalar(v_a_372_))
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
else
{
lean_object* v___x_376_; 
lean_inc(v_a_369_);
v___x_376_ = l_Lean_Expr_etaExpandedStrict_x3f(v_a_369_);
if (!lean_is_scalar(v___x_376_))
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
else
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
switch(lean_ptr_tag(v_fn_400_))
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
if (lean_ptr_tag(v___x_416_) == 0)
{
lean_object* v_a_417_; uint8_t v___x_418_; lean_object* v___x_419_; 
v_a_417_ = lean_ctor_get(v___x_416_, 0);
lean_inc_n(v_a_417_, 2);
lean_dec_ref_known(v___x_416_, 1);
v___x_418_ = 0;
v___x_419_ = l_Lean_Meta_unfoldDefinition_x3f(v_a_417_, v___x_418_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
if (lean_ptr_tag(v___x_419_) == 0)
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
if (!lean_is_scalar(v_a_420_))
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
else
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
if (lean_ptr_tag(v___x_493_) == 4)
{
lean_object* v_declName_494_; lean_object* v___x_495_; 
v_declName_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc(v_declName_494_);
lean_dec_ref_known(v___x_493_, 2);
v___x_495_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_spec__0___redArg(v_declName_494_, v_a_479_);
if (lean_ptr_tag(v___x_495_) == 0)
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
if (lean_ptr_tag(v___x_486_) == 0)
{
lean_object* v_a_487_; lean_object* v___x_488_; 
v_a_487_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_a_487_);
v___x_488_ = l_Lean_Expr_etaExpandedStrict_x3f(v_a_487_);
if (!lean_is_scalar(v___x_488_))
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
else
{
return v___x_486_;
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
if (lean_ptr_tag(v___x_572_) == 0)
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
switch(lean_ptr_tag(v___x_577_))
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
if (lean_ptr_tag(v___x_621_) == 0)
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
if (lean_ptr_tag(v___x_659_) == 0)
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
if (lean_ptr_tag(v___x_586_) == 0)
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
if (lean_ptr_tag(v___x_591_) == 0)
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
if (lean_ptr_tag(v___x_742_) == 0)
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
if (lean_ptr_tag(v___y_778_) == 0)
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
if (lean_ptr_tag(v___x_837_) == 0)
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
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_906_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_907_ = lean_array_get_size(v___x_906_);
return v___x_907_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7(void){
_start:
{
lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_913_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_914_ = lean_array_get_size(v___x_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(lean_object* v_inst_915_, lean_object* v_d_916_, lean_object* v_e_917_, lean_object* v_v_918_, uint8_t v_noIndexAtArgs_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
lean_object* v___x_925_; 
v___x_925_ = l_Lean_Meta_DiscrTree_mkPath(v_e_917_, v_noIndexAtArgs_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
if (lean_ptr_tag(v___x_925_) == 0)
{
lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_950_; 
v_a_926_ = lean_ctor_get(v___x_925_, 0);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_950_ == 0)
{
v___x_928_ = v___x_925_;
v_isShared_929_ = v_isSharedCheck_950_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_dec(v___x_925_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_950_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_943_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_944_ = lean_array_get_size(v_a_926_);
v___x_945_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7);
v___x_946_ = lean_nat_dec_eq(v___x_944_, v___x_945_);
if (v___x_946_ == 0)
{
goto v___jp_935_;
}
else
{
lean_object* v___x_947_; uint8_t v___x_948_; 
v___x_947_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_948_ = l_Array_isEqvAux___redArg(v_a_926_, v___x_943_, v___x_947_, v___x_944_);
if (v___x_948_ == 0)
{
goto v___jp_935_;
}
else
{
lean_object* v___x_949_; 
lean_del_object(v___x_928_);
lean_dec(v_a_926_);
lean_dec(v_v_918_);
lean_dec_ref(v_inst_915_);
v___x_949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_949_, 0, v_d_916_);
return v___x_949_;
}
}
v___jp_930_:
{
lean_object* v___x_931_; lean_object* v___x_933_; 
v___x_931_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_915_, v_d_916_, v_a_926_, v_v_918_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 0, v___x_931_);
v___x_933_ = v___x_928_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_931_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
v___jp_935_:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_936_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_937_ = lean_array_get_size(v_a_926_);
v___x_938_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4);
v___x_939_ = lean_nat_dec_eq(v___x_937_, v___x_938_);
if (v___x_939_ == 0)
{
goto v___jp_930_;
}
else
{
lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_940_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_941_ = l_Array_isEqvAux___redArg(v_a_926_, v___x_936_, v___x_940_, v___x_937_);
if (v___x_941_ == 0)
{
goto v___jp_930_;
}
else
{
lean_object* v___x_942_; 
lean_del_object(v___x_928_);
lean_dec(v_a_926_);
lean_dec(v_v_918_);
lean_dec_ref(v_inst_915_);
v___x_942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_942_, 0, v_d_916_);
return v___x_942_;
}
}
}
}
}
else
{
lean_object* v_a_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_958_; 
lean_dec(v_v_918_);
lean_dec_ref(v_d_916_);
lean_dec_ref(v_inst_915_);
v_a_951_ = lean_ctor_get(v___x_925_, 0);
v_isSharedCheck_958_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_958_ == 0)
{
v___x_953_ = v___x_925_;
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_a_951_);
lean_dec(v___x_925_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_956_; 
if (v_isShared_954_ == 0)
{
v___x_956_ = v___x_953_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_a_951_);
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
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___boxed(lean_object* v_inst_959_, lean_object* v_d_960_, lean_object* v_e_961_, lean_object* v_v_962_, lean_object* v_noIndexAtArgs_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_969_; lean_object* v_res_970_; 
v_noIndexAtArgs_boxed_969_ = lean_unbox(v_noIndexAtArgs_963_);
v_res_970_ = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_959_, v_d_960_, v_e_961_, v_v_962_, v_noIndexAtArgs_boxed_969_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
lean_dec(v_a_967_);
lean_dec_ref(v_a_966_);
lean_dec(v_a_965_);
lean_dec_ref(v_a_964_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific(lean_object* v_00_u03b1_971_, lean_object* v_inst_972_, lean_object* v_d_973_, lean_object* v_e_974_, lean_object* v_v_975_, uint8_t v_noIndexAtArgs_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_972_, v_d_973_, v_e_974_, v_v_975_, v_noIndexAtArgs_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___boxed(lean_object* v_00_u03b1_983_, lean_object* v_inst_984_, lean_object* v_d_985_, lean_object* v_e_986_, lean_object* v_v_987_, lean_object* v_noIndexAtArgs_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_994_; lean_object* v_res_995_; 
v_noIndexAtArgs_boxed_994_ = lean_unbox(v_noIndexAtArgs_988_);
v_res_995_ = l_Lean_Meta_DiscrTree_insertIfSpecific(v_00_u03b1_983_, v_inst_984_, v_d_985_, v_e_986_, v_v_987_, v_noIndexAtArgs_boxed_994_, v_a_989_, v_a_990_, v_a_991_, v_a_992_);
lean_dec(v_a_992_);
lean_dec_ref(v_a_991_);
lean_dec(v_a_990_);
lean_dec_ref(v_a_989_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object* v_declName_996_, lean_object* v___y_997_){
_start:
{
lean_object* v___x_999_; lean_object* v_env_1000_; uint8_t v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_999_ = lean_st_ref_get(v___y_997_);
v_env_1000_ = lean_ctor_get(v___x_999_, 0);
lean_inc_ref(v_env_1000_);
lean_dec(v___x_999_);
v___x_1001_ = l_Lean_isRecCore(v_env_1000_, v_declName_996_);
lean_dec_ref(v_env_1000_);
v___x_1002_ = lean_box(v___x_1001_);
v___x_1003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object* v_declName_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v_res_1007_; 
v_res_1007_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_1004_, v___y_1005_);
lean_dec(v___y_1005_);
lean_dec(v_declName_1004_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object* v_declName_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_1008_, v___y_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object* v_declName_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(v_declName_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
lean_dec(v___y_1017_);
lean_dec_ref(v___y_1016_);
lean_dec(v_declName_1015_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object* v_a_1022_, lean_object* v_b_1023_){
_start:
{
lean_object* v_array_1025_; lean_object* v_start_1026_; lean_object* v_stop_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1044_; 
v_array_1025_ = lean_ctor_get(v_a_1022_, 0);
v_start_1026_ = lean_ctor_get(v_a_1022_, 1);
v_stop_1027_ = lean_ctor_get(v_a_1022_, 2);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_a_1022_);
if (v_isSharedCheck_1044_ == 0)
{
v___x_1029_ = v_a_1022_;
v_isShared_1030_ = v_isSharedCheck_1044_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_stop_1027_);
lean_inc(v_start_1026_);
lean_inc(v_array_1025_);
lean_dec(v_a_1022_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1044_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
uint8_t v___x_1031_; 
v___x_1031_ = lean_nat_dec_lt(v_start_1026_, v_stop_1027_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; 
lean_del_object(v___x_1029_);
lean_dec(v_stop_1027_);
lean_dec(v_start_1026_);
lean_dec_ref(v_array_1025_);
v___x_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1032_, 0, v_b_1023_);
return v___x_1032_;
}
else
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1033_ = lean_box(0);
v___x_1034_ = lean_unsigned_to_nat(1u);
v___x_1035_ = lean_nat_add(v_start_1026_, v___x_1034_);
lean_inc_ref(v_array_1025_);
if (v_isShared_1030_ == 0)
{
lean_ctor_set(v___x_1029_, 1, v___x_1035_);
v___x_1037_ = v___x_1029_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_array_1025_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v___x_1035_);
lean_ctor_set(v_reuseFailAlloc_1043_, 2, v_stop_1027_);
v___x_1037_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1038_ = lean_array_fget(v_array_1025_, v_start_1026_);
lean_dec(v_start_1026_);
lean_dec_ref(v_array_1025_);
v___x_1039_ = l_Lean_Expr_hasExprMVar(v___x_1038_);
lean_dec(v___x_1038_);
if (v___x_1039_ == 0)
{
v_a_1022_ = v___x_1037_;
v_b_1023_ = v___x_1033_;
goto _start;
}
else
{
lean_object* v___x_1041_; 
v___x_1041_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_ptr_tag(v___x_1041_) == 0)
{
lean_dec_ref_known(v___x_1041_, 1);
v_a_1022_ = v___x_1037_;
v_b_1023_ = v___x_1033_;
goto _start;
}
else
{
lean_dec_ref(v___x_1037_);
return v___x_1041_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object* v_a_1045_, lean_object* v_b_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_a_1045_, v_b_1046_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v___x_1052_; lean_object* v_env_1053_; uint8_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1052_ = lean_st_ref_get(v___y_1050_);
v_env_1053_ = lean_ctor_get(v___x_1052_, 0);
lean_inc_ref(v_env_1053_);
lean_dec(v___x_1052_);
v___x_1054_ = l_Lean_getReducibilityStatusCore(v_env_1053_, v_declName_1049_);
lean_dec_ref(v_env_1053_);
v___x_1055_ = lean_box(v___x_1054_);
v___x_1056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1057_, v___y_1058_);
lean_dec(v___y_1058_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(lean_object* v_declName_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v___x_1067_; lean_object* v_a_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1083_; 
v___x_1067_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1061_, v___y_1065_);
v_a_1068_ = lean_ctor_get(v___x_1067_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_1067_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1070_ = v___x_1067_;
v_isShared_1071_ = v_isSharedCheck_1083_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_a_1068_);
lean_dec(v___x_1067_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1083_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
uint8_t v___x_1072_; 
v___x_1072_ = lean_unbox(v_a_1068_);
lean_dec(v_a_1068_);
if (v___x_1072_ == 0)
{
uint8_t v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1076_; 
v___x_1073_ = 1;
v___x_1074_ = lean_box(v___x_1073_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 0, v___x_1074_);
v___x_1076_ = v___x_1070_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v___x_1074_);
v___x_1076_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
return v___x_1076_;
}
}
else
{
uint8_t v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1081_; 
v___x_1078_ = 0;
v___x_1079_ = lean_box(v___x_1078_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 0, v___x_1079_);
v___x_1081_ = v___x_1070_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_1079_);
v___x_1081_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
return v___x_1081_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0___boxed(lean_object* v_declName_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object* v_e_1099_, uint8_t v_isMatch_1100_, uint8_t v_root_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1118_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___x_1124_; 
v___x_1124_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1099_, v_root_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_);
if (lean_ptr_tag(v___x_1124_) == 0)
{
lean_object* v_a_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1294_; 
v_a_1125_ = lean_ctor_get(v___x_1124_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v___x_1124_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1127_ = v___x_1124_;
v_isShared_1128_ = v_isSharedCheck_1294_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_a_1125_);
lean_dec(v___x_1124_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1294_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___y_1130_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v___y_1144_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v___y_1162_; lean_object* v___y_1163_; 
if (v_root_1101_ == 0)
{
lean_object* v___x_1282_; 
lean_inc(v_a_1125_);
v___x_1282_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v_a_1125_);
if (lean_obj_tag(v___x_1282_) == 1)
{
lean_object* v_val_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1293_; 
lean_del_object(v___x_1127_);
lean_dec(v_a_1125_);
v_val_1283_ = lean_ctor_get(v___x_1282_, 0);
v_isSharedCheck_1293_ = !lean_is_exclusive(v___x_1282_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1285_ = v___x_1282_;
v_isShared_1286_ = v_isSharedCheck_1293_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_val_1283_);
lean_dec(v___x_1282_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1293_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1288_; 
if (v_isShared_1286_ == 0)
{
lean_ctor_set_tag(v___x_1285_, 2);
v___x_1288_ = v___x_1285_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_val_1283_);
v___x_1288_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1289_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
return v___x_1291_;
}
}
}
else
{
lean_dec(v___x_1282_);
v___y_1160_ = v_a_1102_;
v___y_1161_ = v_a_1103_;
v___y_1162_ = v_a_1104_;
v___y_1163_ = v_a_1105_;
goto v___jp_1159_;
}
}
else
{
v___y_1160_ = v_a_1102_;
v___y_1161_ = v_a_1103_;
v___y_1162_ = v_a_1104_;
v___y_1163_ = v_a_1105_;
goto v___jp_1159_;
}
v___jp_1129_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; 
v___x_1131_ = l_Lean_Expr_getAppNumArgs(v_a_1125_);
lean_inc(v___x_1131_);
v___x_1132_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1132_, 0, v___y_1130_);
lean_ctor_set(v___x_1132_, 1, v___x_1131_);
v___x_1133_ = l_Lean_Expr_isApp(v_a_1125_);
if (v___x_1133_ == 0)
{
lean_object* v___x_1134_; 
lean_dec(v___x_1131_);
lean_dec(v_a_1125_);
v___x_1134_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1108_ = v___x_1132_;
v___y_1109_ = v___x_1134_;
goto v___jp_1107_;
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = lean_mk_empty_array_with_capacity(v___x_1131_);
lean_dec(v___x_1131_);
v___x_1136_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1125_, v___x_1135_);
lean_dec(v_a_1125_);
v___y_1108_ = v___x_1132_;
v___y_1109_ = v___x_1136_;
goto v___jp_1107_;
}
}
v___jp_1137_:
{
lean_object* v_numDiscrs_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v_numDiscrs_1145_ = lean_ctor_get(v___y_1143_, 1);
lean_inc(v_numDiscrs_1145_);
v___x_1146_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_1143_);
lean_dec_ref(v___y_1143_);
v___x_1147_ = lean_nat_add(v___x_1146_, v_numDiscrs_1145_);
lean_dec(v_numDiscrs_1145_);
v___x_1148_ = l_Array_toSubarray___redArg(v___y_1144_, v___x_1146_, v___x_1147_);
v___x_1149_ = lean_box(0);
v___x_1150_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v___x_1148_, v___x_1149_);
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_dec_ref_known(v___x_1150_, 1);
v___y_1130_ = v___y_1142_;
goto v___jp_1129_;
}
else
{
lean_object* v_a_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1158_; 
lean_dec(v___y_1142_);
lean_dec(v_a_1125_);
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1153_ = v___x_1150_;
v_isShared_1154_ = v_isSharedCheck_1158_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_a_1151_);
lean_dec(v___x_1150_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1158_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v___x_1156_; 
if (v_isShared_1154_ == 0)
{
v___x_1156_ = v___x_1153_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v_a_1151_);
v___x_1156_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
return v___x_1156_;
}
}
}
}
v___jp_1159_:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_Lean_Expr_getAppFn(v_a_1125_);
switch(lean_ptr_tag(v___x_1164_))
{
case 9:
{
lean_object* v_a_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1170_; 
lean_dec(v_a_1125_);
v_a_1165_ = lean_ctor_get(v___x_1164_, 0);
lean_inc_ref(v_a_1165_);
lean_dec_ref_known(v___x_1164_, 1);
v___x_1166_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1166_, 0, v_a_1165_);
v___x_1167_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1168_);
v___x_1170_ = v___x_1127_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v___x_1168_);
v___x_1170_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
return v___x_1170_;
}
}
case 4:
{
lean_object* v_declName_1172_; lean_object* v___x_1173_; uint8_t v_isDefEqStuckEx_1174_; 
lean_del_object(v___x_1127_);
v_declName_1172_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_declName_1172_);
lean_dec_ref_known(v___x_1164_, 2);
v___x_1173_ = l_Lean_Meta_Context_config(v___y_1160_);
v_isDefEqStuckEx_1174_ = lean_ctor_get_uint8(v___x_1173_, 4);
lean_dec_ref(v___x_1173_);
if (v_isDefEqStuckEx_1174_ == 0)
{
v___y_1130_ = v_declName_1172_;
goto v___jp_1129_;
}
else
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Lean_Expr_hasExprMVar(v_a_1125_);
if (v___x_1175_ == 0)
{
v___y_1130_ = v_declName_1172_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1176_; 
lean_inc(v_declName_1172_);
v___x_1176_ = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_1172_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_);
if (lean_ptr_tag(v___x_1176_) == 0)
{
lean_object* v_a_1177_; uint8_t v___x_1178_; 
v_a_1177_ = lean_ctor_get(v___x_1176_, 0);
lean_inc(v_a_1177_);
lean_dec_ref_known(v___x_1176_, 1);
v___x_1178_ = lean_unbox(v_a_1177_);
lean_dec(v_a_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; lean_object* v_env_1180_; lean_object* v___x_1181_; 
v___x_1179_ = lean_st_ref_get(v___y_1163_);
v_env_1180_ = lean_ctor_get(v___x_1179_, 0);
lean_inc_ref(v_env_1180_);
lean_dec(v___x_1179_);
v___x_1181_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1180_, v_a_1125_);
lean_dec_ref(v_env_1180_);
if (lean_obj_tag(v___x_1181_) == 1)
{
lean_object* v_val_1182_; uint8_t v___x_1183_; 
v_val_1182_ = lean_ctor_get(v___x_1181_, 0);
lean_inc(v_val_1182_);
lean_dec_ref_known(v___x_1181_, 1);
v___x_1183_ = l_Lean_Expr_isApp(v_a_1125_);
if (v___x_1183_ == 0)
{
lean_object* v___x_1184_; 
v___x_1184_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1138_ = v___y_1162_;
v___y_1139_ = v___y_1160_;
v___y_1140_ = v___y_1161_;
v___y_1141_ = v___y_1163_;
v___y_1142_ = v_declName_1172_;
v___y_1143_ = v_val_1182_;
v___y_1144_ = v___x_1184_;
goto v___jp_1137_;
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = l_Lean_Expr_getAppNumArgs(v_a_1125_);
v___x_1186_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1185_, v_a_1125_);
lean_dec(v___x_1185_);
v___y_1138_ = v___y_1162_;
v___y_1139_ = v___y_1160_;
v___y_1140_ = v___y_1161_;
v___y_1141_ = v___y_1163_;
v___y_1142_ = v_declName_1172_;
v___y_1143_ = v_val_1182_;
v___y_1144_ = v___x_1186_;
goto v___jp_1137_;
}
}
else
{
lean_object* v___x_1187_; lean_object* v_a_1188_; uint8_t v___x_1189_; 
lean_dec(v___x_1181_);
v___x_1187_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_declName_1172_, v___y_1163_);
v_a_1188_ = lean_ctor_get(v___x_1187_, 0);
lean_inc(v_a_1188_);
lean_dec_ref(v___x_1187_);
v___x_1189_ = lean_unbox(v_a_1188_);
lean_dec(v_a_1188_);
if (v___x_1189_ == 0)
{
v___y_1130_ = v_declName_1172_;
goto v___jp_1129_;
}
else
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_ptr_tag(v___x_1190_) == 0)
{
lean_dec_ref_known(v___x_1190_, 1);
v___y_1130_ = v_declName_1172_;
goto v___jp_1129_;
}
else
{
lean_object* v_a_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1198_; 
lean_dec(v_declName_1172_);
lean_dec(v_a_1125_);
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
v_isSharedCheck_1198_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1193_ = v___x_1190_;
v_isShared_1194_ = v_isSharedCheck_1198_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_a_1191_);
lean_dec(v___x_1190_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1198_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1196_; 
if (v_isShared_1194_ == 0)
{
v___x_1196_ = v___x_1193_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_a_1191_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
return v___x_1196_;
}
}
}
}
}
}
else
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_ptr_tag(v___x_1199_) == 0)
{
lean_dec_ref_known(v___x_1199_, 1);
v___y_1130_ = v_declName_1172_;
goto v___jp_1129_;
}
else
{
lean_object* v_a_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1207_; 
lean_dec(v_declName_1172_);
lean_dec(v_a_1125_);
v_a_1200_ = lean_ctor_get(v___x_1199_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1199_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1202_ = v___x_1199_;
v_isShared_1203_ = v_isSharedCheck_1207_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_a_1200_);
lean_dec(v___x_1199_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1207_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1205_; 
if (v_isShared_1203_ == 0)
{
v___x_1205_ = v___x_1202_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_a_1200_);
v___x_1205_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
return v___x_1205_;
}
}
}
}
}
else
{
lean_object* v_a_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1215_; 
lean_dec(v_declName_1172_);
lean_dec(v_a_1125_);
v_a_1208_ = lean_ctor_get(v___x_1176_, 0);
v_isSharedCheck_1215_ = !lean_is_exclusive(v___x_1176_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1210_ = v___x_1176_;
v_isShared_1211_ = v_isSharedCheck_1215_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_a_1208_);
lean_dec(v___x_1176_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1215_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v___x_1213_; 
if (v_isShared_1211_ == 0)
{
v___x_1213_ = v___x_1210_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v_a_1208_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
return v___x_1213_;
}
}
}
}
}
}
case 1:
{
lean_object* v_fvarId_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; uint8_t v___x_1219_; 
lean_del_object(v___x_1127_);
v_fvarId_1216_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_fvarId_1216_);
lean_dec_ref_known(v___x_1164_, 1);
v___x_1217_ = l_Lean_Expr_getAppNumArgs(v_a_1125_);
lean_inc(v___x_1217_);
v___x_1218_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1218_, 0, v_fvarId_1216_);
lean_ctor_set(v___x_1218_, 1, v___x_1217_);
v___x_1219_ = l_Lean_Expr_isApp(v_a_1125_);
if (v___x_1219_ == 0)
{
lean_object* v___x_1220_; 
lean_dec(v___x_1217_);
lean_dec(v_a_1125_);
v___x_1220_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1113_ = v___x_1218_;
v___y_1114_ = v___x_1220_;
goto v___jp_1112_;
}
else
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = lean_mk_empty_array_with_capacity(v___x_1217_);
lean_dec(v___x_1217_);
v___x_1222_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1125_, v___x_1221_);
lean_dec(v_a_1125_);
v___y_1113_ = v___x_1218_;
v___y_1114_ = v___x_1222_;
goto v___jp_1112_;
}
}
case 2:
{
lean_dec(v_a_1125_);
if (v_isMatch_1100_ == 0)
{
lean_object* v_mvarId_1223_; lean_object* v___x_1224_; uint8_t v_isDefEqStuckEx_1225_; 
v_mvarId_1223_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_mvarId_1223_);
lean_dec_ref_known(v___x_1164_, 1);
v___x_1224_ = l_Lean_Meta_Context_config(v___y_1160_);
v_isDefEqStuckEx_1225_ = lean_ctor_get_uint8(v___x_1224_, 4);
lean_dec_ref(v___x_1224_);
if (v_isDefEqStuckEx_1225_ == 0)
{
lean_object* v___x_1226_; 
lean_del_object(v___x_1127_);
v___x_1226_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1223_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_);
if (lean_ptr_tag(v___x_1226_) == 0)
{
lean_object* v_a_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1240_; 
v_a_1227_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1240_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1229_ = v___x_1226_;
v_isShared_1230_ = v_isSharedCheck_1240_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_a_1227_);
lean_dec(v___x_1226_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1240_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
uint8_t v___x_1231_; 
v___x_1231_ = lean_unbox(v_a_1227_);
lean_dec(v_a_1227_);
if (v___x_1231_ == 0)
{
lean_object* v___x_1232_; lean_object* v___x_1234_; 
v___x_1232_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v___x_1232_);
v___x_1234_ = v___x_1229_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1232_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
else
{
lean_object* v___x_1236_; lean_object* v___x_1238_; 
v___x_1236_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v___x_1236_);
v___x_1238_ = v___x_1229_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v___x_1236_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
return v___x_1238_;
}
}
}
}
else
{
lean_object* v_a_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1248_; 
v_a_1241_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1248_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1243_ = v___x_1226_;
v_isShared_1244_ = v_isSharedCheck_1248_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_a_1241_);
lean_dec(v___x_1226_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1248_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1246_; 
if (v_isShared_1244_ == 0)
{
v___x_1246_ = v___x_1243_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_a_1241_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
}
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1251_; 
lean_dec(v_mvarId_1223_);
v___x_1249_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1249_);
v___x_1251_ = v___x_1127_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v___x_1249_);
v___x_1251_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
return v___x_1251_;
}
}
}
else
{
lean_object* v___x_1253_; lean_object* v___x_1255_; 
lean_dec_ref_known(v___x_1164_, 1);
v___x_1253_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1253_);
v___x_1255_ = v___x_1127_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v___x_1253_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
}
case 11:
{
lean_object* v_typeName_1257_; lean_object* v_idx_1258_; lean_object* v_struct_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; 
lean_del_object(v___x_1127_);
v_typeName_1257_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_typeName_1257_);
v_idx_1258_ = lean_ctor_get(v___x_1164_, 1);
lean_inc(v_idx_1258_);
v_struct_1259_ = lean_ctor_get(v___x_1164_, 2);
lean_inc_ref(v_struct_1259_);
lean_dec_ref_known(v___x_1164_, 3);
v___x_1260_ = l_Lean_Expr_getAppNumArgs(v_a_1125_);
lean_inc(v___x_1260_);
v___x_1261_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1261_, 0, v_typeName_1257_);
lean_ctor_set(v___x_1261_, 1, v_idx_1258_);
lean_ctor_set(v___x_1261_, 2, v___x_1260_);
v___x_1262_ = lean_unsigned_to_nat(1u);
v___x_1263_ = lean_mk_empty_array_with_capacity(v___x_1262_);
v___x_1264_ = lean_array_push(v___x_1263_, v_struct_1259_);
v___x_1265_ = l_Lean_Expr_isApp(v_a_1125_);
if (v___x_1265_ == 0)
{
lean_object* v___x_1266_; 
lean_dec(v___x_1260_);
lean_dec(v_a_1125_);
v___x_1266_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___y_1118_ = v___x_1261_;
v___y_1119_ = v___x_1264_;
v___y_1120_ = v___x_1266_;
goto v___jp_1117_;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = lean_mk_empty_array_with_capacity(v___x_1260_);
lean_dec(v___x_1260_);
v___x_1268_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1125_, v___x_1267_);
lean_dec(v_a_1125_);
v___y_1118_ = v___x_1261_;
v___y_1119_ = v___x_1264_;
v___y_1120_ = v___x_1268_;
goto v___jp_1117_;
}
}
case 7:
{
lean_object* v_binderType_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1276_; 
lean_dec(v_a_1125_);
v_binderType_1269_ = lean_ctor_get(v___x_1164_, 1);
lean_inc_ref(v_binderType_1269_);
lean_dec_ref_known(v___x_1164_, 3);
v___x_1270_ = lean_box(5);
v___x_1271_ = lean_unsigned_to_nat(1u);
v___x_1272_ = lean_mk_empty_array_with_capacity(v___x_1271_);
v___x_1273_ = lean_array_push(v___x_1272_, v_binderType_1269_);
v___x_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1270_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1274_);
v___x_1276_ = v___x_1127_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1274_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
default: 
{
lean_object* v___x_1278_; lean_object* v___x_1280_; 
lean_dec_ref(v___x_1164_);
lean_dec(v_a_1125_);
v___x_1278_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1278_);
v___x_1280_ = v___x_1127_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v___x_1278_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
}
}
}
}
else
{
lean_object* v_a_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1302_; 
v_a_1295_ = lean_ctor_get(v___x_1124_, 0);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1124_);
if (v_isSharedCheck_1302_ == 0)
{
v___x_1297_ = v___x_1124_;
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_a_1295_);
lean_dec(v___x_1124_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1300_; 
if (v_isShared_1298_ == 0)
{
v___x_1300_ = v___x_1297_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v_a_1295_);
v___x_1300_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
return v___x_1300_;
}
}
}
v___jp_1107_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1110_, 0, v___y_1108_);
lean_ctor_set(v___x_1110_, 1, v___y_1109_);
v___x_1111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1110_);
return v___x_1111_;
}
v___jp_1112_:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___y_1113_);
lean_ctor_set(v___x_1115_, 1, v___y_1114_);
v___x_1116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
return v___x_1116_;
}
v___jp_1117_:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1121_ = l_Array_append___redArg(v___y_1119_, v___y_1120_);
lean_dec_ref(v___y_1120_);
v___x_1122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___y_1118_);
lean_ctor_set(v___x_1122_, 1, v___x_1121_);
v___x_1123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1122_);
return v___x_1123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object* v_e_1303_, lean_object* v_isMatch_1304_, lean_object* v_root_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
uint8_t v_isMatch_boxed_1311_; uint8_t v_root_boxed_1312_; lean_object* v_res_1313_; 
v_isMatch_boxed_1311_ = lean_unbox(v_isMatch_1304_);
v_root_boxed_1312_ = lean_unbox(v_root_1305_);
v_res_1313_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1303_, v_isMatch_boxed_1311_, v_root_boxed_1312_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
lean_dec(v_a_1307_);
lean_dec_ref(v_a_1306_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
lean_object* v___x_1320_; 
v___x_1320_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1314_, v___y_1318_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(v_declName_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object* v_inst_1328_, lean_object* v_R_1329_, lean_object* v_a_1330_, lean_object* v_b_1331_, lean_object* v_c_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_a_1330_, v_b_1331_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object* v_inst_1339_, lean_object* v_R_1340_, lean_object* v_a_1341_, lean_object* v_b_1342_, lean_object* v_c_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(v_inst_1339_, v_R_1340_, v_a_1341_, v_b_1342_, v_c_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(lean_object* v_e_1350_, uint8_t v_root_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_){
_start:
{
uint8_t v___x_1357_; lean_object* v___x_1358_; 
v___x_1357_ = 1;
v___x_1358_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1350_, v___x_1357_, v_root_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs___boxed(lean_object* v_e_1359_, lean_object* v_root_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_){
_start:
{
uint8_t v_root_boxed_1366_; lean_object* v_res_1367_; 
v_root_boxed_1366_ = lean_unbox(v_root_1360_);
v_res_1367_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(v_e_1359_, v_root_boxed_1366_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
lean_dec(v_a_1364_);
lean_dec_ref(v_a_1363_);
lean_dec(v_a_1362_);
lean_dec_ref(v_a_1361_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(lean_object* v_e_1368_, uint8_t v_root_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_){
_start:
{
uint8_t v___x_1375_; lean_object* v___x_1376_; 
v___x_1375_ = 0;
v___x_1376_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1368_, v___x_1375_, v_root_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs___boxed(lean_object* v_e_1377_, lean_object* v_root_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
uint8_t v_root_boxed_1384_; lean_object* v_res_1385_; 
v_root_boxed_1384_ = lean_unbox(v_root_1378_);
v_res_1385_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(v_e_1377_, v_root_boxed_1384_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1386_, lean_object* v_vals_1387_, lean_object* v_k_1388_, lean_object* v_miss_1389_, size_t v_i_1390_){
_start:
{
size_t v___x_1391_; uint8_t v___x_1392_; 
v___x_1391_ = lean_array_size(v_keys_1386_);
v___x_1392_ = lean_usize_dec_lt(v_i_1390_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_inc(v_miss_1389_);
return v_miss_1389_;
}
else
{
lean_object* v_key_1393_; uint8_t v___x_1394_; 
v_key_1393_ = lean_array_uget_borrowed(v_keys_1386_, v_i_1390_);
v___x_1394_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_1388_, v_key_1393_);
if (v___x_1394_ == 0)
{
size_t v___x_1395_; size_t v___x_1396_; 
v___x_1395_ = ((size_t)1ULL);
v___x_1396_ = lean_usize_add(v_i_1390_, v___x_1395_);
v_i_1390_ = v___x_1396_;
goto _start;
}
else
{
lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1398_ = lean_array_uget_borrowed(v_vals_1387_, v_i_1390_);
lean_inc(v___x_1398_);
v___x_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
return v___x_1399_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1400_, lean_object* v_vals_1401_, lean_object* v_k_1402_, lean_object* v_miss_1403_, lean_object* v_i_1404_){
_start:
{
size_t v_i_boxed_1405_; lean_object* v_res_1406_; 
v_i_boxed_1405_ = lean_unbox_usize(v_i_1404_);
lean_dec(v_i_1404_);
v_res_1406_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1400_, v_vals_1401_, v_k_1402_, v_miss_1403_, v_i_boxed_1405_);
lean_dec(v_miss_1403_);
lean_dec(v_k_1402_);
lean_dec_ref(v_vals_1401_);
lean_dec_ref(v_keys_1400_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(lean_object* v_x_1407_, size_t v_x_1408_, lean_object* v_x_1409_){
_start:
{
if (lean_ptr_tag(v_x_1407_) == 0)
{
lean_object* v_es_1410_; lean_object* v___x_1411_; size_t v___x_1412_; size_t v___x_1413_; lean_object* v_j_1414_; lean_object* v___x_1415_; 
v_es_1410_ = lean_ctor_get(v_x_1407_, 0);
v___x_1411_ = lean_box(2);
v___x_1412_ = ((size_t)31ULL);
v___x_1413_ = lean_usize_land(v_x_1408_, v___x_1412_);
v_j_1414_ = lean_usize_to_nat(v___x_1413_);
v___x_1415_ = lean_array_get_borrowed(v___x_1411_, v_es_1410_, v_j_1414_);
lean_dec(v_j_1414_);
switch(lean_obj_tag(v___x_1415_))
{
case 0:
{
lean_object* v_key_1416_; lean_object* v_val_1417_; uint8_t v___x_1418_; 
v_key_1416_ = lean_ctor_get(v___x_1415_, 0);
v_val_1417_ = lean_ctor_get(v___x_1415_, 1);
v___x_1418_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_1409_, v_key_1416_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; 
v___x_1419_ = lean_box(0);
return v___x_1419_;
}
else
{
lean_object* v___x_1420_; 
lean_inc(v_val_1417_);
v___x_1420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1420_, 0, v_val_1417_);
return v___x_1420_;
}
}
case 1:
{
lean_object* v_node_1421_; size_t v___x_1422_; size_t v___x_1423_; 
v_node_1421_ = lean_ctor_get(v___x_1415_, 0);
v___x_1422_ = ((size_t)5ULL);
v___x_1423_ = lean_usize_shift_right(v_x_1408_, v___x_1422_);
v_x_1407_ = v_node_1421_;
v_x_1408_ = v___x_1423_;
goto _start;
}
case 2:
{
lean_object* v___x_1425_; 
v___x_1425_ = lean_box(0);
return v___x_1425_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1426_; lean_object* v_vs_1427_; lean_object* v___x_1428_; size_t v_i_1429_; lean_object* v___x_1430_; 
v_ks_1426_ = lean_ctor_get(v_x_1407_, 0);
v_vs_1427_ = lean_ctor_get(v_x_1407_, 1);
v___x_1428_ = lean_box(0);
v_i_1429_ = ((size_t)0ULL);
v___x_1430_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_ks_1426_, v_vs_1427_, v_x_1409_, v___x_1428_, v_i_1429_);
return v___x_1430_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg___boxed(lean_object* v_x_1431_, lean_object* v_x_1432_, lean_object* v_x_1433_){
_start:
{
size_t v_x_234__boxed_1434_; lean_object* v_res_1435_; 
v_x_234__boxed_1434_ = lean_unbox_usize(v_x_1432_);
lean_dec(v_x_1432_);
v_res_1435_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1431_, v_x_234__boxed_1434_, v_x_1433_);
lean_dec(v_x_1433_);
lean_dec_ref(v_x_1431_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(lean_object* v_x_1436_, lean_object* v_x_1437_){
_start:
{
uint64_t v___x_1438_; size_t v___x_1439_; lean_object* v___x_1440_; 
v___x_1438_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_1437_);
v___x_1439_ = lean_uint64_to_usize(v___x_1438_);
v___x_1440_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1436_, v___x_1439_, v_x_1437_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg___boxed(lean_object* v_x_1441_, lean_object* v_x_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1441_, v_x_1442_);
lean_dec(v_x_1442_);
lean_dec_ref(v_x_1441_);
return v_res_1443_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v_result_1448_; lean_object* v___x_1449_; 
v___x_1446_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_1447_ = lean_unsigned_to_nat(8u);
v_result_1448_ = lean_mk_empty_array_with_capacity(v___x_1447_);
v___x_1449_ = l_Array_append___redArg(v_result_1448_, v___x_1446_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(lean_object* v_d_1450_){
_start:
{
lean_object* v___x_1451_; lean_object* v_result_1452_; lean_object* v_val_1454_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1451_ = lean_unsigned_to_nat(8u);
v_result_1452_ = lean_mk_empty_array_with_capacity(v___x_1451_);
v___x_1458_ = lean_box(0);
v___x_1459_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1450_, v___x_1458_);
if (!lean_is_scalar(v___x_1459_))
{
lean_object* v_val_1460_; 
v_val_1460_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_val_1460_);
lean_dec_ref_known(v___x_1459_, 1);
switch(lean_obj_tag(v_val_1460_))
{
case 2:
{
lean_object* v___x_1461_; 
v___x_1461_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1460_);
v_val_1454_ = v___x_1461_;
goto v___jp_1453_;
}
case 3:
{
lean_object* v___x_1462_; 
v___x_1462_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1460_);
v_val_1454_ = v___x_1462_;
goto v___jp_1453_;
}
default: 
{
v_val_1454_ = v_val_1460_;
goto v___jp_1453_;
}
}
}
else
{
return v_result_1452_;
}
v___jp_1453_:
{
if (lean_ptr_tag(v_val_1454_) == 0)
{
lean_object* v___x_1455_; 
lean_dec_ref_known(v_val_1454_, 2);
lean_dec_ref(v_result_1452_);
v___x_1455_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1, &l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1);
return v___x_1455_;
}
else
{
lean_object* v_vs_1456_; lean_object* v___x_1457_; 
v_vs_1456_ = lean_ctor_get(v_val_1454_, 0);
lean_inc_ref(v_vs_1456_);
lean_dec_ref(v_val_1454_);
v___x_1457_ = l_Array_append___redArg(v_result_1452_, v_vs_1456_);
lean_dec_ref(v_vs_1456_);
return v___x_1457_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___boxed(lean_object* v_d_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1463_);
lean_dec_ref(v_d_1463_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(lean_object* v_00_u03b1_1465_, lean_object* v_d_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_1468_, lean_object* v_d_1469_){
_start:
{
lean_object* v_res_1470_; 
v_res_1470_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(v_00_u03b1_1468_, v_d_1469_);
lean_dec_ref(v_d_1469_);
return v_res_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(lean_object* v_00_u03b2_1471_, lean_object* v_x_1472_, lean_object* v_x_1473_){
_start:
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1472_, v_x_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___boxed(lean_object* v_00_u03b2_1475_, lean_object* v_x_1476_, lean_object* v_x_1477_){
_start:
{
lean_object* v_res_1478_; 
v_res_1478_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(v_00_u03b2_1475_, v_x_1476_, v_x_1477_);
lean_dec(v_x_1477_);
lean_dec_ref(v_x_1476_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(lean_object* v_00_u03b2_1479_, lean_object* v_x_1480_, size_t v_x_1481_, lean_object* v_x_1482_){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1480_, v_x_1481_, v_x_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1484_, lean_object* v_x_1485_, lean_object* v_x_1486_, lean_object* v_x_1487_){
_start:
{
size_t v_x_350__boxed_1488_; lean_object* v_res_1489_; 
v_x_350__boxed_1488_ = lean_unbox_usize(v_x_1486_);
lean_dec(v_x_1486_);
v_res_1489_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(v_00_u03b2_1484_, v_x_1485_, v_x_350__boxed_1488_, v_x_1487_);
lean_dec(v_x_1487_);
lean_dec_ref(v_x_1485_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1490_, lean_object* v_keys_1491_, lean_object* v_vals_1492_, lean_object* v_heq_1493_, lean_object* v_k_1494_, lean_object* v_miss_1495_, size_t v_i_1496_){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1491_, v_vals_1492_, v_k_1494_, v_miss_1495_, v_i_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1498_, lean_object* v_keys_1499_, lean_object* v_vals_1500_, lean_object* v_heq_1501_, lean_object* v_k_1502_, lean_object* v_miss_1503_, lean_object* v_i_1504_){
_start:
{
size_t v_i_boxed_1505_; lean_object* v_res_1506_; 
v_i_boxed_1505_ = lean_unbox_usize(v_i_1504_);
lean_dec(v_i_1504_);
v_res_1506_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(v_00_u03b2_1498_, v_keys_1499_, v_vals_1500_, v_heq_1501_, v_k_1502_, v_miss_1503_, v_i_boxed_1505_);
lean_dec(v_miss_1503_);
lean_dec(v_k_1502_);
lean_dec_ref(v_vals_1500_);
lean_dec_ref(v_keys_1499_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(lean_object* v_todo_1507_, lean_object* v_ks_1508_, lean_object* v_i_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v___x_1515_; uint8_t v___x_1516_; 
v___x_1515_ = lean_array_get_size(v_ks_1508_);
v___x_1516_ = lean_nat_dec_lt(v_i_1509_, v___x_1515_);
if (v___x_1516_ == 0)
{
lean_object* v___x_1517_; lean_object* v___x_1518_; uint8_t v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; 
lean_dec(v_i_1509_);
v___x_1517_ = lean_array_get_size(v_todo_1507_);
lean_dec_ref(v_todo_1507_);
v___x_1518_ = lean_unsigned_to_nat(0u);
v___x_1519_ = lean_nat_dec_eq(v___x_1517_, v___x_1518_);
v___x_1520_ = lean_box(v___x_1519_);
v___x_1521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
return v___x_1521_;
}
else
{
lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1522_ = lean_array_get_size(v_todo_1507_);
v___x_1523_ = lean_unsigned_to_nat(0u);
v___x_1524_ = lean_nat_dec_eq(v___x_1522_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v_e_1528_; lean_object* v_todo_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1525_ = l_Lean_instInhabitedExpr;
v___x_1526_ = lean_unsigned_to_nat(1u);
v___x_1527_ = lean_nat_sub(v___x_1522_, v___x_1526_);
v_e_1528_ = lean_array_get(v___x_1525_, v_todo_1507_, v___x_1527_);
lean_dec(v___x_1527_);
v_todo_1529_ = lean_array_pop(v_todo_1507_);
v___x_1530_ = lean_array_fget_borrowed(v_ks_1508_, v_i_1509_);
v___x_1531_ = lean_box(0);
v___x_1532_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1530_, v___x_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
v___x_1533_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1528_, v___x_1516_, v___x_1532_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_);
if (lean_ptr_tag(v___x_1533_) == 0)
{
lean_object* v_a_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1548_; 
v_a_1534_ = lean_ctor_get(v___x_1533_, 0);
v_isSharedCheck_1548_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1536_ = v___x_1533_;
v_isShared_1537_ = v_isSharedCheck_1548_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_a_1534_);
lean_dec(v___x_1533_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1548_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v_fst_1538_; lean_object* v_snd_1539_; uint8_t v___x_1540_; 
v_fst_1538_ = lean_ctor_get(v_a_1534_, 0);
lean_inc(v_fst_1538_);
v_snd_1539_ = lean_ctor_get(v_a_1534_, 1);
lean_inc(v_snd_1539_);
lean_dec(v_a_1534_);
v___x_1540_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1530_, v_fst_1538_);
lean_dec(v_fst_1538_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; lean_object* v___x_1543_; 
lean_dec(v_snd_1539_);
lean_dec_ref(v_todo_1529_);
lean_dec(v_i_1509_);
v___x_1541_ = lean_box(v___x_1540_);
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 0, v___x_1541_);
v___x_1543_ = v___x_1536_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v___x_1541_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
else
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
lean_del_object(v___x_1536_);
v___x_1545_ = l_Array_append___redArg(v_todo_1529_, v_snd_1539_);
lean_dec(v_snd_1539_);
v___x_1546_ = lean_nat_add(v_i_1509_, v___x_1526_);
lean_dec(v_i_1509_);
v_todo_1507_ = v___x_1545_;
v_i_1509_ = v___x_1546_;
goto _start;
}
}
}
else
{
lean_object* v_a_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1556_; 
lean_dec_ref(v_todo_1529_);
lean_dec(v_i_1509_);
v_a_1549_ = lean_ctor_get(v___x_1533_, 0);
v_isSharedCheck_1556_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1556_ == 0)
{
v___x_1551_ = v___x_1533_;
v_isShared_1552_ = v_isSharedCheck_1556_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_a_1549_);
lean_dec(v___x_1533_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1556_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1554_; 
if (v_isShared_1552_ == 0)
{
v___x_1554_ = v___x_1551_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_a_1549_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
}
else
{
lean_object* v___x_1557_; 
lean_dec(v_e_1528_);
v___x_1557_ = lean_nat_add(v_i_1509_, v___x_1526_);
lean_dec(v_i_1509_);
v_todo_1507_ = v_todo_1529_;
v_i_1509_ = v___x_1557_;
goto _start;
}
}
else
{
uint8_t v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
lean_dec(v_i_1509_);
lean_dec_ref(v_todo_1507_);
v___x_1559_ = 0;
v___x_1560_ = lean_box(v___x_1559_);
v___x_1561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1560_);
return v___x_1561_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1___boxed(lean_object* v_todo_1562_, lean_object* v_ks_1563_, lean_object* v_i_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1562_, v_ks_1563_, v_i_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec_ref(v_ks_1563_);
return v_res_1570_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object* v_a_1571_, lean_object* v_b_1572_){
_start:
{
lean_object* v_fst_1573_; lean_object* v_fst_1574_; uint8_t v___x_1575_; 
v_fst_1573_ = lean_ctor_get(v_a_1571_, 0);
v_fst_1574_ = lean_ctor_get(v_b_1572_, 0);
v___x_1575_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_1573_, v_fst_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_a_1576_, lean_object* v_b_1577_){
_start:
{
uint8_t v_res_1578_; lean_object* v_r_1579_; 
v_res_1578_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1576_, v_b_1577_);
lean_dec_ref(v_b_1577_);
lean_dec_ref(v_a_1576_);
v_r_1579_ = lean_box(v_res_1578_);
return v_r_1579_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(lean_object* v_as_1580_, lean_object* v_k_1581_, lean_object* v_x_1582_, lean_object* v_x_1583_){
_start:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v_m_1586_; lean_object* v_a_1587_; uint8_t v___x_1588_; 
v___x_1584_ = lean_nat_add(v_x_1582_, v_x_1583_);
v___x_1585_ = lean_unsigned_to_nat(1u);
v_m_1586_ = lean_nat_shiftr(v___x_1584_, v___x_1585_);
lean_dec(v___x_1584_);
v_a_1587_ = lean_array_fget_borrowed(v_as_1580_, v_m_1586_);
v___x_1588_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1587_, v_k_1581_);
if (v___x_1588_ == 0)
{
uint8_t v___x_1589_; 
lean_dec(v_x_1583_);
v___x_1589_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_k_1581_, v_a_1587_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1590_; 
lean_dec(v_m_1586_);
lean_dec(v_x_1582_);
lean_inc(v_a_1587_);
v___x_1590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1590_, 0, v_a_1587_);
return v___x_1590_;
}
else
{
lean_object* v___x_1591_; uint8_t v___x_1592_; 
v___x_1591_ = lean_unsigned_to_nat(0u);
v___x_1592_ = lean_nat_dec_eq(v_m_1586_, v___x_1591_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1593_; uint8_t v___x_1594_; 
v___x_1593_ = lean_nat_sub(v_m_1586_, v___x_1585_);
lean_dec(v_m_1586_);
v___x_1594_ = lean_nat_dec_lt(v___x_1593_, v_x_1582_);
if (v___x_1594_ == 0)
{
v_x_1583_ = v___x_1593_;
goto _start;
}
else
{
lean_object* v___x_1596_; 
lean_dec(v___x_1593_);
lean_dec(v_x_1582_);
v___x_1596_ = lean_box(0);
return v___x_1596_;
}
}
else
{
lean_object* v___x_1597_; 
lean_dec(v_m_1586_);
lean_dec(v_x_1582_);
v___x_1597_ = lean_box(0);
return v___x_1597_;
}
}
}
else
{
uint8_t v___x_1598_; 
lean_dec(v_x_1582_);
v___x_1598_ = lean_nat_dec_lt(v_m_1586_, v_x_1583_);
if (v___x_1598_ == 0)
{
lean_object* v___x_1599_; 
lean_dec(v_m_1586_);
lean_dec(v_x_1583_);
v___x_1599_ = lean_box(0);
return v___x_1599_;
}
else
{
lean_object* v___x_1600_; 
v___x_1600_ = lean_nat_add(v_m_1586_, v___x_1585_);
lean_dec(v_m_1586_);
v_x_1582_ = v___x_1600_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object* v_as_1602_, lean_object* v_k_1603_, lean_object* v_x_1604_, lean_object* v_x_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1602_, v_k_1603_, v_x_1604_, v_x_1605_);
lean_dec_ref(v_k_1603_);
lean_dec_ref(v_as_1602_);
return v_res_1606_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1609_; 
v___x_1609_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(lean_object* v_todo_1610_, lean_object* v_c_1611_, lean_object* v_result_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_){
_start:
{
lean_object* v___y_1619_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v___y_1625_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v_val_1630_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v_val_1644_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v_result_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___y_1683_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v_val_1695_; lean_object* v___y_1699_; lean_object* v___y_1700_; lean_object* v___y_1701_; lean_object* v___y_1702_; lean_object* v___y_1703_; lean_object* v_val_1704_; 
if (lean_ptr_tag(v_c_1611_) == 3)
{
lean_object* v_keys_1722_; lean_object* v_i_1723_; lean_object* v_v_1724_; lean_object* v___x_1725_; 
v_keys_1722_ = lean_ctor_get(v_c_1611_, 0);
lean_inc_ref(v_keys_1722_);
v_i_1723_ = lean_ctor_get(v_c_1611_, 1);
lean_inc(v_i_1723_);
v_v_1724_ = lean_ctor_get(v_c_1611_, 2);
lean_inc(v_v_1724_);
lean_dec_ref_known(v_c_1611_, 3);
v___x_1725_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1610_, v_keys_1722_, v_i_1723_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
lean_dec_ref(v_keys_1722_);
if (lean_ptr_tag(v___x_1725_) == 0)
{
lean_object* v_a_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1738_; 
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v___x_1725_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1728_ = v___x_1725_;
v_isShared_1729_ = v_isSharedCheck_1738_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_a_1726_);
lean_dec(v___x_1725_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1738_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
uint8_t v___x_1730_; 
v___x_1730_ = lean_unbox(v_a_1726_);
lean_dec(v_a_1726_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1732_; 
lean_dec(v_v_1724_);
if (v_isShared_1729_ == 0)
{
lean_ctor_set(v___x_1728_, 0, v_result_1612_);
v___x_1732_ = v___x_1728_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_result_1612_);
v___x_1732_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
return v___x_1732_;
}
}
else
{
lean_object* v___x_1734_; lean_object* v___x_1736_; 
v___x_1734_ = lean_array_push(v_result_1612_, v_v_1724_);
if (v_isShared_1729_ == 0)
{
lean_ctor_set(v___x_1728_, 0, v___x_1734_);
v___x_1736_ = v___x_1728_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___x_1734_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
return v___x_1736_;
}
}
}
}
else
{
lean_object* v_a_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1746_; 
lean_dec(v_v_1724_);
lean_dec_ref(v_result_1612_);
v_a_1739_ = lean_ctor_get(v___x_1725_, 0);
v_isSharedCheck_1746_ = !lean_is_exclusive(v___x_1725_);
if (v_isSharedCheck_1746_ == 0)
{
v___x_1741_ = v___x_1725_;
v_isShared_1742_ = v_isSharedCheck_1746_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_a_1739_);
lean_dec(v___x_1725_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1746_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v___x_1744_; 
if (v_isShared_1742_ == 0)
{
v___x_1744_ = v___x_1741_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v_a_1739_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
return v___x_1744_;
}
}
}
}
else
{
lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v_val_1750_; uint8_t v___x_1753_; 
v___x_1747_ = lean_array_get_size(v_todo_1610_);
v___x_1748_ = lean_unsigned_to_nat(0u);
v___x_1753_ = lean_nat_dec_eq(v___x_1747_, v___x_1748_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; lean_object* v_val_1777_; 
v___x_1754_ = l_Lean_instInhabitedExpr;
switch(lean_ptr_tag(v_c_1611_))
{
case 2:
{
lean_object* v___x_1788_; 
lean_inc_ref(v_c_1611_);
v___x_1788_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v_val_1777_ = v___x_1788_;
goto v___jp_1776_;
}
case 3:
{
lean_object* v___x_1789_; 
lean_inc_ref(v_c_1611_);
v___x_1789_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v_val_1777_ = v___x_1789_;
goto v___jp_1776_;
}
default: 
{
lean_inc_ref(v_c_1611_);
v_val_1777_ = v_c_1611_;
goto v___jp_1776_;
}
}
v___jp_1755_:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v_e_1758_; lean_object* v_todo_1759_; uint8_t v___x_1760_; lean_object* v___x_1761_; 
v___x_1756_ = lean_unsigned_to_nat(1u);
v___x_1757_ = lean_nat_sub(v___x_1747_, v___x_1756_);
v_e_1758_ = lean_array_get(v___x_1754_, v_todo_1610_, v___x_1757_);
lean_dec(v___x_1757_);
v_todo_1759_ = lean_array_pop(v_todo_1610_);
v___x_1760_ = 1;
v___x_1761_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1758_, v___x_1760_, v___x_1753_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
if (lean_ptr_tag(v___x_1761_) == 0)
{
lean_object* v_a_1762_; lean_object* v_fst_1763_; lean_object* v_snd_1764_; lean_object* v___x_1765_; 
v_a_1762_ = lean_ctor_get(v___x_1761_, 0);
lean_inc(v_a_1762_);
lean_dec_ref_known(v___x_1761_, 1);
v_fst_1763_ = lean_ctor_get(v_a_1762_, 0);
lean_inc(v_fst_1763_);
v_snd_1764_ = lean_ctor_get(v_a_1762_, 1);
lean_inc(v_snd_1764_);
lean_dec(v_a_1762_);
v___x_1765_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_1611_))
{
case 2:
{
lean_object* v___x_1766_; 
lean_inc_ref(v_c_1611_);
v___x_1766_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v___y_1699_ = v___x_1765_;
v___y_1700_ = v_fst_1763_;
v___y_1701_ = v___x_1756_;
v___y_1702_ = v_todo_1759_;
v___y_1703_ = v_snd_1764_;
v_val_1704_ = v___x_1766_;
goto v___jp_1698_;
}
case 3:
{
lean_object* v___x_1767_; 
lean_inc_ref(v_c_1611_);
v___x_1767_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v___y_1699_ = v___x_1765_;
v___y_1700_ = v_fst_1763_;
v___y_1701_ = v___x_1756_;
v___y_1702_ = v_todo_1759_;
v___y_1703_ = v_snd_1764_;
v_val_1704_ = v___x_1767_;
goto v___jp_1698_;
}
default: 
{
lean_inc_ref(v_c_1611_);
v___y_1699_ = v___x_1765_;
v___y_1700_ = v_fst_1763_;
v___y_1701_ = v___x_1756_;
v___y_1702_ = v_todo_1759_;
v___y_1703_ = v_snd_1764_;
v_val_1704_ = v_c_1611_;
goto v___jp_1698_;
}
}
}
else
{
lean_object* v_a_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1775_; 
lean_dec_ref(v_todo_1759_);
lean_dec_ref(v_result_1612_);
lean_dec_ref(v_c_1611_);
v_a_1768_ = lean_ctor_get(v___x_1761_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1761_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1770_ = v___x_1761_;
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_a_1768_);
lean_dec(v___x_1761_);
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
}
v___jp_1776_:
{
switch(lean_ptr_tag(v_val_1777_))
{
case 0:
{
lean_dec_ref_known(v_val_1777_, 2);
goto v___jp_1755_;
}
case 1:
{
lean_object* v_children_1778_; lean_object* v___x_1779_; uint8_t v___x_1780_; 
v_children_1778_ = lean_ctor_get(v_val_1777_, 1);
lean_inc_ref(v_children_1778_);
lean_dec_ref_known(v_val_1777_, 2);
v___x_1779_ = lean_array_get_size(v_children_1778_);
lean_dec_ref(v_children_1778_);
v___x_1780_ = lean_nat_dec_eq(v___x_1779_, v___x_1748_);
if (v___x_1780_ == 0)
{
goto v___jp_1755_;
}
else
{
lean_object* v___x_1781_; 
lean_dec_ref(v_c_1611_);
lean_dec_ref(v_todo_1610_);
v___x_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1781_, 0, v_result_1612_);
return v___x_1781_;
}
}
case 4:
{
lean_object* v_children_1782_; lean_object* v_base_1783_; lean_object* v_updates_1784_; lean_object* v___x_1785_; uint8_t v___x_1786_; 
v_children_1782_ = lean_ctor_get(v_val_1777_, 1);
lean_inc_ref(v_children_1782_);
lean_dec_ref_known(v_val_1777_, 2);
v_base_1783_ = lean_ctor_get(v_children_1782_, 0);
lean_inc_ref(v_base_1783_);
v_updates_1784_ = lean_ctor_get(v_children_1782_, 1);
lean_inc(v_updates_1784_);
lean_dec_ref(v_children_1782_);
v___x_1785_ = lean_array_get_size(v_base_1783_);
lean_dec_ref(v_base_1783_);
v___x_1786_ = lean_nat_dec_eq(v___x_1785_, v___x_1748_);
if (v___x_1786_ == 0)
{
lean_dec(v_updates_1784_);
goto v___jp_1755_;
}
else
{
if (!lean_is_scalar(v_updates_1784_))
{
lean_dec_ref_known(v_updates_1784_, 5);
goto v___jp_1755_;
}
else
{
lean_object* v___x_1787_; 
lean_dec_ref(v_c_1611_);
lean_dec_ref(v_todo_1610_);
v___x_1787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1787_, 0, v_result_1612_);
return v___x_1787_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec_ref(v_todo_1610_);
switch(lean_ptr_tag(v_c_1611_))
{
case 2:
{
lean_object* v___x_1790_; 
v___x_1790_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v_val_1750_ = v___x_1790_;
goto v___jp_1749_;
}
case 3:
{
lean_object* v___x_1791_; 
v___x_1791_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v_val_1750_ = v___x_1791_;
goto v___jp_1749_;
}
default: 
{
v_val_1750_ = v_c_1611_;
goto v___jp_1749_;
}
}
}
v___jp_1749_:
{
if (lean_ptr_tag(v_val_1750_) == 0)
{
lean_object* v___x_1751_; 
lean_dec_ref_known(v_val_1750_, 2);
v___x_1751_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_1619_ = v___x_1751_;
goto v___jp_1618_;
}
else
{
lean_object* v_vs_1752_; 
v_vs_1752_ = lean_ctor_get(v_val_1750_, 0);
lean_inc_ref(v_vs_1752_);
lean_dec_ref(v_val_1750_);
v___y_1619_ = v_vs_1752_;
goto v___jp_1618_;
}
}
}
v___jp_1618_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = l_Array_append___redArg(v_result_1612_, v___y_1619_);
lean_dec_ref(v___y_1619_);
v___x_1621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1620_);
return v___x_1621_;
}
v___jp_1622_:
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Array_append___redArg(v___y_1625_, v___y_1626_);
lean_dec_ref(v___y_1626_);
v_todo_1610_ = v___x_1631_;
v_c_1611_ = v_val_1630_;
v_result_1612_ = v___y_1629_;
v___y_1613_ = v___y_1628_;
v___y_1614_ = v___y_1627_;
v___y_1615_ = v___y_1624_;
v___y_1616_ = v___y_1623_;
goto _start;
}
v___jp_1633_:
{
switch(lean_ptr_tag(v_val_1644_))
{
case 0:
{
lean_object* v_key_1645_; lean_object* v_child_1646_; uint8_t v___x_1647_; 
v_key_1645_ = lean_ctor_get(v_val_1644_, 0);
lean_inc(v_key_1645_);
v_child_1646_ = lean_ctor_get(v_val_1644_, 1);
lean_inc_ref(v_child_1646_);
lean_dec_ref_known(v_val_1644_, 2);
v___x_1647_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1645_, v___y_1635_);
lean_dec(v___y_1635_);
lean_dec(v_key_1645_);
if (v___x_1647_ == 0)
{
lean_object* v___x_1648_; 
lean_dec_ref(v_child_1646_);
lean_dec_ref(v___y_1639_);
lean_dec_ref(v___y_1636_);
v___x_1648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1648_, 0, v___y_1642_);
return v___x_1648_;
}
else
{
v___y_1623_ = v___y_1638_;
v___y_1624_ = v___y_1637_;
v___y_1625_ = v___y_1636_;
v___y_1626_ = v___y_1639_;
v___y_1627_ = v___y_1640_;
v___y_1628_ = v___y_1641_;
v___y_1629_ = v___y_1642_;
v_val_1630_ = v_child_1646_;
goto v___jp_1622_;
}
}
case 1:
{
lean_object* v_children_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1668_; 
v_children_1649_ = lean_ctor_get(v_val_1644_, 1);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_val_1644_);
if (v_isSharedCheck_1668_ == 0)
{
lean_object* v_unused_1669_; 
v_unused_1669_ = lean_ctor_get(v_val_1644_, 0);
lean_dec(v_unused_1669_);
v___x_1651_ = v_val_1644_;
v_isShared_1652_ = v_isSharedCheck_1668_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_children_1649_);
lean_dec(v_val_1644_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1668_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; uint8_t v___x_1655_; 
v___x_1653_ = lean_unsigned_to_nat(0u);
v___x_1654_ = lean_array_get_size(v_children_1649_);
v___x_1655_ = lean_nat_dec_lt(v___x_1653_, v___x_1654_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; 
lean_del_object(v___x_1651_);
lean_dec_ref(v_children_1649_);
lean_dec_ref(v___y_1639_);
lean_dec_ref(v___y_1636_);
lean_dec(v___y_1635_);
v___x_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1656_, 0, v___y_1642_);
return v___x_1656_;
}
else
{
lean_object* v___x_1657_; uint8_t v___x_1658_; 
v___x_1657_ = lean_nat_sub(v___x_1654_, v___y_1634_);
v___x_1658_ = lean_nat_dec_le(v___x_1653_, v___x_1657_);
if (v___x_1658_ == 0)
{
lean_object* v___x_1659_; 
lean_dec(v___x_1657_);
lean_del_object(v___x_1651_);
lean_dec_ref(v_children_1649_);
lean_dec_ref(v___y_1639_);
lean_dec_ref(v___y_1636_);
lean_dec(v___y_1635_);
v___x_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1659_, 0, v___y_1642_);
return v___x_1659_;
}
else
{
lean_object* v___x_1660_; lean_object* v___x_1662_; 
v___x_1660_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_1652_ == 0)
{
lean_ctor_set_tag(v___x_1651_, 0);
lean_ctor_set(v___x_1651_, 1, v___x_1660_);
lean_ctor_set(v___x_1651_, 0, v___y_1635_);
v___x_1662_ = v___x_1651_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v___y_1635_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_1649_, v___x_1662_, v___x_1653_, v___x_1657_);
lean_dec_ref(v___x_1662_);
lean_dec_ref(v_children_1649_);
if (!lean_is_scalar(v___x_1663_))
{
lean_object* v_val_1665_; lean_object* v_snd_1666_; 
v_val_1665_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_val_1665_);
lean_dec_ref_known(v___x_1663_, 1);
v_snd_1666_ = lean_ctor_get(v_val_1665_, 1);
lean_inc(v_snd_1666_);
lean_dec(v_val_1665_);
v___y_1623_ = v___y_1638_;
v___y_1624_ = v___y_1637_;
v___y_1625_ = v___y_1636_;
v___y_1626_ = v___y_1639_;
v___y_1627_ = v___y_1640_;
v___y_1628_ = v___y_1641_;
v___y_1629_ = v___y_1642_;
v_val_1630_ = v_snd_1666_;
goto v___jp_1622_;
}
else
{
lean_object* v___x_1664_; 
lean_dec_ref(v___y_1639_);
lean_dec_ref(v___y_1636_);
v___x_1664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1664_, 0, v___y_1642_);
return v___x_1664_;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_1670_; lean_object* v___x_1671_; 
v_children_1670_ = lean_ctor_get(v_val_1644_, 1);
lean_inc_ref(v_children_1670_);
lean_dec_ref_known(v_val_1644_, 2);
lean_inc_ref(v___y_1643_);
v___x_1671_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_1643_, v_children_1670_, v___y_1635_);
if (!lean_is_scalar(v___x_1671_))
{
lean_object* v_val_1673_; 
v_val_1673_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_val_1673_);
lean_dec_ref_known(v___x_1671_, 1);
v___y_1623_ = v___y_1638_;
v___y_1624_ = v___y_1637_;
v___y_1625_ = v___y_1636_;
v___y_1626_ = v___y_1639_;
v___y_1627_ = v___y_1640_;
v___y_1628_ = v___y_1641_;
v___y_1629_ = v___y_1642_;
v_val_1630_ = v_val_1673_;
goto v___jp_1622_;
}
else
{
lean_object* v___x_1672_; 
lean_dec_ref(v___y_1639_);
lean_dec_ref(v___y_1636_);
v___x_1672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1672_, 0, v___y_1642_);
return v___x_1672_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1674_:
{
lean_object* v___x_1684_; uint8_t v___x_1685_; 
v___x_1684_ = lean_box(0);
v___x_1685_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___y_1676_, v___x_1684_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_1611_))
{
case 2:
{
lean_object* v___x_1687_; 
v___x_1687_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v___y_1634_ = v___y_1675_;
v___y_1635_ = v___y_1676_;
v___y_1636_ = v___y_1677_;
v___y_1637_ = v___y_1682_;
v___y_1638_ = v___y_1683_;
v___y_1639_ = v___y_1678_;
v___y_1640_ = v___y_1681_;
v___y_1641_ = v___y_1680_;
v___y_1642_ = v_result_1679_;
v___y_1643_ = v___x_1686_;
v_val_1644_ = v___x_1687_;
goto v___jp_1633_;
}
case 3:
{
lean_object* v___x_1688_; 
v___x_1688_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1611_);
v___y_1634_ = v___y_1675_;
v___y_1635_ = v___y_1676_;
v___y_1636_ = v___y_1677_;
v___y_1637_ = v___y_1682_;
v___y_1638_ = v___y_1683_;
v___y_1639_ = v___y_1678_;
v___y_1640_ = v___y_1681_;
v___y_1641_ = v___y_1680_;
v___y_1642_ = v_result_1679_;
v___y_1643_ = v___x_1686_;
v_val_1644_ = v___x_1688_;
goto v___jp_1633_;
}
default: 
{
v___y_1634_ = v___y_1675_;
v___y_1635_ = v___y_1676_;
v___y_1636_ = v___y_1677_;
v___y_1637_ = v___y_1682_;
v___y_1638_ = v___y_1683_;
v___y_1639_ = v___y_1678_;
v___y_1640_ = v___y_1681_;
v___y_1641_ = v___y_1680_;
v___y_1642_ = v_result_1679_;
v___y_1643_ = v___x_1686_;
v_val_1644_ = v_c_1611_;
goto v___jp_1633_;
}
}
}
else
{
lean_object* v___x_1689_; 
lean_dec_ref(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v_c_1611_);
v___x_1689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1689_, 0, v_result_1679_);
return v___x_1689_;
}
}
v___jp_1690_:
{
lean_object* v___x_1696_; 
lean_inc_ref(v___y_1693_);
v___x_1696_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v___y_1693_, v_val_1695_, v_result_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
if (lean_ptr_tag(v___x_1696_) == 0)
{
lean_object* v_a_1697_; 
v_a_1697_ = lean_ctor_get(v___x_1696_, 0);
lean_inc(v_a_1697_);
lean_dec_ref_known(v___x_1696_, 1);
v___y_1675_ = v___y_1692_;
v___y_1676_ = v___y_1691_;
v___y_1677_ = v___y_1693_;
v___y_1678_ = v___y_1694_;
v_result_1679_ = v_a_1697_;
v___y_1680_ = v___y_1613_;
v___y_1681_ = v___y_1614_;
v___y_1682_ = v___y_1615_;
v___y_1683_ = v___y_1616_;
goto v___jp_1674_;
}
else
{
lean_dec_ref(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec(v___y_1691_);
lean_dec_ref(v_c_1611_);
return v___x_1696_;
}
}
v___jp_1698_:
{
switch(lean_ptr_tag(v_val_1704_))
{
case 0:
{
lean_object* v_key_1705_; lean_object* v_child_1706_; lean_object* v___x_1707_; uint8_t v___x_1708_; 
v_key_1705_ = lean_ctor_get(v_val_1704_, 0);
lean_inc(v_key_1705_);
v_child_1706_ = lean_ctor_get(v_val_1704_, 1);
lean_inc_ref(v_child_1706_);
lean_dec_ref_known(v_val_1704_, 2);
v___x_1707_ = lean_box(0);
v___x_1708_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1705_, v___x_1707_);
lean_dec(v_key_1705_);
if (v___x_1708_ == 0)
{
lean_dec_ref(v_child_1706_);
v___y_1675_ = v___y_1701_;
v___y_1676_ = v___y_1700_;
v___y_1677_ = v___y_1702_;
v___y_1678_ = v___y_1703_;
v_result_1679_ = v_result_1612_;
v___y_1680_ = v___y_1613_;
v___y_1681_ = v___y_1614_;
v___y_1682_ = v___y_1615_;
v___y_1683_ = v___y_1616_;
goto v___jp_1674_;
}
else
{
v___y_1691_ = v___y_1700_;
v___y_1692_ = v___y_1701_;
v___y_1693_ = v___y_1702_;
v___y_1694_ = v___y_1703_;
v_val_1695_ = v_child_1706_;
goto v___jp_1690_;
}
}
case 1:
{
lean_object* v_children_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; uint8_t v___x_1712_; 
v_children_1709_ = lean_ctor_get(v_val_1704_, 1);
lean_inc_ref(v_children_1709_);
lean_dec_ref_known(v_val_1704_, 2);
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_array_get_size(v_children_1709_);
v___x_1712_ = lean_nat_dec_lt(v___x_1710_, v___x_1711_);
if (v___x_1712_ == 0)
{
lean_dec_ref(v_children_1709_);
v___y_1675_ = v___y_1701_;
v___y_1676_ = v___y_1700_;
v___y_1677_ = v___y_1702_;
v___y_1678_ = v___y_1703_;
v_result_1679_ = v_result_1612_;
v___y_1680_ = v___y_1613_;
v___y_1681_ = v___y_1614_;
v___y_1682_ = v___y_1615_;
v___y_1683_ = v___y_1616_;
goto v___jp_1674_;
}
else
{
lean_object* v___x_1713_; lean_object* v_fst_1714_; lean_object* v_snd_1715_; lean_object* v___x_1716_; uint8_t v___x_1717_; 
v___x_1713_ = lean_array_fget(v_children_1709_, v___x_1710_);
lean_dec_ref(v_children_1709_);
v_fst_1714_ = lean_ctor_get(v___x_1713_, 0);
lean_inc(v_fst_1714_);
v_snd_1715_ = lean_ctor_get(v___x_1713_, 1);
lean_inc(v_snd_1715_);
lean_dec(v___x_1713_);
v___x_1716_ = lean_box(0);
v___x_1717_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_1714_, v___x_1716_);
lean_dec(v_fst_1714_);
if (v___x_1717_ == 0)
{
lean_dec(v_snd_1715_);
v___y_1675_ = v___y_1701_;
v___y_1676_ = v___y_1700_;
v___y_1677_ = v___y_1702_;
v___y_1678_ = v___y_1703_;
v_result_1679_ = v_result_1612_;
v___y_1680_ = v___y_1613_;
v___y_1681_ = v___y_1614_;
v___y_1682_ = v___y_1615_;
v___y_1683_ = v___y_1616_;
goto v___jp_1674_;
}
else
{
v___y_1691_ = v___y_1700_;
v___y_1692_ = v___y_1701_;
v___y_1693_ = v___y_1702_;
v___y_1694_ = v___y_1703_;
v_val_1695_ = v_snd_1715_;
goto v___jp_1690_;
}
}
}
case 4:
{
lean_object* v_children_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v_children_1718_ = lean_ctor_get(v_val_1704_, 1);
lean_inc_ref(v_children_1718_);
lean_dec_ref_known(v_val_1704_, 2);
v___x_1719_ = lean_box(0);
lean_inc_ref(v___y_1699_);
v___x_1720_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_1699_, v_children_1718_, v___x_1719_);
if (!lean_is_scalar(v___x_1720_))
{
lean_object* v_val_1721_; 
v_val_1721_ = lean_ctor_get(v___x_1720_, 0);
lean_inc(v_val_1721_);
lean_dec_ref_known(v___x_1720_, 1);
v___y_1691_ = v___y_1700_;
v___y_1692_ = v___y_1701_;
v___y_1693_ = v___y_1702_;
v___y_1694_ = v___y_1703_;
v_val_1695_ = v_val_1721_;
goto v___jp_1690_;
}
else
{
v___y_1675_ = v___y_1701_;
v___y_1676_ = v___y_1700_;
v___y_1677_ = v___y_1702_;
v___y_1678_ = v___y_1703_;
v_result_1679_ = v_result_1612_;
v___y_1680_ = v___y_1613_;
v___y_1681_ = v___y_1614_;
v___y_1682_ = v___y_1615_;
v___y_1683_ = v___y_1616_;
goto v___jp_1674_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___boxed(lean_object* v_todo_1792_, lean_object* v_c_1793_, lean_object* v_result_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1792_, v_c_1793_, v_result_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(lean_object* v_todo_1801_, lean_object* v_c_1802_, lean_object* v_result_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1801_, v_c_1802_, v_result_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___boxed(lean_object* v_todo_1810_, lean_object* v_c_1811_, lean_object* v_result_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_){
_start:
{
lean_object* v_res_1818_; 
v_res_1818_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(v_todo_1810_, v_c_1811_, v_result_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_);
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
lean_dec(v_a_1814_);
lean_dec_ref(v_a_1813_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(lean_object* v_00_u03b1_1819_, lean_object* v_todo_1820_, lean_object* v_c_1821_, lean_object* v_result_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1820_, v_c_1821_, v_result_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_1829_, lean_object* v_todo_1830_, lean_object* v_c_1831_, lean_object* v_result_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(v_00_u03b1_1829_, v_todo_1830_, v_c_1831_, v_result_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_);
lean_dec(v_a_1836_);
lean_dec_ref(v_a_1835_);
lean_dec(v_a_1834_);
lean_dec_ref(v_a_1833_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(lean_object* v_00_u03b1_1839_, lean_object* v_todo_1840_, lean_object* v_c_1841_, lean_object* v_result_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_){
_start:
{
lean_object* v___x_1848_; 
v___x_1848_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1840_, v_c_1841_, v_result_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___boxed(lean_object* v_00_u03b1_1849_, lean_object* v_todo_1850_, lean_object* v_c_1851_, lean_object* v_result_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(v_00_u03b1_1849_, v_todo_1850_, v_c_1851_, v_result_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_);
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec(v___y_1854_);
lean_dec_ref(v___y_1853_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(lean_object* v_00_u03b1_1859_, lean_object* v_as_1860_, lean_object* v_k_1861_, lean_object* v_x_1862_, lean_object* v_x_1863_, lean_object* v_x_1864_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1860_, v_k_1861_, v_x_1862_, v_x_1863_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1866_, lean_object* v_as_1867_, lean_object* v_k_1868_, lean_object* v_x_1869_, lean_object* v_x_1870_, lean_object* v_x_1871_){
_start:
{
lean_object* v_res_1872_; 
v_res_1872_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(v_00_u03b1_1866_, v_as_1867_, v_k_1868_, v_x_1869_, v_x_1870_, v_x_1871_);
lean_dec_ref(v_k_1868_);
lean_dec_ref(v_as_1867_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(lean_object* v_d_1873_, lean_object* v_k_1874_, lean_object* v_args_1875_, lean_object* v_result_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v___x_1882_; 
v___x_1882_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1873_, v_k_1874_);
if (!lean_is_scalar(v___x_1882_))
{
lean_object* v_val_1884_; lean_object* v___x_1885_; 
v_val_1884_ = lean_ctor_get(v___x_1882_, 0);
lean_inc(v_val_1884_);
lean_dec_ref_known(v___x_1882_, 1);
v___x_1885_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_args_1875_, v_val_1884_, v_result_1876_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_);
return v___x_1885_;
}
else
{
lean_object* v___x_1883_; 
lean_dec_ref(v_args_1875_);
v___x_1883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1883_, 0, v_result_1876_);
return v___x_1883_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg___boxed(lean_object* v_d_1886_, lean_object* v_k_1887_, lean_object* v_args_1888_, lean_object* v_result_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_){
_start:
{
lean_object* v_res_1895_; 
v_res_1895_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1886_, v_k_1887_, v_args_1888_, v_result_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_);
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
lean_dec(v_a_1891_);
lean_dec_ref(v_a_1890_);
lean_dec(v_k_1887_);
lean_dec_ref(v_d_1886_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(lean_object* v_00_u03b1_1896_, lean_object* v_d_1897_, lean_object* v_k_1898_, lean_object* v_args_1899_, lean_object* v_result_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1897_, v_k_1898_, v_args_1899_, v_result_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___boxed(lean_object* v_00_u03b1_1907_, lean_object* v_d_1908_, lean_object* v_k_1909_, lean_object* v_args_1910_, lean_object* v_result_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(v_00_u03b1_1907_, v_d_1908_, v_k_1909_, v_args_1910_, v_result_1911_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_);
lean_dec(v_a_1915_);
lean_dec_ref(v_a_1914_);
lean_dec(v_a_1913_);
lean_dec_ref(v_a_1912_);
lean_dec(v_k_1909_);
lean_dec_ref(v_d_1908_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(lean_object* v_e_1918_, uint8_t v___x_1919_, lean_object* v_result_1920_, lean_object* v_d_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v___x_1927_; 
v___x_1927_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1918_, v___x_1919_, v___x_1919_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
if (lean_ptr_tag(v___x_1927_) == 0)
{
lean_object* v_a_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1971_; 
v_a_1928_ = lean_ctor_get(v___x_1927_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1927_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1930_ = v___x_1927_;
v_isShared_1931_ = v_isSharedCheck_1971_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_a_1928_);
lean_dec(v___x_1927_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1971_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v_fst_1932_; 
v_fst_1932_ = lean_ctor_get(v_a_1928_, 0);
lean_inc(v_fst_1932_);
if (lean_obj_tag(v_fst_1932_) == 0)
{
lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1942_; 
v_isSharedCheck_1942_ = !lean_is_exclusive(v_a_1928_);
if (v_isSharedCheck_1942_ == 0)
{
lean_object* v_unused_1943_; lean_object* v_unused_1944_; 
v_unused_1943_ = lean_ctor_get(v_a_1928_, 1);
lean_dec(v_unused_1943_);
v_unused_1944_ = lean_ctor_get(v_a_1928_, 0);
lean_dec(v_unused_1944_);
v___x_1934_ = v_a_1928_;
v_isShared_1935_ = v_isSharedCheck_1942_;
goto v_resetjp_1933_;
}
else
{
lean_dec(v_a_1928_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1942_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 1, v_result_1920_);
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_fst_1932_);
lean_ctor_set(v_reuseFailAlloc_1941_, 1, v_result_1920_);
v___x_1937_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
lean_object* v___x_1939_; 
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 0, v___x_1937_);
v___x_1939_ = v___x_1930_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___x_1937_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
else
{
lean_object* v_snd_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1969_; 
lean_del_object(v___x_1930_);
v_snd_1945_ = lean_ctor_get(v_a_1928_, 1);
v_isSharedCheck_1969_ = !lean_is_exclusive(v_a_1928_);
if (v_isSharedCheck_1969_ == 0)
{
lean_object* v_unused_1970_; 
v_unused_1970_ = lean_ctor_get(v_a_1928_, 0);
lean_dec(v_unused_1970_);
v___x_1947_ = v_a_1928_;
v_isShared_1948_ = v_isSharedCheck_1969_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_snd_1945_);
lean_dec(v_a_1928_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1969_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1949_; 
v___x_1949_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1921_, v_fst_1932_, v_snd_1945_, v_result_1920_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
if (lean_ptr_tag(v___x_1949_) == 0)
{
lean_object* v_a_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1960_; 
v_a_1950_ = lean_ctor_get(v___x_1949_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1952_ = v___x_1949_;
v_isShared_1953_ = v_isSharedCheck_1960_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_a_1950_);
lean_dec(v___x_1949_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1960_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1955_; 
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 1, v_a_1950_);
v___x_1955_ = v___x_1947_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_fst_1932_);
lean_ctor_set(v_reuseFailAlloc_1959_, 1, v_a_1950_);
v___x_1955_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
lean_object* v___x_1957_; 
if (v_isShared_1953_ == 0)
{
lean_ctor_set(v___x_1952_, 0, v___x_1955_);
v___x_1957_ = v___x_1952_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1955_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
}
else
{
lean_object* v_a_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1968_; 
lean_del_object(v___x_1947_);
lean_dec(v_fst_1932_);
v_a_1961_ = lean_ctor_get(v___x_1949_, 0);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1963_ = v___x_1949_;
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_a_1961_);
lean_dec(v___x_1949_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1966_; 
if (v_isShared_1964_ == 0)
{
v___x_1966_ = v___x_1963_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_a_1961_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1979_; 
lean_dec_ref(v_result_1920_);
v_a_1972_ = lean_ctor_get(v___x_1927_, 0);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1927_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1974_ = v___x_1927_;
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_a_1972_);
lean_dec(v___x_1927_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1979_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1972_);
v___x_1977_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
return v___x_1977_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0___boxed(lean_object* v_e_1980_, lean_object* v___x_1981_, lean_object* v_result_1982_, lean_object* v_d_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
uint8_t v___x_541__boxed_1989_; lean_object* v_res_1990_; 
v___x_541__boxed_1989_ = lean_unbox(v___x_1981_);
v_res_1990_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1980_, v___x_541__boxed_1989_, v_result_1982_, v_d_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec_ref(v_d_1983_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(lean_object* v_d_1991_, lean_object* v_e_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v___y_1999_; lean_object* v___x_2016_; uint8_t v_transparency_2017_; lean_object* v_result_2018_; uint8_t v___x_2019_; uint8_t v___x_2020_; uint8_t v___x_2021_; 
v___x_2016_ = l_Lean_Meta_Context_config(v_a_1993_);
v_transparency_2017_ = lean_ctor_get_uint8(v___x_2016_, 9);
lean_dec_ref(v___x_2016_);
v_result_2018_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1991_);
v___x_2019_ = 1;
v___x_2020_ = 2;
v___x_2021_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2017_, v___x_2020_);
if (v___x_2021_ == 0)
{
lean_object* v_keyedConfig_2022_; uint8_t v_trackZetaDelta_2023_; lean_object* v_zetaDeltaSet_2024_; lean_object* v_lctx_2025_; lean_object* v_localInstances_2026_; lean_object* v_defEqCtx_x3f_2027_; lean_object* v_synthPendingDepth_2028_; lean_object* v_customCanUnfoldPredicate_x3f_2029_; uint8_t v_univApprox_2030_; uint8_t v_inTypeClassResolution_2031_; uint8_t v_cacheInferType_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v_keyedConfig_2022_ = lean_ctor_get(v_a_1993_, 0);
v_trackZetaDelta_2023_ = lean_ctor_get_uint8(v_a_1993_, sizeof(void*)*7);
v_zetaDeltaSet_2024_ = lean_ctor_get(v_a_1993_, 1);
v_lctx_2025_ = lean_ctor_get(v_a_1993_, 2);
v_localInstances_2026_ = lean_ctor_get(v_a_1993_, 3);
v_defEqCtx_x3f_2027_ = lean_ctor_get(v_a_1993_, 4);
v_synthPendingDepth_2028_ = lean_ctor_get(v_a_1993_, 5);
v_customCanUnfoldPredicate_x3f_2029_ = lean_ctor_get(v_a_1993_, 6);
v_univApprox_2030_ = lean_ctor_get_uint8(v_a_1993_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2031_ = lean_ctor_get_uint8(v_a_1993_, sizeof(void*)*7 + 2);
v_cacheInferType_2032_ = lean_ctor_get_uint8(v_a_1993_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2022_);
v___x_2033_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2020_, v_keyedConfig_2022_);
lean_inc(v_customCanUnfoldPredicate_x3f_2029_);
lean_inc(v_synthPendingDepth_2028_);
lean_inc(v_defEqCtx_x3f_2027_);
lean_inc_ref(v_localInstances_2026_);
lean_inc_ref(v_lctx_2025_);
lean_inc(v_zetaDeltaSet_2024_);
v___x_2034_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2034_, 0, v___x_2033_);
lean_ctor_set(v___x_2034_, 1, v_zetaDeltaSet_2024_);
lean_ctor_set(v___x_2034_, 2, v_lctx_2025_);
lean_ctor_set(v___x_2034_, 3, v_localInstances_2026_);
lean_ctor_set(v___x_2034_, 4, v_defEqCtx_x3f_2027_);
lean_ctor_set(v___x_2034_, 5, v_synthPendingDepth_2028_);
lean_ctor_set(v___x_2034_, 6, v_customCanUnfoldPredicate_x3f_2029_);
lean_ctor_set_uint8(v___x_2034_, sizeof(void*)*7, v_trackZetaDelta_2023_);
lean_ctor_set_uint8(v___x_2034_, sizeof(void*)*7 + 1, v_univApprox_2030_);
lean_ctor_set_uint8(v___x_2034_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2031_);
lean_ctor_set_uint8(v___x_2034_, sizeof(void*)*7 + 3, v_cacheInferType_2032_);
v___x_2035_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1992_, v___x_2019_, v_result_2018_, v_d_1991_, v___x_2034_, v_a_1994_, v_a_1995_, v_a_1996_);
lean_dec_ref_known(v___x_2034_, 7);
v___y_1999_ = v___x_2035_;
goto v___jp_1998_;
}
else
{
lean_object* v___x_2036_; 
v___x_2036_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1992_, v___x_2019_, v_result_2018_, v_d_1991_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
v___y_1999_ = v___x_2036_;
goto v___jp_1998_;
}
v___jp_1998_:
{
if (lean_ptr_tag(v___y_1999_) == 0)
{
lean_object* v_a_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2007_; 
v_a_2000_ = lean_ctor_get(v___y_1999_, 0);
v_isSharedCheck_2007_ = !lean_is_exclusive(v___y_1999_);
if (v_isSharedCheck_2007_ == 0)
{
v___x_2002_ = v___y_1999_;
v_isShared_2003_ = v_isSharedCheck_2007_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_a_2000_);
lean_dec(v___y_1999_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2007_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v___x_2005_; 
if (v_isShared_2003_ == 0)
{
v___x_2005_ = v___x_2002_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_a_2000_);
v___x_2005_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
return v___x_2005_;
}
}
}
else
{
lean_object* v_a_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2015_; 
v_a_2008_ = lean_ctor_get(v___y_1999_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v___y_1999_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2010_ = v___y_1999_;
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_a_2008_);
lean_dec(v___y_1999_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2013_; 
if (v_isShared_2011_ == 0)
{
v___x_2013_ = v___x_2010_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_a_2008_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___boxed(lean_object* v_d_2037_, lean_object* v_e_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_){
_start:
{
lean_object* v_res_2044_; 
v_res_2044_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2037_, v_e_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
lean_dec(v_a_2042_);
lean_dec_ref(v_a_2041_);
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
lean_dec_ref(v_d_2037_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(lean_object* v_00_u03b1_2045_, lean_object* v_d_2046_, lean_object* v_e_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_){
_start:
{
lean_object* v___x_2053_; 
v___x_2053_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2046_, v_e_2047_, v_a_2048_, v_a_2049_, v_a_2050_, v_a_2051_);
return v___x_2053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_2054_, lean_object* v_d_2055_, lean_object* v_e_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v_res_2062_; 
v_res_2062_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(v_00_u03b1_2054_, v_d_2055_, v_e_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_a_2058_);
lean_dec_ref(v_a_2057_);
lean_dec_ref(v_d_2055_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg(lean_object* v_d_2063_, lean_object* v_e_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_){
_start:
{
lean_object* v___x_2070_; 
v___x_2070_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2063_, v_e_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_);
if (lean_ptr_tag(v___x_2070_) == 0)
{
lean_object* v_a_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2079_; 
v_a_2071_ = lean_ctor_get(v___x_2070_, 0);
v_isSharedCheck_2079_ = !lean_is_exclusive(v___x_2070_);
if (v_isSharedCheck_2079_ == 0)
{
v___x_2073_ = v___x_2070_;
v_isShared_2074_ = v_isSharedCheck_2079_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_a_2071_);
lean_dec(v___x_2070_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2079_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v_snd_2075_; lean_object* v___x_2077_; 
v_snd_2075_ = lean_ctor_get(v_a_2071_, 1);
lean_inc(v_snd_2075_);
lean_dec(v_a_2071_);
if (v_isShared_2074_ == 0)
{
lean_ctor_set(v___x_2073_, 0, v_snd_2075_);
v___x_2077_ = v___x_2073_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_snd_2075_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
return v___x_2077_;
}
}
}
else
{
lean_object* v_a_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2087_; 
v_a_2080_ = lean_ctor_get(v___x_2070_, 0);
v_isSharedCheck_2087_ = !lean_is_exclusive(v___x_2070_);
if (v_isSharedCheck_2087_ == 0)
{
v___x_2082_ = v___x_2070_;
v_isShared_2083_ = v_isSharedCheck_2087_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_a_2080_);
lean_dec(v___x_2070_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2087_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2085_; 
if (v_isShared_2083_ == 0)
{
v___x_2085_ = v___x_2082_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v_a_2080_);
v___x_2085_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
return v___x_2085_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg___boxed(lean_object* v_d_2088_, lean_object* v_e_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_){
_start:
{
lean_object* v_res_2095_; 
v_res_2095_ = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_2088_, v_e_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
lean_dec(v_a_2093_);
lean_dec_ref(v_a_2092_);
lean_dec(v_a_2091_);
lean_dec_ref(v_a_2090_);
lean_dec_ref(v_d_2088_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch(lean_object* v_00_u03b1_2096_, lean_object* v_d_2097_, lean_object* v_e_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_){
_start:
{
lean_object* v___x_2104_; 
v___x_2104_ = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_2097_, v_e_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___boxed(lean_object* v_00_u03b1_2105_, lean_object* v_d_2106_, lean_object* v_e_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_){
_start:
{
lean_object* v_res_2113_; 
v_res_2113_ = l_Lean_Meta_DiscrTree_getMatch(v_00_u03b1_2105_, v_d_2106_, v_e_2107_, v_a_2108_, v_a_2109_, v_a_2110_, v_a_2111_);
lean_dec(v_a_2111_);
lean_dec_ref(v_a_2110_);
lean_dec(v_a_2109_);
lean_dec_ref(v_a_2108_);
lean_dec_ref(v_d_2106_);
return v_res_2113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(lean_object* v_d_2114_, lean_object* v_k_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
lean_object* v_k_2126_; lean_object* v___y_2127_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; 
switch(lean_obj_tag(v_k_2115_))
{
case 4:
{
lean_object* v_a_2143_; lean_object* v_a_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2155_; 
v_a_2143_ = lean_ctor_get(v_k_2115_, 0);
v_a_2144_ = lean_ctor_get(v_k_2115_, 1);
v_isSharedCheck_2155_ = !lean_is_exclusive(v_k_2115_);
if (v_isSharedCheck_2155_ == 0)
{
v___x_2146_ = v_k_2115_;
v_isShared_2147_ = v_isSharedCheck_2155_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_a_2144_);
lean_inc(v_a_2143_);
lean_dec(v_k_2115_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2155_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v_zero_2148_; uint8_t v_isZero_2149_; 
v_zero_2148_ = lean_unsigned_to_nat(0u);
v_isZero_2149_ = lean_nat_dec_eq(v_a_2144_, v_zero_2148_);
if (v_isZero_2149_ == 0)
{
lean_object* v_one_2150_; lean_object* v_n_2151_; lean_object* v___x_2153_; 
v_one_2150_ = lean_unsigned_to_nat(1u);
v_n_2151_ = lean_nat_sub(v_a_2144_, v_one_2150_);
lean_dec(v_a_2144_);
if (v_isShared_2147_ == 0)
{
lean_ctor_set(v___x_2146_, 1, v_n_2151_);
v___x_2153_ = v___x_2146_;
goto v_reusejp_2152_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v_a_2143_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v_n_2151_);
v___x_2153_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2152_;
}
v_reusejp_2152_:
{
v_k_2126_ = v___x_2153_;
v___y_2127_ = v_a_2116_;
v___y_2128_ = v_a_2117_;
v___y_2129_ = v_a_2118_;
v___y_2130_ = v_a_2119_;
goto v___jp_2125_;
}
}
else
{
lean_del_object(v___x_2146_);
lean_dec(v_a_2144_);
lean_dec(v_a_2143_);
goto v___jp_2121_;
}
}
}
case 3:
{
lean_object* v_a_2156_; lean_object* v_a_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2168_; 
v_a_2156_ = lean_ctor_get(v_k_2115_, 0);
v_a_2157_ = lean_ctor_get(v_k_2115_, 1);
v_isSharedCheck_2168_ = !lean_is_exclusive(v_k_2115_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2159_ = v_k_2115_;
v_isShared_2160_ = v_isSharedCheck_2168_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_a_2157_);
lean_inc(v_a_2156_);
lean_dec(v_k_2115_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2168_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v_zero_2161_; uint8_t v_isZero_2162_; 
v_zero_2161_ = lean_unsigned_to_nat(0u);
v_isZero_2162_ = lean_nat_dec_eq(v_a_2157_, v_zero_2161_);
if (v_isZero_2162_ == 0)
{
lean_object* v_one_2163_; lean_object* v_n_2164_; lean_object* v___x_2166_; 
v_one_2163_ = lean_unsigned_to_nat(1u);
v_n_2164_ = lean_nat_sub(v_a_2157_, v_one_2163_);
lean_dec(v_a_2157_);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 1, v_n_2164_);
v___x_2166_ = v___x_2159_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_a_2156_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v_n_2164_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
v_k_2126_ = v___x_2166_;
v___y_2127_ = v_a_2116_;
v___y_2128_ = v_a_2117_;
v___y_2129_ = v_a_2118_;
v___y_2130_ = v_a_2119_;
goto v___jp_2125_;
}
}
else
{
lean_del_object(v___x_2159_);
lean_dec(v_a_2157_);
lean_dec(v_a_2156_);
goto v___jp_2121_;
}
}
}
case 6:
{
lean_object* v_a_2169_; lean_object* v_a_2170_; lean_object* v_a_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2182_; 
v_a_2169_ = lean_ctor_get(v_k_2115_, 0);
v_a_2170_ = lean_ctor_get(v_k_2115_, 1);
v_a_2171_ = lean_ctor_get(v_k_2115_, 2);
v_isSharedCheck_2182_ = !lean_is_exclusive(v_k_2115_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2173_ = v_k_2115_;
v_isShared_2174_ = v_isSharedCheck_2182_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_a_2171_);
lean_inc(v_a_2170_);
lean_inc(v_a_2169_);
lean_dec(v_k_2115_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2182_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v_zero_2175_; uint8_t v_isZero_2176_; 
v_zero_2175_ = lean_unsigned_to_nat(0u);
v_isZero_2176_ = lean_nat_dec_eq(v_a_2171_, v_zero_2175_);
if (v_isZero_2176_ == 0)
{
lean_object* v_one_2177_; lean_object* v_n_2178_; lean_object* v___x_2180_; 
v_one_2177_ = lean_unsigned_to_nat(1u);
v_n_2178_ = lean_nat_sub(v_a_2171_, v_one_2177_);
lean_dec(v_a_2171_);
if (v_isShared_2174_ == 0)
{
lean_ctor_set(v___x_2173_, 2, v_n_2178_);
v___x_2180_ = v___x_2173_;
goto v_reusejp_2179_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v_a_2169_);
lean_ctor_set(v_reuseFailAlloc_2181_, 1, v_a_2170_);
lean_ctor_set(v_reuseFailAlloc_2181_, 2, v_n_2178_);
v___x_2180_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2179_;
}
v_reusejp_2179_:
{
v_k_2126_ = v___x_2180_;
v___y_2127_ = v_a_2116_;
v___y_2128_ = v_a_2117_;
v___y_2129_ = v_a_2118_;
v___y_2130_ = v_a_2119_;
goto v___jp_2125_;
}
}
else
{
lean_del_object(v___x_2173_);
lean_dec(v_a_2171_);
lean_dec(v_a_2170_);
lean_dec(v_a_2169_);
goto v___jp_2121_;
}
}
}
default: 
{
lean_dec(v_k_2115_);
goto v___jp_2121_;
}
}
v___jp_2121_:
{
uint8_t v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2122_ = 0;
v___x_2123_ = lean_box(v___x_2122_);
v___x_2124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2124_, 0, v___x_2123_);
return v___x_2124_;
}
v___jp_2125_:
{
lean_object* v___x_2131_; 
v___x_2131_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2114_, v_k_2126_);
if (!lean_is_scalar(v___x_2131_))
{
lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2141_; 
lean_dec(v_k_2126_);
v_isSharedCheck_2141_ = !lean_is_exclusive(v___x_2131_);
if (v_isSharedCheck_2141_ == 0)
{
lean_object* v_unused_2142_; 
v_unused_2142_ = lean_ctor_get(v___x_2131_, 0);
lean_dec(v_unused_2142_);
v___x_2134_ = v___x_2131_;
v_isShared_2135_ = v_isSharedCheck_2141_;
goto v_resetjp_2133_;
}
else
{
lean_dec(v___x_2131_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2141_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
uint8_t v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2139_; 
v___x_2136_ = 1;
v___x_2137_ = lean_box(v___x_2136_);
if (v_isShared_2135_ == 0)
{
lean_ctor_set_tag(v___x_2134_, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2137_);
v___x_2139_ = v___x_2134_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_2137_);
v___x_2139_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
return v___x_2139_;
}
}
}
else
{
v_k_2115_ = v_k_2126_;
v_a_2116_ = v___y_2127_;
v_a_2117_ = v___y_2128_;
v_a_2118_ = v___y_2129_;
v_a_2119_ = v___y_2130_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object* v_d_2183_, lean_object* v_k_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2183_, v_k_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_);
lean_dec(v_a_2188_);
lean_dec_ref(v_a_2187_);
lean_dec(v_a_2186_);
lean_dec_ref(v_a_2185_);
lean_dec_ref(v_d_2183_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(lean_object* v_00_u03b1_2191_, lean_object* v_d_2192_, lean_object* v_k_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_){
_start:
{
lean_object* v___x_2199_; 
v___x_2199_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2192_, v_k_2193_, v_a_2194_, v_a_2195_, v_a_2196_, v_a_2197_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___boxed(lean_object* v_00_u03b1_2200_, lean_object* v_d_2201_, lean_object* v_k_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(v_00_u03b1_2200_, v_d_2201_, v_k_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_);
lean_dec(v_a_2206_);
lean_dec_ref(v_a_2205_);
lean_dec(v_a_2204_);
lean_dec_ref(v_a_2203_);
lean_dec_ref(v_d_2201_);
return v_res_2208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(lean_object* v_numExtra_2209_, size_t v_sz_2210_, size_t v_i_2211_, lean_object* v_bs_2212_){
_start:
{
uint8_t v___x_2213_; 
v___x_2213_ = lean_usize_dec_lt(v_i_2211_, v_sz_2210_);
if (v___x_2213_ == 0)
{
lean_dec(v_numExtra_2209_);
return v_bs_2212_;
}
else
{
lean_object* v_v_2214_; lean_object* v___x_2215_; lean_object* v_bs_x27_2216_; lean_object* v___x_2217_; size_t v___x_2218_; size_t v___x_2219_; lean_object* v___x_2220_; 
v_v_2214_ = lean_array_uget(v_bs_2212_, v_i_2211_);
v___x_2215_ = lean_unsigned_to_nat(0u);
v_bs_x27_2216_ = lean_array_uset(v_bs_2212_, v_i_2211_, v___x_2215_);
lean_inc(v_numExtra_2209_);
v___x_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2217_, 0, v_v_2214_);
lean_ctor_set(v___x_2217_, 1, v_numExtra_2209_);
v___x_2218_ = ((size_t)1ULL);
v___x_2219_ = lean_usize_add(v_i_2211_, v___x_2218_);
v___x_2220_ = lean_array_uset(v_bs_x27_2216_, v_i_2211_, v___x_2217_);
v_i_2211_ = v___x_2219_;
v_bs_2212_ = v___x_2220_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object* v_numExtra_2222_, lean_object* v_sz_2223_, lean_object* v_i_2224_, lean_object* v_bs_2225_){
_start:
{
size_t v_sz_boxed_2226_; size_t v_i_boxed_2227_; lean_object* v_res_2228_; 
v_sz_boxed_2226_ = lean_unbox_usize(v_sz_2223_);
lean_dec(v_sz_2223_);
v_i_boxed_2227_ = lean_unbox_usize(v_i_2224_);
lean_dec(v_i_2224_);
v_res_2228_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2222_, v_sz_boxed_2226_, v_i_boxed_2227_, v_bs_2225_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(lean_object* v_d_2229_, lean_object* v_e_2230_, lean_object* v_numExtra_2231_, lean_object* v_result_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_){
_start:
{
lean_object* v___x_2238_; 
lean_inc_ref(v_e_2230_);
v___x_2238_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2229_, v_e_2230_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_);
if (lean_ptr_tag(v___x_2238_) == 0)
{
lean_object* v_a_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2256_; 
v_a_2239_ = lean_ctor_get(v___x_2238_, 0);
v_isSharedCheck_2256_ = !lean_is_exclusive(v___x_2238_);
if (v_isSharedCheck_2256_ == 0)
{
v___x_2241_ = v___x_2238_;
v_isShared_2242_ = v_isSharedCheck_2256_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_a_2239_);
lean_dec(v___x_2238_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2256_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v_snd_2243_; size_t v_sz_2244_; size_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; uint8_t v___x_2248_; 
v_snd_2243_ = lean_ctor_get(v_a_2239_, 1);
lean_inc(v_snd_2243_);
lean_dec(v_a_2239_);
v_sz_2244_ = lean_array_size(v_snd_2243_);
v___x_2245_ = ((size_t)0ULL);
lean_inc(v_numExtra_2231_);
v___x_2246_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2231_, v_sz_2244_, v___x_2245_, v_snd_2243_);
v___x_2247_ = l_Array_append___redArg(v_result_2232_, v___x_2246_);
lean_dec_ref(v___x_2246_);
v___x_2248_ = l_Lean_Expr_isApp(v_e_2230_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2250_; 
lean_dec(v_numExtra_2231_);
lean_dec_ref(v_e_2230_);
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 0, v___x_2247_);
v___x_2250_ = v___x_2241_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2247_);
v___x_2250_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
return v___x_2250_;
}
}
else
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
lean_del_object(v___x_2241_);
v___x_2252_ = l_Lean_Expr_appFn_x21(v_e_2230_);
lean_dec_ref(v_e_2230_);
v___x_2253_ = lean_unsigned_to_nat(1u);
v___x_2254_ = lean_nat_add(v_numExtra_2231_, v___x_2253_);
lean_dec(v_numExtra_2231_);
v_e_2230_ = v___x_2252_;
v_numExtra_2231_ = v___x_2254_;
v_result_2232_ = v___x_2247_;
goto _start;
}
}
}
else
{
lean_object* v_a_2257_; lean_object* v___x_2259_; uint8_t v_isShared_2260_; uint8_t v_isSharedCheck_2264_; 
lean_dec_ref(v_result_2232_);
lean_dec(v_numExtra_2231_);
lean_dec_ref(v_e_2230_);
v_a_2257_ = lean_ctor_get(v___x_2238_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v___x_2238_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2259_ = v___x_2238_;
v_isShared_2260_ = v_isSharedCheck_2264_;
goto v_resetjp_2258_;
}
else
{
lean_inc(v_a_2257_);
lean_dec(v___x_2238_);
v___x_2259_ = lean_box(0);
v_isShared_2260_ = v_isSharedCheck_2264_;
goto v_resetjp_2258_;
}
v_resetjp_2258_:
{
lean_object* v___x_2262_; 
if (v_isShared_2260_ == 0)
{
v___x_2262_ = v___x_2259_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_a_2257_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
return v___x_2262_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg___boxed(lean_object* v_d_2265_, lean_object* v_e_2266_, lean_object* v_numExtra_2267_, lean_object* v_result_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2265_, v_e_2266_, v_numExtra_2267_, v_result_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
lean_dec_ref(v_d_2265_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(lean_object* v_00_u03b1_2275_, lean_object* v_d_2276_, lean_object* v_e_2277_, lean_object* v_numExtra_2278_, lean_object* v_result_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2276_, v_e_2277_, v_numExtra_2278_, v_result_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___boxed(lean_object* v_00_u03b1_2286_, lean_object* v_d_2287_, lean_object* v_e_2288_, lean_object* v_numExtra_2289_, lean_object* v_result_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
lean_object* v_res_2296_; 
v_res_2296_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(v_00_u03b1_2286_, v_d_2287_, v_e_2288_, v_numExtra_2289_, v_result_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_);
lean_dec(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec_ref(v_d_2287_);
return v_res_2296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(lean_object* v_00_u03b1_2297_, lean_object* v_numExtra_2298_, size_t v_sz_2299_, size_t v_i_2300_, lean_object* v_bs_2301_){
_start:
{
lean_object* v___x_2302_; 
v___x_2302_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2298_, v_sz_2299_, v_i_2300_, v_bs_2301_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___boxed(lean_object* v_00_u03b1_2303_, lean_object* v_numExtra_2304_, lean_object* v_sz_2305_, lean_object* v_i_2306_, lean_object* v_bs_2307_){
_start:
{
size_t v_sz_boxed_2308_; size_t v_i_boxed_2309_; lean_object* v_res_2310_; 
v_sz_boxed_2308_ = lean_unbox_usize(v_sz_2305_);
lean_dec(v_sz_2305_);
v_i_boxed_2309_ = lean_unbox_usize(v_i_2306_);
lean_dec(v_i_2306_);
v_res_2310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(v_00_u03b1_2303_, v_numExtra_2304_, v_sz_boxed_2308_, v_i_boxed_2309_, v_bs_2307_);
return v_res_2310_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(lean_object* v_x_2311_){
_start:
{
uint8_t v___x_2312_; 
v___x_2312_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg___boxed(lean_object* v_x_2313_){
_start:
{
uint8_t v_res_2314_; lean_object* v_r_2315_; 
v_res_2314_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(v_x_2313_);
lean_dec_ref(v_x_2313_);
v_r_2315_ = lean_box(v_res_2314_);
return v_r_2315_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(lean_object* v_00_u03b2_2316_, lean_object* v_x_2317_){
_start:
{
uint8_t v___x_2318_; 
v___x_2318_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2317_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___boxed(lean_object* v_00_u03b2_2319_, lean_object* v_x_2320_){
_start:
{
uint8_t v_res_2321_; lean_object* v_r_2322_; 
v_res_2321_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(v_00_u03b2_2319_, v_x_2320_);
lean_dec_ref(v_x_2320_);
v_r_2322_ = lean_box(v_res_2321_);
return v_r_2322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(size_t v_sz_2323_, size_t v_i_2324_, lean_object* v_bs_2325_){
_start:
{
uint8_t v___x_2326_; 
v___x_2326_ = lean_usize_dec_lt(v_i_2324_, v_sz_2323_);
if (v___x_2326_ == 0)
{
return v_bs_2325_;
}
else
{
lean_object* v_v_2327_; lean_object* v___x_2328_; lean_object* v_bs_x27_2329_; lean_object* v___x_2330_; size_t v___x_2331_; size_t v___x_2332_; lean_object* v___x_2333_; 
v_v_2327_ = lean_array_uget(v_bs_2325_, v_i_2324_);
v___x_2328_ = lean_unsigned_to_nat(0u);
v_bs_x27_2329_ = lean_array_uset(v_bs_2325_, v_i_2324_, v___x_2328_);
v___x_2330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2330_, 0, v_v_2327_);
lean_ctor_set(v___x_2330_, 1, v___x_2328_);
v___x_2331_ = ((size_t)1ULL);
v___x_2332_ = lean_usize_add(v_i_2324_, v___x_2331_);
v___x_2333_ = lean_array_uset(v_bs_x27_2329_, v_i_2324_, v___x_2330_);
v_i_2324_ = v___x_2332_;
v_bs_2325_ = v___x_2333_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg___boxed(lean_object* v_sz_2335_, lean_object* v_i_2336_, lean_object* v_bs_2337_){
_start:
{
size_t v_sz_boxed_2338_; size_t v_i_boxed_2339_; lean_object* v_res_2340_; 
v_sz_boxed_2338_ = lean_unbox_usize(v_sz_2335_);
lean_dec(v_sz_2335_);
v_i_boxed_2339_ = lean_unbox_usize(v_i_2336_);
lean_dec(v_i_2336_);
v_res_2340_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_boxed_2338_, v_i_boxed_2339_, v_bs_2337_);
return v_res_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object* v_d_2343_, lean_object* v_e_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_){
_start:
{
uint8_t v___x_2350_; 
v___x_2350_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_d_2343_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; 
lean_inc_ref(v_e_2344_);
v___x_2351_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2343_, v_e_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2351_) == 0)
{
lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2386_; 
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2386_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2354_ = v___x_2351_;
v_isShared_2355_ = v_isSharedCheck_2386_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_dec(v___x_2351_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2386_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v_fst_2356_; lean_object* v_snd_2357_; size_t v_sz_2358_; size_t v___x_2359_; lean_object* v___x_2360_; uint8_t v___x_2361_; 
v_fst_2356_ = lean_ctor_get(v_a_2352_, 0);
lean_inc(v_fst_2356_);
v_snd_2357_ = lean_ctor_get(v_a_2352_, 1);
lean_inc(v_snd_2357_);
lean_dec(v_a_2352_);
v_sz_2358_ = lean_array_size(v_snd_2357_);
v___x_2359_ = ((size_t)0ULL);
v___x_2360_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_2358_, v___x_2359_, v_snd_2357_);
v___x_2361_ = l_Lean_Expr_isApp(v_e_2344_);
if (v___x_2361_ == 0)
{
lean_object* v___x_2363_; 
lean_dec(v_fst_2356_);
lean_dec_ref(v_e_2344_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2360_);
v___x_2363_ = v___x_2354_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v___x_2360_);
v___x_2363_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
return v___x_2363_;
}
}
else
{
lean_object* v___x_2365_; 
lean_del_object(v___x_2354_);
v___x_2365_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2343_, v_fst_2356_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_);
if (lean_ptr_tag(v___x_2365_) == 0)
{
lean_object* v_a_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2377_; 
v_a_2366_ = lean_ctor_get(v___x_2365_, 0);
v_isSharedCheck_2377_ = !lean_is_exclusive(v___x_2365_);
if (v_isSharedCheck_2377_ == 0)
{
v___x_2368_ = v___x_2365_;
v_isShared_2369_ = v_isSharedCheck_2377_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_a_2366_);
lean_dec(v___x_2365_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2377_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
uint8_t v___x_2370_; 
v___x_2370_ = lean_unbox(v_a_2366_);
lean_dec(v_a_2366_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2372_; 
lean_dec_ref(v_e_2344_);
if (v_isShared_2369_ == 0)
{
lean_ctor_set(v___x_2368_, 0, v___x_2360_);
v___x_2372_ = v___x_2368_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2360_);
v___x_2372_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
return v___x_2372_;
}
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; 
lean_del_object(v___x_2368_);
v___x_2374_ = l_Lean_Expr_appFn_x21(v_e_2344_);
lean_dec_ref(v_e_2344_);
v___x_2375_ = lean_unsigned_to_nat(1u);
v___x_2376_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2343_, v___x_2374_, v___x_2375_, v___x_2360_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_);
return v___x_2376_;
}
}
}
else
{
lean_object* v_a_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2385_; 
lean_dec_ref(v___x_2360_);
lean_dec_ref(v_e_2344_);
v_a_2378_ = lean_ctor_get(v___x_2365_, 0);
v_isSharedCheck_2385_ = !lean_is_exclusive(v___x_2365_);
if (v_isSharedCheck_2385_ == 0)
{
v___x_2380_ = v___x_2365_;
v_isShared_2381_ = v_isSharedCheck_2385_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_a_2378_);
lean_dec(v___x_2365_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2385_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2383_; 
if (v_isShared_2381_ == 0)
{
v___x_2383_ = v___x_2380_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v_a_2378_);
v___x_2383_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
return v___x_2383_;
}
}
}
}
}
}
else
{
lean_object* v_a_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2394_; 
lean_dec_ref(v_e_2344_);
v_a_2387_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2394_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2394_ == 0)
{
v___x_2389_ = v___x_2351_;
v_isShared_2390_ = v_isSharedCheck_2394_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_a_2387_);
lean_dec(v___x_2351_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2394_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2392_; 
if (v_isShared_2390_ == 0)
{
v___x_2392_ = v___x_2389_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v_a_2387_);
v___x_2392_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
return v___x_2392_;
}
}
}
}
else
{
lean_object* v___x_2395_; lean_object* v___x_2396_; 
lean_dec_ref(v_e_2344_);
v___x_2395_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___closed__0));
v___x_2396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
return v___x_2396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object* v_d_2397_, lean_object* v_e_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2397_, v_e_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
lean_dec(v_a_2402_);
lean_dec_ref(v_a_2401_);
lean_dec(v_a_2400_);
lean_dec_ref(v_a_2399_);
lean_dec_ref(v_d_2397_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object* v_00_u03b1_2405_, lean_object* v_d_2406_, lean_object* v_e_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_){
_start:
{
lean_object* v___x_2413_; 
v___x_2413_ = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2406_, v_e_2407_, v_a_2408_, v_a_2409_, v_a_2410_, v_a_2411_);
return v___x_2413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object* v_00_u03b1_2414_, lean_object* v_d_2415_, lean_object* v_e_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_){
_start:
{
lean_object* v_res_2422_; 
v_res_2422_ = l_Lean_Meta_DiscrTree_getMatchWithExtra(v_00_u03b1_2414_, v_d_2415_, v_e_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_);
lean_dec(v_a_2420_);
lean_dec_ref(v_a_2419_);
lean_dec(v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec_ref(v_d_2415_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(lean_object* v_00_u03b1_2423_, size_t v_sz_2424_, size_t v_i_2425_, lean_object* v_bs_2426_){
_start:
{
lean_object* v___x_2427_; 
v___x_2427_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___redArg(v_sz_2424_, v_i_2425_, v_bs_2426_);
return v___x_2427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1___boxed(lean_object* v_00_u03b1_2428_, lean_object* v_sz_2429_, lean_object* v_i_2430_, lean_object* v_bs_2431_){
_start:
{
size_t v_sz_boxed_2432_; size_t v_i_boxed_2433_; lean_object* v_res_2434_; 
v_sz_boxed_2432_ = lean_unbox_usize(v_sz_2429_);
lean_dec(v_sz_2429_);
v_i_boxed_2433_ = lean_unbox_usize(v_i_2430_);
lean_dec(v_i_2430_);
v_res_2434_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__1(v_00_u03b1_2428_, v_sz_boxed_2432_, v_i_boxed_2433_, v_bs_2431_);
return v_res_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object* v_e_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_){
_start:
{
uint8_t v___x_2441_; lean_object* v___x_2442_; 
v___x_2441_ = 1;
v___x_2442_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_2435_, v___x_2441_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_);
if (lean_ptr_tag(v___x_2442_) == 0)
{
lean_object* v_a_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2466_; 
v_a_2443_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2466_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2445_ = v___x_2442_;
v_isShared_2446_ = v_isSharedCheck_2466_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_a_2443_);
lean_dec(v___x_2442_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2466_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v___x_2447_; lean_object* v___y_2449_; lean_object* v___x_2454_; 
v___x_2447_ = l_Lean_Expr_getAppNumArgs(v_a_2443_);
v___x_2454_ = l_Lean_Expr_getAppFn(v_a_2443_);
lean_dec(v_a_2443_);
switch(lean_ptr_tag(v___x_2454_))
{
case 9:
{
lean_object* v_a_2455_; lean_object* v___x_2456_; 
v_a_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc_ref(v_a_2455_);
lean_dec_ref_known(v___x_2454_, 1);
v___x_2456_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2456_, 0, v_a_2455_);
v___y_2449_ = v___x_2456_;
goto v___jp_2448_;
}
case 1:
{
lean_object* v_fvarId_2457_; lean_object* v___x_2458_; 
v_fvarId_2457_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_fvarId_2457_);
lean_dec_ref_known(v___x_2454_, 1);
lean_inc(v___x_2447_);
v___x_2458_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2458_, 0, v_fvarId_2457_);
lean_ctor_set(v___x_2458_, 1, v___x_2447_);
v___y_2449_ = v___x_2458_;
goto v___jp_2448_;
}
case 11:
{
lean_object* v_typeName_2459_; lean_object* v_idx_2460_; lean_object* v___x_2461_; 
v_typeName_2459_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_typeName_2459_);
v_idx_2460_ = lean_ctor_get(v___x_2454_, 1);
lean_inc(v_idx_2460_);
lean_dec_ref_known(v___x_2454_, 3);
lean_inc(v___x_2447_);
v___x_2461_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2461_, 0, v_typeName_2459_);
lean_ctor_set(v___x_2461_, 1, v_idx_2460_);
lean_ctor_set(v___x_2461_, 2, v___x_2447_);
v___y_2449_ = v___x_2461_;
goto v___jp_2448_;
}
case 7:
{
lean_object* v___x_2462_; 
lean_dec_ref_known(v___x_2454_, 3);
v___x_2462_ = lean_box(5);
v___y_2449_ = v___x_2462_;
goto v___jp_2448_;
}
case 4:
{
lean_object* v_declName_2463_; lean_object* v___x_2464_; 
v_declName_2463_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_declName_2463_);
lean_dec_ref_known(v___x_2454_, 2);
lean_inc(v___x_2447_);
v___x_2464_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2464_, 0, v_declName_2463_);
lean_ctor_set(v___x_2464_, 1, v___x_2447_);
v___y_2449_ = v___x_2464_;
goto v___jp_2448_;
}
default: 
{
lean_object* v___x_2465_; 
lean_dec_ref(v___x_2454_);
v___x_2465_ = lean_box(1);
v___y_2449_ = v___x_2465_;
goto v___jp_2448_;
}
}
v___jp_2448_:
{
lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2450_, 0, v___y_2449_);
lean_ctor_set(v___x_2450_, 1, v___x_2447_);
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 0, v___x_2450_);
v___x_2452_ = v___x_2445_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v___x_2450_);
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
else
{
lean_object* v_a_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2474_; 
v_a_2467_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2474_ == 0)
{
v___x_2469_ = v___x_2442_;
v_isShared_2470_ = v_isSharedCheck_2474_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_a_2467_);
lean_dec(v___x_2442_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2474_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v___x_2472_; 
if (v_isShared_2470_ == 0)
{
v___x_2472_ = v___x_2469_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v_a_2467_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed(lean_object* v_e_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_);
lean_dec(v_a_2479_);
lean_dec_ref(v_a_2478_);
lean_dec(v_a_2477_);
lean_dec_ref(v_a_2476_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(lean_object* v___x_2482_, lean_object* v_k_2483_, lean_object* v_range_2484_, lean_object* v_b_2485_, lean_object* v_i_2486_){
_start:
{
lean_object* v_stop_2487_; lean_object* v_step_2488_; uint8_t v___x_2489_; 
v_stop_2487_ = lean_ctor_get(v_range_2484_, 1);
v_step_2488_ = lean_ctor_get(v_range_2484_, 2);
v___x_2489_ = lean_nat_dec_lt(v_i_2486_, v_stop_2487_);
if (v___x_2489_ == 0)
{
lean_dec(v_i_2486_);
return v_b_2485_;
}
else
{
lean_object* v___x_2490_; lean_object* v_fst_2491_; lean_object* v_snd_2492_; lean_object* v_fst_2493_; lean_object* v_snd_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2514_; 
v___x_2490_ = lean_array_fget_borrowed(v___x_2482_, v_i_2486_);
v_fst_2491_ = lean_ctor_get(v___x_2490_, 0);
v_snd_2492_ = lean_ctor_get(v___x_2490_, 1);
v_fst_2493_ = lean_ctor_get(v_b_2485_, 0);
v_snd_2494_ = lean_ctor_get(v_b_2485_, 1);
v_isSharedCheck_2514_ = !lean_is_exclusive(v_b_2485_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2496_ = v_b_2485_;
v_isShared_2497_ = v_isSharedCheck_2514_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_snd_2494_);
lean_inc(v_fst_2493_);
lean_dec(v_b_2485_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2514_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
uint8_t v___x_2498_; 
v___x_2498_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2483_, v_fst_2491_);
if (v___x_2498_ == 0)
{
lean_object* v___x_2499_; lean_object* v_i_2500_; uint8_t v___x_2501_; 
lean_dec(v_fst_2493_);
v___x_2499_ = lean_unsigned_to_nat(1u);
v_i_2500_ = lean_nat_add(v_i_2486_, v___x_2499_);
v___x_2501_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2483_, v_fst_2491_);
if (v___x_2501_ == 0)
{
lean_object* v___x_2502_; lean_object* v___x_2504_; 
lean_inc(v_snd_2492_);
v___x_2502_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2492_, v_snd_2494_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 1, v___x_2502_);
lean_ctor_set(v___x_2496_, 0, v_i_2500_);
v___x_2504_ = v___x_2496_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v_i_2500_);
lean_ctor_set(v_reuseFailAlloc_2507_, 1, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
lean_object* v___x_2505_; 
v___x_2505_ = lean_nat_add(v_i_2486_, v_step_2488_);
lean_dec(v_i_2486_);
v_b_2485_ = v___x_2504_;
v_i_2486_ = v___x_2505_;
goto _start;
}
}
else
{
lean_object* v___x_2509_; 
lean_dec(v_i_2486_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 0, v_i_2500_);
v___x_2509_ = v___x_2496_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_i_2500_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v_snd_2494_);
v___x_2509_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
return v___x_2509_;
}
}
}
else
{
lean_object* v___x_2512_; 
lean_dec(v_i_2486_);
if (v_isShared_2497_ == 0)
{
v___x_2512_ = v___x_2496_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_fst_2493_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v_snd_2494_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(lean_object* v_cs_2515_, lean_object* v_init_2516_, lean_object* v_x_2517_){
_start:
{
if (!lean_is_scalar(v_x_2517_))
{
lean_object* v_k_2518_; lean_object* v_v_2519_; lean_object* v_l_2520_; lean_object* v_r_2521_; lean_object* v___x_2522_; lean_object* v_fst_2523_; lean_object* v_base_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v_fst_2529_; lean_object* v_snd_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2539_; 
v_k_2518_ = lean_ctor_get(v_x_2517_, 1);
lean_inc(v_k_2518_);
v_v_2519_ = lean_ctor_get(v_x_2517_, 2);
lean_inc(v_v_2519_);
v_l_2520_ = lean_ctor_get(v_x_2517_, 3);
lean_inc(v_l_2520_);
v_r_2521_ = lean_ctor_get(v_x_2517_, 4);
lean_inc(v_r_2521_);
lean_dec_ref_known(v_x_2517_, 5);
v___x_2522_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2515_, v_init_2516_, v_l_2520_);
v_fst_2523_ = lean_ctor_get(v___x_2522_, 0);
lean_inc_n(v_fst_2523_, 2);
v_base_2524_ = lean_ctor_get(v_cs_2515_, 0);
v___x_2525_ = lean_array_get_size(v_base_2524_);
v___x_2526_ = lean_unsigned_to_nat(1u);
v___x_2527_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2527_, 0, v_fst_2523_);
lean_ctor_set(v___x_2527_, 1, v___x_2525_);
lean_ctor_set(v___x_2527_, 2, v___x_2526_);
v___x_2528_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v_base_2524_, v_k_2518_, v___x_2527_, v___x_2522_, v_fst_2523_);
lean_dec_ref_known(v___x_2527_, 3);
lean_dec(v_k_2518_);
v_fst_2529_ = lean_ctor_get(v___x_2528_, 0);
v_snd_2530_ = lean_ctor_get(v___x_2528_, 1);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2532_ = v___x_2528_;
v_isShared_2533_ = v_isSharedCheck_2539_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_snd_2530_);
lean_inc(v_fst_2529_);
lean_dec(v___x_2528_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2539_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v___x_2534_; lean_object* v___x_2536_; 
v___x_2534_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_v_2519_, v_snd_2530_);
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 1, v___x_2534_);
v___x_2536_ = v___x_2532_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v_fst_2529_);
lean_ctor_set(v_reuseFailAlloc_2538_, 1, v___x_2534_);
v___x_2536_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
v_init_2516_ = v___x_2536_;
v_x_2517_ = v_r_2521_;
goto _start;
}
}
}
else
{
return v_init_2516_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(lean_object* v_init_2540_, lean_object* v_cs_2541_){
_start:
{
lean_object* v_base_2542_; lean_object* v_updates_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v_fst_2547_; lean_object* v_snd_2548_; lean_object* v___x_2549_; uint8_t v___x_2550_; 
v_base_2542_ = lean_ctor_get(v_cs_2541_, 0);
lean_inc_ref(v_base_2542_);
v_updates_2543_ = lean_ctor_get(v_cs_2541_, 1);
lean_inc(v_updates_2543_);
v___x_2544_ = lean_unsigned_to_nat(0u);
v___x_2545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2545_, 0, v___x_2544_);
lean_ctor_set(v___x_2545_, 1, v_init_2540_);
v___x_2546_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2541_, v___x_2545_, v_updates_2543_);
lean_dec_ref(v_cs_2541_);
v_fst_2547_ = lean_ctor_get(v___x_2546_, 0);
lean_inc(v_fst_2547_);
v_snd_2548_ = lean_ctor_get(v___x_2546_, 1);
lean_inc(v_snd_2548_);
lean_dec_ref(v___x_2546_);
v___x_2549_ = lean_array_get_size(v_base_2542_);
v___x_2550_ = lean_nat_dec_lt(v_fst_2547_, v___x_2549_);
if (v___x_2550_ == 0)
{
lean_dec(v_fst_2547_);
lean_dec_ref(v_base_2542_);
return v_snd_2548_;
}
else
{
size_t v___x_2551_; size_t v___x_2552_; lean_object* v___x_2553_; 
v___x_2551_ = lean_usize_of_nat(v_fst_2547_);
lean_dec(v_fst_2547_);
v___x_2552_ = lean_usize_of_nat(v___x_2549_);
v___x_2553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_base_2542_, v___x_2551_, v___x_2552_, v_snd_2548_);
lean_dec_ref(v_base_2542_);
return v___x_2553_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(lean_object* v_trie_2554_, lean_object* v_result_2555_){
_start:
{
lean_object* v___y_2557_; lean_object* v_val_2558_; lean_object* v___y_2571_; lean_object* v_val_2576_; 
if (lean_ptr_tag(v_trie_2554_) == 3)
{
lean_object* v_v_2579_; lean_object* v___x_2580_; 
v_v_2579_ = lean_ctor_get(v_trie_2554_, 2);
lean_inc(v_v_2579_);
lean_dec_ref_known(v_trie_2554_, 3);
v___x_2580_ = lean_array_push(v_result_2555_, v_v_2579_);
return v___x_2580_;
}
else
{
switch(lean_ptr_tag(v_trie_2554_))
{
case 2:
{
lean_object* v___x_2581_; 
lean_inc_ref(v_trie_2554_);
v___x_2581_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2554_);
v_val_2576_ = v___x_2581_;
goto v___jp_2575_;
}
case 3:
{
lean_object* v___x_2582_; 
lean_inc_ref(v_trie_2554_);
v___x_2582_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2554_);
v_val_2576_ = v___x_2582_;
goto v___jp_2575_;
}
default: 
{
lean_inc_ref(v_trie_2554_);
v_val_2576_ = v_trie_2554_;
goto v___jp_2575_;
}
}
}
v___jp_2556_:
{
switch(lean_ptr_tag(v_val_2558_))
{
case 0:
{
lean_object* v_child_2559_; 
v_child_2559_ = lean_ctor_get(v_val_2558_, 1);
lean_inc_ref(v_child_2559_);
lean_dec_ref_known(v_val_2558_, 2);
v_trie_2554_ = v_child_2559_;
v_result_2555_ = v___y_2557_;
goto _start;
}
case 1:
{
lean_object* v_children_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; uint8_t v___x_2564_; 
v_children_2561_ = lean_ctor_get(v_val_2558_, 1);
lean_inc_ref(v_children_2561_);
lean_dec_ref_known(v_val_2558_, 2);
v___x_2562_ = lean_unsigned_to_nat(0u);
v___x_2563_ = lean_array_get_size(v_children_2561_);
v___x_2564_ = lean_nat_dec_lt(v___x_2562_, v___x_2563_);
if (v___x_2564_ == 0)
{
lean_dec_ref(v_children_2561_);
return v___y_2557_;
}
else
{
size_t v___x_2565_; size_t v___x_2566_; lean_object* v___x_2567_; 
v___x_2565_ = ((size_t)0ULL);
v___x_2566_ = lean_usize_of_nat(v___x_2563_);
v___x_2567_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_children_2561_, v___x_2565_, v___x_2566_, v___y_2557_);
lean_dec_ref(v_children_2561_);
return v___x_2567_;
}
}
case 4:
{
lean_object* v_children_2568_; lean_object* v___x_2569_; 
v_children_2568_ = lean_ctor_get(v_val_2558_, 1);
lean_inc_ref(v_children_2568_);
lean_dec_ref_known(v_val_2558_, 2);
v___x_2569_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(v___y_2557_, v_children_2568_);
return v___x_2569_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2570_:
{
lean_object* v___x_2572_; 
v___x_2572_ = l_Array_append___redArg(v_result_2555_, v___y_2571_);
lean_dec_ref(v___y_2571_);
switch(lean_ptr_tag(v_trie_2554_))
{
case 2:
{
lean_object* v___x_2573_; 
v___x_2573_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2554_);
v___y_2557_ = v___x_2572_;
v_val_2558_ = v___x_2573_;
goto v___jp_2556_;
}
case 3:
{
lean_object* v___x_2574_; 
v___x_2574_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2554_);
v___y_2557_ = v___x_2572_;
v_val_2558_ = v___x_2574_;
goto v___jp_2556_;
}
default: 
{
v___y_2557_ = v___x_2572_;
v_val_2558_ = v_trie_2554_;
goto v___jp_2556_;
}
}
}
v___jp_2575_:
{
if (lean_ptr_tag(v_val_2576_) == 0)
{
lean_object* v___x_2577_; 
lean_dec_ref_known(v_val_2576_, 2);
v___x_2577_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_2571_ = v___x_2577_;
goto v___jp_2570_;
}
else
{
lean_object* v_vs_2578_; 
v_vs_2578_ = lean_ctor_get(v_val_2576_, 0);
lean_inc_ref(v_vs_2578_);
lean_dec_ref(v_val_2576_);
v___y_2571_ = v_vs_2578_;
goto v___jp_2570_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(lean_object* v_as_2583_, size_t v_i_2584_, size_t v_stop_2585_, lean_object* v_b_2586_){
_start:
{
uint8_t v___x_2587_; 
v___x_2587_ = lean_usize_dec_eq(v_i_2584_, v_stop_2585_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; lean_object* v_snd_2589_; lean_object* v___x_2590_; size_t v___x_2591_; size_t v___x_2592_; 
v___x_2588_ = lean_array_uget_borrowed(v_as_2583_, v_i_2584_);
v_snd_2589_ = lean_ctor_get(v___x_2588_, 1);
lean_inc(v_snd_2589_);
v___x_2590_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2589_, v_b_2586_);
v___x_2591_ = ((size_t)1ULL);
v___x_2592_ = lean_usize_add(v_i_2584_, v___x_2591_);
v_i_2584_ = v___x_2592_;
v_b_2586_ = v___x_2590_;
goto _start;
}
else
{
return v_b_2586_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg___boxed(lean_object* v_as_2594_, lean_object* v_i_2595_, lean_object* v_stop_2596_, lean_object* v_b_2597_){
_start:
{
size_t v_i_boxed_2598_; size_t v_stop_boxed_2599_; lean_object* v_res_2600_; 
v_i_boxed_2598_ = lean_unbox_usize(v_i_2595_);
lean_dec(v_i_2595_);
v_stop_boxed_2599_ = lean_unbox_usize(v_stop_2596_);
lean_dec(v_stop_2596_);
v_res_2600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2594_, v_i_boxed_2598_, v_stop_boxed_2599_, v_b_2597_);
lean_dec_ref(v_as_2594_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg___boxed(lean_object* v_cs_2601_, lean_object* v_init_2602_, lean_object* v_x_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2601_, v_init_2602_, v_x_2603_);
lean_dec_ref(v_cs_2601_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg___boxed(lean_object* v___x_2605_, lean_object* v_k_2606_, lean_object* v_range_2607_, lean_object* v_b_2608_, lean_object* v_i_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v___x_2605_, v_k_2606_, v_range_2607_, v_b_2608_, v_i_2609_);
lean_dec_ref(v_range_2607_);
lean_dec(v_k_2606_);
lean_dec_ref(v___x_2605_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go(lean_object* v_00_u03b1_2611_, lean_object* v_trie_2612_, lean_object* v_result_2613_){
_start:
{
lean_object* v___x_2614_; 
v___x_2614_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_trie_2612_, v_result_2613_);
return v___x_2614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(lean_object* v_00_u03b1_2615_, lean_object* v_as_2616_, size_t v_i_2617_, size_t v_stop_2618_, lean_object* v_b_2619_){
_start:
{
lean_object* v___x_2620_; 
v___x_2620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2616_, v_i_2617_, v_stop_2618_, v_b_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___boxed(lean_object* v_00_u03b1_2621_, lean_object* v_as_2622_, lean_object* v_i_2623_, lean_object* v_stop_2624_, lean_object* v_b_2625_){
_start:
{
size_t v_i_boxed_2626_; size_t v_stop_boxed_2627_; lean_object* v_res_2628_; 
v_i_boxed_2626_ = lean_unbox_usize(v_i_2623_);
lean_dec(v_i_2623_);
v_stop_boxed_2627_ = lean_unbox_usize(v_stop_2624_);
lean_dec(v_stop_2624_);
v_res_2628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(v_00_u03b1_2621_, v_as_2622_, v_i_boxed_2626_, v_stop_boxed_2627_, v_b_2625_);
lean_dec_ref(v_as_2622_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1(lean_object* v_00_u03b1_2629_, lean_object* v_init_2630_, lean_object* v_cs_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1___redArg(v_init_2630_, v_cs_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(lean_object* v_00_u03b1_2633_, lean_object* v___x_2634_, lean_object* v_k_2635_, lean_object* v_range_2636_, lean_object* v_b_2637_, lean_object* v_i_2638_, lean_object* v_hs_2639_, lean_object* v_hl_2640_){
_start:
{
lean_object* v___x_2641_; 
v___x_2641_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___redArg(v___x_2634_, v_k_2635_, v_range_2636_, v_b_2637_, v_i_2638_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2642_, lean_object* v___x_2643_, lean_object* v_k_2644_, lean_object* v_range_2645_, lean_object* v_b_2646_, lean_object* v_i_2647_, lean_object* v_hs_2648_, lean_object* v_hl_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__1(v_00_u03b1_2642_, v___x_2643_, v_k_2644_, v_range_2645_, v_b_2646_, v_i_2647_, v_hs_2648_, v_hl_2649_);
lean_dec_ref(v_range_2645_);
lean_dec(v_k_2644_);
lean_dec_ref(v___x_2643_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(lean_object* v_00_u03b1_2651_, lean_object* v_cs_2652_, lean_object* v_init_2653_, lean_object* v_x_2654_){
_start:
{
lean_object* v___x_2655_; 
v___x_2655_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___redArg(v_cs_2652_, v_init_2653_, v_x_2654_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2656_, lean_object* v_cs_2657_, lean_object* v_init_2658_, lean_object* v_x_2659_){
_start:
{
lean_object* v_res_2660_; 
v_res_2660_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__1_spec__2(v_00_u03b1_2656_, v_cs_2657_, v_init_2658_, v_x_2659_);
lean_dec_ref(v_cs_2657_);
return v_res_2660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(lean_object* v_d_2661_, lean_object* v_k_2662_, lean_object* v_result_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2661_, v_k_2662_);
if (!lean_is_scalar(v___x_2664_))
{
lean_object* v_val_2665_; lean_object* v___x_2666_; 
v_val_2665_ = lean_ctor_get(v___x_2664_, 0);
lean_inc(v_val_2665_);
lean_dec_ref_known(v___x_2664_, 1);
v___x_2666_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_val_2665_, v_result_2663_);
return v___x_2666_;
}
else
{
return v_result_2663_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg___boxed(lean_object* v_d_2667_, lean_object* v_k_2668_, lean_object* v_result_2669_){
_start:
{
lean_object* v_res_2670_; 
v_res_2670_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2667_, v_k_2668_, v_result_2669_);
lean_dec(v_k_2668_);
lean_dec_ref(v_d_2667_);
return v_res_2670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(lean_object* v_00_u03b1_2671_, lean_object* v_d_2672_, lean_object* v_k_2673_, lean_object* v_result_2674_){
_start:
{
lean_object* v___x_2675_; 
v___x_2675_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2672_, v_k_2673_, v_result_2674_);
return v___x_2675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___boxed(lean_object* v_00_u03b1_2676_, lean_object* v_d_2677_, lean_object* v_k_2678_, lean_object* v_result_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(v_00_u03b1_2676_, v_d_2677_, v_k_2678_, v_result_2679_);
lean_dec(v_k_2678_);
lean_dec_ref(v_d_2677_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(lean_object* v_e_2681_, lean_object* v_result_2682_, lean_object* v_d_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_){
_start:
{
lean_object* v___x_2689_; 
v___x_2689_ = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2681_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_);
if (lean_ptr_tag(v___x_2689_) == 0)
{
lean_object* v_a_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2707_; 
v_a_2690_ = lean_ctor_get(v___x_2689_, 0);
v_isSharedCheck_2707_ = !lean_is_exclusive(v___x_2689_);
if (v_isSharedCheck_2707_ == 0)
{
v___x_2692_ = v___x_2689_;
v_isShared_2693_ = v_isSharedCheck_2707_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_a_2690_);
lean_dec(v___x_2689_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2707_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v_fst_2694_; lean_object* v_snd_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2706_; 
v_fst_2694_ = lean_ctor_get(v_a_2690_, 0);
v_snd_2695_ = lean_ctor_get(v_a_2690_, 1);
v_isSharedCheck_2706_ = !lean_is_exclusive(v_a_2690_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2697_ = v_a_2690_;
v_isShared_2698_ = v_isSharedCheck_2706_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_snd_2695_);
lean_inc(v_fst_2694_);
lean_dec(v_a_2690_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2706_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v___x_2699_; lean_object* v___x_2701_; 
v___x_2699_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2683_, v_fst_2694_, v_result_2682_);
lean_dec(v_fst_2694_);
if (v_isShared_2698_ == 0)
{
lean_ctor_set(v___x_2697_, 0, v___x_2699_);
v___x_2701_ = v___x_2697_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2705_; 
v_reuseFailAlloc_2705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v___x_2699_);
lean_ctor_set(v_reuseFailAlloc_2705_, 1, v_snd_2695_);
v___x_2701_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
lean_object* v___x_2703_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 0, v___x_2701_);
v___x_2703_ = v___x_2692_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v___x_2701_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
}
}
}
else
{
lean_object* v_a_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2715_; 
lean_dec_ref(v_result_2682_);
v_a_2708_ = lean_ctor_get(v___x_2689_, 0);
v_isSharedCheck_2715_ = !lean_is_exclusive(v___x_2689_);
if (v_isSharedCheck_2715_ == 0)
{
v___x_2710_ = v___x_2689_;
v_isShared_2711_ = v_isSharedCheck_2715_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_a_2708_);
lean_dec(v___x_2689_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2715_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___x_2713_; 
if (v_isShared_2711_ == 0)
{
v___x_2713_ = v___x_2710_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v_a_2708_);
v___x_2713_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
return v___x_2713_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0___boxed(lean_object* v_e_2716_, lean_object* v_result_2717_, lean_object* v_d_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_){
_start:
{
lean_object* v_res_2724_; 
v_res_2724_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2716_, v_result_2717_, v_d_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_);
lean_dec(v___y_2722_);
lean_dec_ref(v___y_2721_);
lean_dec(v___y_2720_);
lean_dec_ref(v___y_2719_);
lean_dec_ref(v_d_2718_);
return v_res_2724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(lean_object* v_d_2725_, lean_object* v_e_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_){
_start:
{
lean_object* v___y_2733_; lean_object* v___x_2750_; uint8_t v_transparency_2751_; lean_object* v_result_2752_; uint8_t v___x_2753_; uint8_t v___x_2754_; 
v___x_2750_ = l_Lean_Meta_Context_config(v_a_2727_);
v_transparency_2751_ = lean_ctor_get_uint8(v___x_2750_, 9);
lean_dec_ref(v___x_2750_);
v_result_2752_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_2725_);
v___x_2753_ = 2;
v___x_2754_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2751_, v___x_2753_);
if (v___x_2754_ == 0)
{
lean_object* v_keyedConfig_2755_; uint8_t v_trackZetaDelta_2756_; lean_object* v_zetaDeltaSet_2757_; lean_object* v_lctx_2758_; lean_object* v_localInstances_2759_; lean_object* v_defEqCtx_x3f_2760_; lean_object* v_synthPendingDepth_2761_; lean_object* v_customCanUnfoldPredicate_x3f_2762_; uint8_t v_univApprox_2763_; uint8_t v_inTypeClassResolution_2764_; uint8_t v_cacheInferType_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; 
v_keyedConfig_2755_ = lean_ctor_get(v_a_2727_, 0);
v_trackZetaDelta_2756_ = lean_ctor_get_uint8(v_a_2727_, sizeof(void*)*7);
v_zetaDeltaSet_2757_ = lean_ctor_get(v_a_2727_, 1);
v_lctx_2758_ = lean_ctor_get(v_a_2727_, 2);
v_localInstances_2759_ = lean_ctor_get(v_a_2727_, 3);
v_defEqCtx_x3f_2760_ = lean_ctor_get(v_a_2727_, 4);
v_synthPendingDepth_2761_ = lean_ctor_get(v_a_2727_, 5);
v_customCanUnfoldPredicate_x3f_2762_ = lean_ctor_get(v_a_2727_, 6);
v_univApprox_2763_ = lean_ctor_get_uint8(v_a_2727_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2764_ = lean_ctor_get_uint8(v_a_2727_, sizeof(void*)*7 + 2);
v_cacheInferType_2765_ = lean_ctor_get_uint8(v_a_2727_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2755_);
v___x_2766_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2753_, v_keyedConfig_2755_);
lean_inc(v_customCanUnfoldPredicate_x3f_2762_);
lean_inc(v_synthPendingDepth_2761_);
lean_inc(v_defEqCtx_x3f_2760_);
lean_inc_ref(v_localInstances_2759_);
lean_inc_ref(v_lctx_2758_);
lean_inc(v_zetaDeltaSet_2757_);
v___x_2767_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
lean_ctor_set(v___x_2767_, 1, v_zetaDeltaSet_2757_);
lean_ctor_set(v___x_2767_, 2, v_lctx_2758_);
lean_ctor_set(v___x_2767_, 3, v_localInstances_2759_);
lean_ctor_set(v___x_2767_, 4, v_defEqCtx_x3f_2760_);
lean_ctor_set(v___x_2767_, 5, v_synthPendingDepth_2761_);
lean_ctor_set(v___x_2767_, 6, v_customCanUnfoldPredicate_x3f_2762_);
lean_ctor_set_uint8(v___x_2767_, sizeof(void*)*7, v_trackZetaDelta_2756_);
lean_ctor_set_uint8(v___x_2767_, sizeof(void*)*7 + 1, v_univApprox_2763_);
lean_ctor_set_uint8(v___x_2767_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2764_);
lean_ctor_set_uint8(v___x_2767_, sizeof(void*)*7 + 3, v_cacheInferType_2765_);
v___x_2768_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2726_, v_result_2752_, v_d_2725_, v___x_2767_, v_a_2728_, v_a_2729_, v_a_2730_);
lean_dec_ref_known(v___x_2767_, 7);
v___y_2733_ = v___x_2768_;
goto v___jp_2732_;
}
else
{
lean_object* v___x_2769_; 
v___x_2769_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2726_, v_result_2752_, v_d_2725_, v_a_2727_, v_a_2728_, v_a_2729_, v_a_2730_);
v___y_2733_ = v___x_2769_;
goto v___jp_2732_;
}
v___jp_2732_:
{
if (lean_ptr_tag(v___y_2733_) == 0)
{
lean_object* v_a_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2741_; 
v_a_2734_ = lean_ctor_get(v___y_2733_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___y_2733_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2736_ = v___y_2733_;
v_isShared_2737_ = v_isSharedCheck_2741_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_a_2734_);
lean_dec(v___y_2733_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2741_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
lean_object* v___x_2739_; 
if (v_isShared_2737_ == 0)
{
v___x_2739_ = v___x_2736_;
goto v_reusejp_2738_;
}
else
{
lean_object* v_reuseFailAlloc_2740_; 
v_reuseFailAlloc_2740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2740_, 0, v_a_2734_);
v___x_2739_ = v_reuseFailAlloc_2740_;
goto v_reusejp_2738_;
}
v_reusejp_2738_:
{
return v___x_2739_;
}
}
}
else
{
lean_object* v_a_2742_; lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2749_; 
v_a_2742_ = lean_ctor_get(v___y_2733_, 0);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___y_2733_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2744_ = v___y_2733_;
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
else
{
lean_inc(v_a_2742_);
lean_dec(v___y_2733_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___boxed(lean_object* v_d_2770_, lean_object* v_e_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_2770_, v_e_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
lean_dec_ref(v_d_2770_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal(lean_object* v_00_u03b1_2778_, lean_object* v_d_2779_, lean_object* v_e_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_2779_, v_e_2780_, v_a_2781_, v_a_2782_, v_a_2783_, v_a_2784_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___boxed(lean_object* v_00_u03b1_2787_, lean_object* v_d_2788_, lean_object* v_e_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_){
_start:
{
lean_object* v_res_2795_; 
v_res_2795_ = l_Lean_Meta_DiscrTree_getMatchLiberal(v_00_u03b1_2787_, v_d_2788_, v_e_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_);
lean_dec(v_a_2793_);
lean_dec_ref(v_a_2792_);
lean_dec(v_a_2791_);
lean_dec_ref(v_a_2790_);
lean_dec_ref(v_d_2788_);
return v_res_2795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(lean_object* v_skip_2796_, lean_object* v_todo_2797_, lean_object* v_ks_2798_, lean_object* v_i_2799_, lean_object* v_v_2800_, lean_object* v_result_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v___x_2807_; uint8_t v___x_2808_; 
v___x_2807_ = lean_array_get_size(v_ks_2798_);
v___x_2808_ = lean_nat_dec_lt(v_i_2799_, v___x_2807_);
if (v___x_2808_ == 0)
{
lean_object* v___x_2809_; uint8_t v___x_2810_; 
lean_dec(v_i_2799_);
v___x_2809_ = lean_unsigned_to_nat(0u);
v___x_2810_ = lean_nat_dec_eq(v_skip_2796_, v___x_2809_);
lean_dec(v_skip_2796_);
if (v___x_2810_ == 0)
{
lean_object* v___x_2811_; 
lean_dec(v_v_2800_);
lean_dec_ref(v_todo_2797_);
v___x_2811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2811_, 0, v_result_2801_);
return v___x_2811_;
}
else
{
lean_object* v___x_2812_; uint8_t v___x_2813_; 
v___x_2812_ = lean_array_get_size(v_todo_2797_);
lean_dec_ref(v_todo_2797_);
v___x_2813_ = lean_nat_dec_eq(v___x_2812_, v___x_2809_);
if (v___x_2813_ == 0)
{
lean_object* v___x_2814_; 
lean_dec(v_v_2800_);
v___x_2814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2814_, 0, v_result_2801_);
return v___x_2814_;
}
else
{
lean_object* v___x_2815_; lean_object* v___x_2816_; 
v___x_2815_ = lean_array_push(v_result_2801_, v_v_2800_);
v___x_2816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2816_, 0, v___x_2815_);
return v___x_2816_;
}
}
}
else
{
lean_object* v_key_2817_; lean_object* v_zero_2818_; uint8_t v_isZero_2819_; 
v_key_2817_ = lean_array_fget_borrowed(v_ks_2798_, v_i_2799_);
v_zero_2818_ = lean_unsigned_to_nat(0u);
v_isZero_2819_ = lean_nat_dec_eq(v_skip_2796_, v_zero_2818_);
if (v_isZero_2819_ == 1)
{
lean_object* v___x_2820_; uint8_t v___x_2821_; 
lean_dec(v_skip_2796_);
v___x_2820_ = lean_array_get_size(v_todo_2797_);
v___x_2821_ = lean_nat_dec_eq(v___x_2820_, v_zero_2818_);
if (v___x_2821_ == 0)
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v_e_2825_; lean_object* v_todo_2826_; lean_object* v___x_2827_; 
v___x_2822_ = l_Lean_instInhabitedExpr;
v___x_2823_ = lean_unsigned_to_nat(1u);
v___x_2824_ = lean_nat_sub(v___x_2820_, v___x_2823_);
v_e_2825_ = lean_array_get(v___x_2822_, v_todo_2797_, v___x_2824_);
lean_dec(v___x_2824_);
v_todo_2826_ = lean_array_pop(v_todo_2797_);
v___x_2827_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_2825_, v___x_2821_, v___x_2821_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_);
if (lean_ptr_tag(v___x_2827_) == 0)
{
lean_object* v_a_2828_; lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2855_; 
v_a_2828_ = lean_ctor_get(v___x_2827_, 0);
v_isSharedCheck_2855_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2855_ == 0)
{
v___x_2830_ = v___x_2827_;
v_isShared_2831_ = v_isSharedCheck_2855_;
goto v_resetjp_2829_;
}
else
{
lean_inc(v_a_2828_);
lean_dec(v___x_2827_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2855_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
lean_object* v_fst_2832_; lean_object* v_snd_2833_; lean_object* v_result_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; 
v_fst_2832_ = lean_ctor_get(v_a_2828_, 0);
lean_inc(v_fst_2832_);
v_snd_2833_ = lean_ctor_get(v_a_2828_, 1);
lean_inc(v_snd_2833_);
lean_dec(v_a_2828_);
if (lean_obj_tag(v_fst_2832_) == 0)
{
lean_object* v___x_2847_; lean_object* v___x_2848_; 
lean_dec(v_snd_2833_);
lean_del_object(v___x_2830_);
v___x_2847_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2817_);
v___x_2848_ = lean_nat_add(v_i_2799_, v___x_2823_);
lean_dec(v_i_2799_);
v_skip_2796_ = v___x_2847_;
v_todo_2797_ = v_todo_2826_;
v_i_2799_ = v___x_2848_;
goto _start;
}
else
{
lean_object* v___x_2850_; uint8_t v___x_2851_; 
v___x_2850_ = lean_box(0);
v___x_2851_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2817_, v___x_2850_);
if (v___x_2851_ == 0)
{
v_result_2835_ = v_result_2801_;
v___y_2836_ = v_a_2802_;
v___y_2837_ = v_a_2803_;
v___y_2838_ = v_a_2804_;
v___y_2839_ = v_a_2805_;
goto v___jp_2834_;
}
else
{
lean_object* v___x_2852_; lean_object* v___x_2853_; 
v___x_2852_ = lean_nat_add(v_i_2799_, v___x_2823_);
lean_inc(v_v_2800_);
lean_inc_ref(v_todo_2826_);
v___x_2853_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_zero_2818_, v_todo_2826_, v_ks_2798_, v___x_2852_, v_v_2800_, v_result_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_);
if (lean_ptr_tag(v___x_2853_) == 0)
{
lean_object* v_a_2854_; 
v_a_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc(v_a_2854_);
lean_dec_ref_known(v___x_2853_, 1);
v_result_2835_ = v_a_2854_;
v___y_2836_ = v_a_2802_;
v___y_2837_ = v_a_2803_;
v___y_2838_ = v_a_2804_;
v___y_2839_ = v_a_2805_;
goto v___jp_2834_;
}
else
{
lean_dec(v_snd_2833_);
lean_dec(v_fst_2832_);
lean_del_object(v___x_2830_);
lean_dec_ref(v_todo_2826_);
lean_dec(v_v_2800_);
lean_dec(v_i_2799_);
return v___x_2853_;
}
}
}
v___jp_2834_:
{
uint8_t v___x_2840_; 
v___x_2840_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2817_, v_fst_2832_);
lean_dec(v_fst_2832_);
if (v___x_2840_ == 0)
{
lean_object* v___x_2842_; 
lean_dec(v_snd_2833_);
lean_dec_ref(v_todo_2826_);
lean_dec(v_v_2800_);
lean_dec(v_i_2799_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 0, v_result_2835_);
v___x_2842_ = v___x_2830_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v_result_2835_);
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
lean_object* v___x_2844_; lean_object* v___x_2845_; 
lean_del_object(v___x_2830_);
v___x_2844_ = l_Array_append___redArg(v_todo_2826_, v_snd_2833_);
lean_dec(v_snd_2833_);
v___x_2845_ = lean_nat_add(v_i_2799_, v___x_2823_);
lean_dec(v_i_2799_);
v_skip_2796_ = v_zero_2818_;
v_todo_2797_ = v___x_2844_;
v_i_2799_ = v___x_2845_;
v_result_2801_ = v_result_2835_;
v_a_2802_ = v___y_2836_;
v_a_2803_ = v___y_2837_;
v_a_2804_ = v___y_2838_;
v_a_2805_ = v___y_2839_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2856_; lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2863_; 
lean_dec_ref(v_todo_2826_);
lean_dec_ref(v_result_2801_);
lean_dec(v_v_2800_);
lean_dec(v_i_2799_);
v_a_2856_ = lean_ctor_get(v___x_2827_, 0);
v_isSharedCheck_2863_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2863_ == 0)
{
v___x_2858_ = v___x_2827_;
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
else
{
lean_inc(v_a_2856_);
lean_dec(v___x_2827_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
lean_object* v___x_2861_; 
if (v_isShared_2859_ == 0)
{
v___x_2861_ = v___x_2858_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_a_2856_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
return v___x_2861_;
}
}
}
}
else
{
lean_object* v___x_2864_; 
lean_dec(v_v_2800_);
lean_dec(v_i_2799_);
lean_dec_ref(v_todo_2797_);
v___x_2864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2864_, 0, v_result_2801_);
return v___x_2864_;
}
}
else
{
lean_object* v_one_2865_; lean_object* v_n_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; 
v_one_2865_ = lean_unsigned_to_nat(1u);
v_n_2866_ = lean_nat_sub(v_skip_2796_, v_one_2865_);
lean_dec(v_skip_2796_);
v___x_2867_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2817_);
v___x_2868_ = lean_nat_add(v_n_2866_, v___x_2867_);
lean_dec(v___x_2867_);
lean_dec(v_n_2866_);
v___x_2869_ = lean_nat_add(v_i_2799_, v_one_2865_);
lean_dec(v_i_2799_);
v_skip_2796_ = v___x_2868_;
v_i_2799_ = v___x_2869_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg___boxed(lean_object* v_skip_2871_, lean_object* v_todo_2872_, lean_object* v_ks_2873_, lean_object* v_i_2874_, lean_object* v_v_2875_, lean_object* v_result_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_){
_start:
{
lean_object* v_res_2882_; 
v_res_2882_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2871_, v_todo_2872_, v_ks_2873_, v_i_2874_, v_v_2875_, v_result_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_);
lean_dec(v_a_2880_);
lean_dec_ref(v_a_2879_);
lean_dec(v_a_2878_);
lean_dec_ref(v_a_2877_);
lean_dec_ref(v_ks_2873_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(lean_object* v_00_u03b1_2883_, lean_object* v_skip_2884_, lean_object* v_todo_2885_, lean_object* v_ks_2886_, lean_object* v_i_2887_, lean_object* v_v_2888_, lean_object* v_result_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_){
_start:
{
lean_object* v___x_2895_; 
v___x_2895_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2884_, v_todo_2885_, v_ks_2886_, v_i_2887_, v_v_2888_, v_result_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_);
return v___x_2895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___boxed(lean_object* v_00_u03b1_2896_, lean_object* v_skip_2897_, lean_object* v_todo_2898_, lean_object* v_ks_2899_, lean_object* v_i_2900_, lean_object* v_v_2901_, lean_object* v_result_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v_res_2908_; 
v_res_2908_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(v_00_u03b1_2896_, v_skip_2897_, v_todo_2898_, v_ks_2899_, v_i_2900_, v_v_2901_, v_result_2902_, v_a_2903_, v_a_2904_, v_a_2905_, v_a_2906_);
lean_dec(v_a_2906_);
lean_dec_ref(v_a_2905_);
lean_dec(v_a_2904_);
lean_dec_ref(v_a_2903_);
lean_dec_ref(v_ks_2899_);
return v_res_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(lean_object* v_todo_2909_, lean_object* v_as_2910_, size_t v_i_2911_, size_t v_stop_2912_, lean_object* v_b_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_){
_start:
{
uint8_t v___x_2919_; 
v___x_2919_ = lean_usize_dec_eq(v_i_2911_, v_stop_2912_);
if (v___x_2919_ == 0)
{
lean_object* v___x_2920_; lean_object* v_fst_2921_; lean_object* v_snd_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2920_ = lean_array_uget_borrowed(v_as_2910_, v_i_2911_);
v_fst_2921_ = lean_ctor_get(v___x_2920_, 0);
v_snd_2922_ = lean_ctor_get(v___x_2920_, 1);
v___x_2923_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2921_);
lean_inc(v_snd_2922_);
lean_inc_ref(v_todo_2909_);
v___x_2924_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2923_, v_todo_2909_, v_snd_2922_, v_b_2913_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
if (lean_ptr_tag(v___x_2924_) == 0)
{
lean_object* v_a_2925_; size_t v___x_2926_; size_t v___x_2927_; lean_object* v___x_2928_; 
v_a_2925_ = lean_ctor_get(v___x_2924_, 0);
lean_inc(v_a_2925_);
lean_dec_ref_known(v___x_2924_, 1);
v___x_2926_ = ((size_t)1ULL);
v___x_2927_ = lean_usize_add(v_i_2911_, v___x_2926_);
v___x_2928_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_2909_, v_as_2910_, v___x_2927_, v_stop_2912_, v_a_2925_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
return v___x_2928_;
}
else
{
lean_dec_ref(v_todo_2909_);
return v___x_2924_;
}
}
else
{
lean_object* v___x_2929_; 
lean_dec_ref(v_todo_2909_);
v___x_2929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2929_, 0, v_b_2913_);
return v___x_2929_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(lean_object* v___x_2930_, lean_object* v_k_2931_, lean_object* v_todo_2932_, lean_object* v_range_2933_, lean_object* v_b_2934_, lean_object* v_i_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v_stop_2941_; lean_object* v_step_2942_; uint8_t v___x_2943_; 
v_stop_2941_ = lean_ctor_get(v_range_2933_, 1);
v_step_2942_ = lean_ctor_get(v_range_2933_, 2);
v___x_2943_ = lean_nat_dec_lt(v_i_2935_, v_stop_2941_);
if (v___x_2943_ == 0)
{
lean_object* v___x_2944_; 
lean_dec(v_i_2935_);
lean_dec_ref(v_todo_2932_);
v___x_2944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2944_, 0, v_b_2934_);
return v___x_2944_;
}
else
{
lean_object* v___x_2945_; lean_object* v_fst_2946_; lean_object* v_snd_2947_; lean_object* v_fst_2948_; lean_object* v_snd_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2981_; 
v___x_2945_ = lean_array_fget_borrowed(v___x_2930_, v_i_2935_);
v_fst_2946_ = lean_ctor_get(v___x_2945_, 0);
v_snd_2947_ = lean_ctor_get(v___x_2945_, 1);
v_fst_2948_ = lean_ctor_get(v_b_2934_, 0);
v_snd_2949_ = lean_ctor_get(v_b_2934_, 1);
v_isSharedCheck_2981_ = !lean_is_exclusive(v_b_2934_);
if (v_isSharedCheck_2981_ == 0)
{
v___x_2951_ = v_b_2934_;
v_isShared_2952_ = v_isSharedCheck_2981_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_snd_2949_);
lean_inc(v_fst_2948_);
lean_dec(v_b_2934_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2981_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
uint8_t v___x_2953_; 
v___x_2953_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2931_, v_fst_2946_);
if (v___x_2953_ == 0)
{
lean_object* v___x_2954_; lean_object* v_i_2955_; uint8_t v___x_2956_; 
lean_dec(v_fst_2948_);
v___x_2954_ = lean_unsigned_to_nat(1u);
v_i_2955_ = lean_nat_add(v_i_2935_, v___x_2954_);
v___x_2956_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2931_, v_fst_2946_);
if (v___x_2956_ == 0)
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2957_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2946_);
lean_inc(v_snd_2947_);
lean_inc_ref(v_todo_2932_);
v___x_2958_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2957_, v_todo_2932_, v_snd_2947_, v_snd_2949_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
if (lean_ptr_tag(v___x_2958_) == 0)
{
lean_object* v_a_2959_; lean_object* v___x_2961_; 
v_a_2959_ = lean_ctor_get(v___x_2958_, 0);
lean_inc(v_a_2959_);
lean_dec_ref_known(v___x_2958_, 1);
if (v_isShared_2952_ == 0)
{
lean_ctor_set(v___x_2951_, 1, v_a_2959_);
lean_ctor_set(v___x_2951_, 0, v_i_2955_);
v___x_2961_ = v___x_2951_;
goto v_reusejp_2960_;
}
else
{
lean_object* v_reuseFailAlloc_2964_; 
v_reuseFailAlloc_2964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2964_, 0, v_i_2955_);
lean_ctor_set(v_reuseFailAlloc_2964_, 1, v_a_2959_);
v___x_2961_ = v_reuseFailAlloc_2964_;
goto v_reusejp_2960_;
}
v_reusejp_2960_:
{
lean_object* v___x_2962_; 
v___x_2962_ = lean_nat_add(v_i_2935_, v_step_2942_);
lean_dec(v_i_2935_);
v_b_2934_ = v___x_2961_;
v_i_2935_ = v___x_2962_;
goto _start;
}
}
else
{
lean_object* v_a_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2972_; 
lean_dec(v_i_2955_);
lean_del_object(v___x_2951_);
lean_dec(v_i_2935_);
lean_dec_ref(v_todo_2932_);
v_a_2965_ = lean_ctor_get(v___x_2958_, 0);
v_isSharedCheck_2972_ = !lean_is_exclusive(v___x_2958_);
if (v_isSharedCheck_2972_ == 0)
{
v___x_2967_ = v___x_2958_;
v_isShared_2968_ = v_isSharedCheck_2972_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_a_2965_);
lean_dec(v___x_2958_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2972_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2970_; 
if (v_isShared_2968_ == 0)
{
v___x_2970_ = v___x_2967_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_a_2965_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
}
}
else
{
lean_object* v___x_2974_; 
lean_dec(v_i_2935_);
lean_dec_ref(v_todo_2932_);
if (v_isShared_2952_ == 0)
{
lean_ctor_set(v___x_2951_, 0, v_i_2955_);
v___x_2974_ = v___x_2951_;
goto v_reusejp_2973_;
}
else
{
lean_object* v_reuseFailAlloc_2976_; 
v_reuseFailAlloc_2976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2976_, 0, v_i_2955_);
lean_ctor_set(v_reuseFailAlloc_2976_, 1, v_snd_2949_);
v___x_2974_ = v_reuseFailAlloc_2976_;
goto v_reusejp_2973_;
}
v_reusejp_2973_:
{
lean_object* v___x_2975_; 
v___x_2975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2975_, 0, v___x_2974_);
return v___x_2975_;
}
}
}
else
{
lean_object* v___x_2978_; 
lean_dec(v_i_2935_);
lean_dec_ref(v_todo_2932_);
if (v_isShared_2952_ == 0)
{
v___x_2978_ = v___x_2951_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_fst_2948_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v_snd_2949_);
v___x_2978_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
lean_object* v___x_2979_; 
v___x_2979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2979_, 0, v___x_2978_);
return v___x_2979_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object* v___x_2982_, lean_object* v_k_2983_, lean_object* v_todo_2984_, lean_object* v_range_2985_, lean_object* v_b_2986_, lean_object* v_i_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
lean_object* v_stop_2993_; lean_object* v_step_2994_; uint8_t v___x_2995_; 
v_stop_2993_ = lean_ctor_get(v_range_2985_, 1);
v_step_2994_ = lean_ctor_get(v_range_2985_, 2);
v___x_2995_ = lean_nat_dec_lt(v_i_2987_, v_stop_2993_);
if (v___x_2995_ == 0)
{
lean_object* v___x_2996_; 
lean_dec_ref(v_todo_2984_);
v___x_2996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2996_, 0, v_b_2986_);
return v___x_2996_;
}
else
{
lean_object* v___x_2997_; lean_object* v_fst_2998_; lean_object* v_snd_2999_; lean_object* v_fst_3000_; lean_object* v_snd_3001_; lean_object* v___x_3003_; uint8_t v_isShared_3004_; uint8_t v_isSharedCheck_3033_; 
v___x_2997_ = lean_array_fget_borrowed(v___x_2982_, v_i_2987_);
v_fst_2998_ = lean_ctor_get(v___x_2997_, 0);
v_snd_2999_ = lean_ctor_get(v___x_2997_, 1);
v_fst_3000_ = lean_ctor_get(v_b_2986_, 0);
v_snd_3001_ = lean_ctor_get(v_b_2986_, 1);
v_isSharedCheck_3033_ = !lean_is_exclusive(v_b_2986_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_3003_ = v_b_2986_;
v_isShared_3004_ = v_isSharedCheck_3033_;
goto v_resetjp_3002_;
}
else
{
lean_inc(v_snd_3001_);
lean_inc(v_fst_3000_);
lean_dec(v_b_2986_);
v___x_3003_ = lean_box(0);
v_isShared_3004_ = v_isSharedCheck_3033_;
goto v_resetjp_3002_;
}
v_resetjp_3002_:
{
uint8_t v___x_3005_; 
v___x_3005_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_2983_, v_fst_2998_);
if (v___x_3005_ == 0)
{
lean_object* v___x_3006_; lean_object* v_i_3007_; uint8_t v___x_3008_; 
lean_dec(v_fst_3000_);
v___x_3006_ = lean_unsigned_to_nat(1u);
v_i_3007_ = lean_nat_add(v_i_2987_, v___x_3006_);
v___x_3008_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_2983_, v_fst_2998_);
if (v___x_3008_ == 0)
{
lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___x_3009_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2998_);
lean_inc(v_snd_2999_);
lean_inc_ref(v_todo_2984_);
v___x_3010_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3009_, v_todo_2984_, v_snd_2999_, v_snd_3001_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
if (lean_ptr_tag(v___x_3010_) == 0)
{
lean_object* v_a_3011_; lean_object* v___x_3013_; 
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
lean_inc(v_a_3011_);
lean_dec_ref_known(v___x_3010_, 1);
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 1, v_a_3011_);
lean_ctor_set(v___x_3003_, 0, v_i_3007_);
v___x_3013_ = v___x_3003_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v_i_3007_);
lean_ctor_set(v_reuseFailAlloc_3016_, 1, v_a_3011_);
v___x_3013_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; 
v___x_3014_ = lean_nat_add(v_i_2987_, v_step_2994_);
v___x_3015_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_2982_, v_k_2983_, v_todo_2984_, v_range_2985_, v___x_3013_, v___x_3014_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
return v___x_3015_;
}
}
else
{
lean_object* v_a_3017_; lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3024_; 
lean_dec(v_i_3007_);
lean_del_object(v___x_3003_);
lean_dec_ref(v_todo_2984_);
v_a_3017_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3024_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3024_ == 0)
{
v___x_3019_ = v___x_3010_;
v_isShared_3020_ = v_isSharedCheck_3024_;
goto v_resetjp_3018_;
}
else
{
lean_inc(v_a_3017_);
lean_dec(v___x_3010_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3024_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v___x_3022_; 
if (v_isShared_3020_ == 0)
{
v___x_3022_ = v___x_3019_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v_a_3017_);
v___x_3022_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
return v___x_3022_;
}
}
}
}
else
{
lean_object* v___x_3026_; 
lean_dec_ref(v_todo_2984_);
if (v_isShared_3004_ == 0)
{
lean_ctor_set(v___x_3003_, 0, v_i_3007_);
v___x_3026_ = v___x_3003_;
goto v_reusejp_3025_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v_i_3007_);
lean_ctor_set(v_reuseFailAlloc_3028_, 1, v_snd_3001_);
v___x_3026_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3025_;
}
v_reusejp_3025_:
{
lean_object* v___x_3027_; 
v___x_3027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3027_, 0, v___x_3026_);
return v___x_3027_;
}
}
}
else
{
lean_object* v___x_3030_; 
lean_dec_ref(v_todo_2984_);
if (v_isShared_3004_ == 0)
{
v___x_3030_ = v___x_3003_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v_fst_3000_);
lean_ctor_set(v_reuseFailAlloc_3032_, 1, v_snd_3001_);
v___x_3030_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
lean_object* v___x_3031_; 
v___x_3031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3030_);
return v___x_3031_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(lean_object* v_cs_3034_, lean_object* v_todo_3035_, lean_object* v_init_3036_, lean_object* v_x_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_){
_start:
{
if (!lean_is_scalar(v_x_3037_))
{
lean_object* v_k_3043_; lean_object* v_v_3044_; lean_object* v_l_3045_; lean_object* v_r_3046_; lean_object* v___x_3047_; 
v_k_3043_ = lean_ctor_get(v_x_3037_, 1);
lean_inc(v_k_3043_);
v_v_3044_ = lean_ctor_get(v_x_3037_, 2);
lean_inc(v_v_3044_);
v_l_3045_ = lean_ctor_get(v_x_3037_, 3);
lean_inc(v_l_3045_);
v_r_3046_ = lean_ctor_get(v_x_3037_, 4);
lean_inc(v_r_3046_);
lean_dec_ref_known(v_x_3037_, 5);
lean_inc_ref(v_todo_3035_);
v___x_3047_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3034_, v_todo_3035_, v_init_3036_, v_l_3045_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
if (lean_ptr_tag(v___x_3047_) == 0)
{
lean_object* v_a_3048_; lean_object* v_fst_3049_; lean_object* v_base_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; 
v_a_3048_ = lean_ctor_get(v___x_3047_, 0);
lean_inc(v_a_3048_);
lean_dec_ref_known(v___x_3047_, 1);
v_fst_3049_ = lean_ctor_get(v_a_3048_, 0);
lean_inc_n(v_fst_3049_, 2);
v_base_3050_ = lean_ctor_get(v_cs_3034_, 0);
v___x_3051_ = lean_array_get_size(v_base_3050_);
v___x_3052_ = lean_unsigned_to_nat(1u);
v___x_3053_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3053_, 0, v_fst_3049_);
lean_ctor_set(v___x_3053_, 1, v___x_3051_);
lean_ctor_set(v___x_3053_, 2, v___x_3052_);
lean_inc_ref(v_todo_3035_);
v___x_3054_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_base_3050_, v_k_3043_, v_todo_3035_, v___x_3053_, v_a_3048_, v_fst_3049_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
lean_dec(v_fst_3049_);
lean_dec_ref_known(v___x_3053_, 3);
if (lean_ptr_tag(v___x_3054_) == 0)
{
lean_object* v_a_3055_; lean_object* v_fst_3056_; lean_object* v_snd_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3076_; 
v_a_3055_ = lean_ctor_get(v___x_3054_, 0);
lean_inc(v_a_3055_);
lean_dec_ref_known(v___x_3054_, 1);
v_fst_3056_ = lean_ctor_get(v_a_3055_, 0);
v_snd_3057_ = lean_ctor_get(v_a_3055_, 1);
v_isSharedCheck_3076_ = !lean_is_exclusive(v_a_3055_);
if (v_isSharedCheck_3076_ == 0)
{
v___x_3059_ = v_a_3055_;
v_isShared_3060_ = v_isSharedCheck_3076_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_snd_3057_);
lean_inc(v_fst_3056_);
lean_dec(v_a_3055_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3076_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; 
v___x_3061_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3043_);
lean_dec(v_k_3043_);
lean_inc_ref(v_todo_3035_);
v___x_3062_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3061_, v_todo_3035_, v_v_3044_, v_snd_3057_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
if (lean_ptr_tag(v___x_3062_) == 0)
{
lean_object* v_a_3063_; lean_object* v___x_3065_; 
v_a_3063_ = lean_ctor_get(v___x_3062_, 0);
lean_inc(v_a_3063_);
lean_dec_ref_known(v___x_3062_, 1);
if (v_isShared_3060_ == 0)
{
lean_ctor_set(v___x_3059_, 1, v_a_3063_);
v___x_3065_ = v___x_3059_;
goto v_reusejp_3064_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_fst_3056_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v_a_3063_);
v___x_3065_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3064_;
}
v_reusejp_3064_:
{
v_init_3036_ = v___x_3065_;
v_x_3037_ = v_r_3046_;
goto _start;
}
}
else
{
lean_object* v_a_3068_; lean_object* v___x_3070_; uint8_t v_isShared_3071_; uint8_t v_isSharedCheck_3075_; 
lean_del_object(v___x_3059_);
lean_dec(v_fst_3056_);
lean_dec(v_r_3046_);
lean_dec_ref(v_todo_3035_);
v_a_3068_ = lean_ctor_get(v___x_3062_, 0);
v_isSharedCheck_3075_ = !lean_is_exclusive(v___x_3062_);
if (v_isSharedCheck_3075_ == 0)
{
v___x_3070_ = v___x_3062_;
v_isShared_3071_ = v_isSharedCheck_3075_;
goto v_resetjp_3069_;
}
else
{
lean_inc(v_a_3068_);
lean_dec(v___x_3062_);
v___x_3070_ = lean_box(0);
v_isShared_3071_ = v_isSharedCheck_3075_;
goto v_resetjp_3069_;
}
v_resetjp_3069_:
{
lean_object* v___x_3073_; 
if (v_isShared_3071_ == 0)
{
v___x_3073_ = v___x_3070_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v_a_3068_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
return v___x_3073_;
}
}
}
}
}
else
{
lean_dec(v_r_3046_);
lean_dec(v_v_3044_);
lean_dec(v_k_3043_);
lean_dec_ref(v_todo_3035_);
return v___x_3054_;
}
}
else
{
lean_dec(v_r_3046_);
lean_dec(v_v_3044_);
lean_dec(v_k_3043_);
lean_dec_ref(v_todo_3035_);
return v___x_3047_;
}
}
else
{
lean_object* v___x_3077_; 
lean_dec_ref(v_todo_3035_);
v___x_3077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3077_, 0, v_init_3036_);
return v___x_3077_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(lean_object* v_cs_3078_, lean_object* v_todo_3079_, lean_object* v_init_3080_, lean_object* v_x_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_){
_start:
{
if (!lean_is_scalar(v_x_3081_))
{
lean_object* v_k_3087_; lean_object* v_v_3088_; lean_object* v_l_3089_; lean_object* v_r_3090_; lean_object* v___x_3091_; 
v_k_3087_ = lean_ctor_get(v_x_3081_, 1);
lean_inc(v_k_3087_);
v_v_3088_ = lean_ctor_get(v_x_3081_, 2);
lean_inc(v_v_3088_);
v_l_3089_ = lean_ctor_get(v_x_3081_, 3);
lean_inc(v_l_3089_);
v_r_3090_ = lean_ctor_get(v_x_3081_, 4);
lean_inc(v_r_3090_);
lean_dec_ref_known(v_x_3081_, 5);
lean_inc_ref(v_todo_3079_);
v___x_3091_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3078_, v_todo_3079_, v_init_3080_, v_l_3089_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_);
if (lean_ptr_tag(v___x_3091_) == 0)
{
lean_object* v_a_3092_; lean_object* v_fst_3093_; lean_object* v_base_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
v_a_3092_ = lean_ctor_get(v___x_3091_, 0);
lean_inc(v_a_3092_);
lean_dec_ref_known(v___x_3091_, 1);
v_fst_3093_ = lean_ctor_get(v_a_3092_, 0);
lean_inc_n(v_fst_3093_, 2);
v_base_3094_ = lean_ctor_get(v_cs_3078_, 0);
v___x_3095_ = lean_array_get_size(v_base_3094_);
v___x_3096_ = lean_unsigned_to_nat(1u);
v___x_3097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3097_, 0, v_fst_3093_);
lean_ctor_set(v___x_3097_, 1, v___x_3095_);
lean_ctor_set(v___x_3097_, 2, v___x_3096_);
lean_inc_ref(v_todo_3079_);
v___x_3098_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_base_3094_, v_k_3087_, v_todo_3079_, v___x_3097_, v_a_3092_, v_fst_3093_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_);
lean_dec(v_fst_3093_);
lean_dec_ref_known(v___x_3097_, 3);
if (lean_ptr_tag(v___x_3098_) == 0)
{
lean_object* v_a_3099_; lean_object* v_fst_3100_; lean_object* v_snd_3101_; lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3120_; 
v_a_3099_ = lean_ctor_get(v___x_3098_, 0);
lean_inc(v_a_3099_);
lean_dec_ref_known(v___x_3098_, 1);
v_fst_3100_ = lean_ctor_get(v_a_3099_, 0);
v_snd_3101_ = lean_ctor_get(v_a_3099_, 1);
v_isSharedCheck_3120_ = !lean_is_exclusive(v_a_3099_);
if (v_isSharedCheck_3120_ == 0)
{
v___x_3103_ = v_a_3099_;
v_isShared_3104_ = v_isSharedCheck_3120_;
goto v_resetjp_3102_;
}
else
{
lean_inc(v_snd_3101_);
lean_inc(v_fst_3100_);
lean_dec(v_a_3099_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3120_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; 
v___x_3105_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3087_);
lean_dec(v_k_3087_);
lean_inc_ref(v_todo_3079_);
v___x_3106_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3105_, v_todo_3079_, v_v_3088_, v_snd_3101_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_);
if (lean_ptr_tag(v___x_3106_) == 0)
{
lean_object* v_a_3107_; lean_object* v___x_3109_; 
v_a_3107_ = lean_ctor_get(v___x_3106_, 0);
lean_inc(v_a_3107_);
lean_dec_ref_known(v___x_3106_, 1);
if (v_isShared_3104_ == 0)
{
lean_ctor_set(v___x_3103_, 1, v_a_3107_);
v___x_3109_ = v___x_3103_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v_fst_3100_);
lean_ctor_set(v_reuseFailAlloc_3111_, 1, v_a_3107_);
v___x_3109_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
lean_object* v___x_3110_; 
v___x_3110_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3078_, v_todo_3079_, v___x_3109_, v_r_3090_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_);
return v___x_3110_;
}
}
else
{
lean_object* v_a_3112_; lean_object* v___x_3114_; uint8_t v_isShared_3115_; uint8_t v_isSharedCheck_3119_; 
lean_del_object(v___x_3103_);
lean_dec(v_fst_3100_);
lean_dec(v_r_3090_);
lean_dec_ref(v_todo_3079_);
v_a_3112_ = lean_ctor_get(v___x_3106_, 0);
v_isSharedCheck_3119_ = !lean_is_exclusive(v___x_3106_);
if (v_isSharedCheck_3119_ == 0)
{
v___x_3114_ = v___x_3106_;
v_isShared_3115_ = v_isSharedCheck_3119_;
goto v_resetjp_3113_;
}
else
{
lean_inc(v_a_3112_);
lean_dec(v___x_3106_);
v___x_3114_ = lean_box(0);
v_isShared_3115_ = v_isSharedCheck_3119_;
goto v_resetjp_3113_;
}
v_resetjp_3113_:
{
lean_object* v___x_3117_; 
if (v_isShared_3115_ == 0)
{
v___x_3117_ = v___x_3114_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v_a_3112_);
v___x_3117_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
return v___x_3117_;
}
}
}
}
}
else
{
lean_dec(v_r_3090_);
lean_dec(v_v_3088_);
lean_dec(v_k_3087_);
lean_dec_ref(v_todo_3079_);
return v___x_3098_;
}
}
else
{
lean_dec(v_r_3090_);
lean_dec(v_v_3088_);
lean_dec(v_k_3087_);
lean_dec_ref(v_todo_3079_);
return v___x_3091_;
}
}
else
{
lean_object* v___x_3121_; 
lean_dec_ref(v_todo_3079_);
v___x_3121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3121_, 0, v_init_3080_);
return v___x_3121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object* v_todo_3122_, lean_object* v_init_3123_, lean_object* v_cs_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_){
_start:
{
lean_object* v_base_3130_; lean_object* v_updates_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v_base_3130_ = lean_ctor_get(v_cs_3124_, 0);
lean_inc_ref(v_base_3130_);
v_updates_3131_ = lean_ctor_get(v_cs_3124_, 1);
lean_inc(v_updates_3131_);
v___x_3132_ = lean_unsigned_to_nat(0u);
v___x_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3132_);
lean_ctor_set(v___x_3133_, 1, v_init_3123_);
lean_inc_ref(v_todo_3122_);
v___x_3134_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_3124_, v_todo_3122_, v___x_3133_, v_updates_3131_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_);
lean_dec_ref(v_cs_3124_);
if (lean_ptr_tag(v___x_3134_) == 0)
{
lean_object* v_a_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3149_; 
v_a_3135_ = lean_ctor_get(v___x_3134_, 0);
v_isSharedCheck_3149_ = !lean_is_exclusive(v___x_3134_);
if (v_isSharedCheck_3149_ == 0)
{
v___x_3137_ = v___x_3134_;
v_isShared_3138_ = v_isSharedCheck_3149_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_a_3135_);
lean_dec(v___x_3134_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3149_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v_fst_3139_; lean_object* v_snd_3140_; lean_object* v___x_3141_; uint8_t v___x_3142_; 
v_fst_3139_ = lean_ctor_get(v_a_3135_, 0);
lean_inc(v_fst_3139_);
v_snd_3140_ = lean_ctor_get(v_a_3135_, 1);
lean_inc(v_snd_3140_);
lean_dec(v_a_3135_);
v___x_3141_ = lean_array_get_size(v_base_3130_);
v___x_3142_ = lean_nat_dec_lt(v_fst_3139_, v___x_3141_);
if (v___x_3142_ == 0)
{
lean_object* v___x_3144_; 
lean_dec(v_fst_3139_);
lean_dec_ref(v_base_3130_);
lean_dec_ref(v_todo_3122_);
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 0, v_snd_3140_);
v___x_3144_ = v___x_3137_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v_snd_3140_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
else
{
size_t v___x_3146_; size_t v___x_3147_; lean_object* v___x_3148_; 
lean_del_object(v___x_3137_);
v___x_3146_ = lean_usize_of_nat(v_fst_3139_);
lean_dec(v_fst_3139_);
v___x_3147_ = lean_usize_of_nat(v___x_3141_);
v___x_3148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3122_, v_base_3130_, v___x_3146_, v___x_3147_, v_snd_3140_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_);
lean_dec_ref(v_base_3130_);
return v___x_3148_;
}
}
}
else
{
lean_object* v_a_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3157_; 
lean_dec_ref(v_base_3130_);
lean_dec_ref(v_todo_3122_);
v_a_3150_ = lean_ctor_get(v___x_3134_, 0);
v_isSharedCheck_3157_ = !lean_is_exclusive(v___x_3134_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3152_ = v___x_3134_;
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_a_3150_);
lean_dec(v___x_3134_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3155_; 
if (v_isShared_3153_ == 0)
{
v___x_3155_ = v___x_3152_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_a_3150_);
v___x_3155_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
return v___x_3155_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(lean_object* v_n_3158_, lean_object* v_todo_3159_, lean_object* v_as_3160_, size_t v_i_3161_, size_t v_stop_3162_, lean_object* v_b_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_){
_start:
{
uint8_t v___x_3169_; 
v___x_3169_ = lean_usize_dec_eq(v_i_3161_, v_stop_3162_);
if (v___x_3169_ == 0)
{
lean_object* v___x_3170_; lean_object* v_fst_3171_; lean_object* v_snd_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; 
v___x_3170_ = lean_array_uget_borrowed(v_as_3160_, v_i_3161_);
v_fst_3171_ = lean_ctor_get(v___x_3170_, 0);
v_snd_3172_ = lean_ctor_get(v___x_3170_, 1);
v___x_3173_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3171_);
v___x_3174_ = lean_nat_add(v_n_3158_, v___x_3173_);
lean_dec(v___x_3173_);
lean_inc(v_snd_3172_);
lean_inc_ref(v_todo_3159_);
v___x_3175_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3174_, v_todo_3159_, v_snd_3172_, v_b_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_);
if (lean_ptr_tag(v___x_3175_) == 0)
{
lean_object* v_a_3176_; size_t v___x_3177_; size_t v___x_3178_; 
v_a_3176_ = lean_ctor_get(v___x_3175_, 0);
lean_inc(v_a_3176_);
lean_dec_ref_known(v___x_3175_, 1);
v___x_3177_ = ((size_t)1ULL);
v___x_3178_ = lean_usize_add(v_i_3161_, v___x_3177_);
v_i_3161_ = v___x_3178_;
v_b_3163_ = v_a_3176_;
goto _start;
}
else
{
lean_dec_ref(v_todo_3159_);
return v___x_3175_;
}
}
else
{
lean_object* v___x_3180_; 
lean_dec_ref(v_todo_3159_);
v___x_3180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3180_, 0, v_b_3163_);
return v___x_3180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(lean_object* v_n_3181_, lean_object* v_todo_3182_, lean_object* v_as_3183_, size_t v_i_3184_, size_t v_stop_3185_, lean_object* v_b_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_){
_start:
{
uint8_t v___x_3192_; 
v___x_3192_ = lean_usize_dec_eq(v_i_3184_, v_stop_3185_);
if (v___x_3192_ == 0)
{
lean_object* v___x_3193_; lean_object* v_fst_3194_; lean_object* v_snd_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; 
v___x_3193_ = lean_array_uget_borrowed(v_as_3183_, v_i_3184_);
v_fst_3194_ = lean_ctor_get(v___x_3193_, 0);
v_snd_3195_ = lean_ctor_get(v___x_3193_, 1);
v___x_3196_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3194_);
v___x_3197_ = lean_nat_add(v_n_3181_, v___x_3196_);
lean_dec(v___x_3196_);
lean_inc(v_snd_3195_);
lean_inc_ref(v_todo_3182_);
v___x_3198_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3197_, v_todo_3182_, v_snd_3195_, v_b_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_);
if (lean_ptr_tag(v___x_3198_) == 0)
{
lean_object* v_a_3199_; size_t v___x_3200_; size_t v___x_3201_; lean_object* v___x_3202_; 
v_a_3199_ = lean_ctor_get(v___x_3198_, 0);
lean_inc(v_a_3199_);
lean_dec_ref_known(v___x_3198_, 1);
v___x_3200_ = ((size_t)1ULL);
v___x_3201_ = lean_usize_add(v_i_3184_, v___x_3200_);
v___x_3202_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_3181_, v_todo_3182_, v_as_3183_, v___x_3201_, v_stop_3185_, v_a_3199_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_);
return v___x_3202_;
}
else
{
lean_dec_ref(v_todo_3182_);
return v___x_3198_;
}
}
else
{
lean_object* v___x_3203_; 
lean_dec_ref(v_todo_3182_);
v___x_3203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3203_, 0, v_b_3186_);
return v___x_3203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(lean_object* v___x_3204_, lean_object* v_k_3205_, lean_object* v_n_3206_, lean_object* v_todo_3207_, lean_object* v_range_3208_, lean_object* v_b_3209_, lean_object* v_i_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_){
_start:
{
lean_object* v_stop_3216_; lean_object* v_step_3217_; uint8_t v___x_3218_; 
v_stop_3216_ = lean_ctor_get(v_range_3208_, 1);
v_step_3217_ = lean_ctor_get(v_range_3208_, 2);
v___x_3218_ = lean_nat_dec_lt(v_i_3210_, v_stop_3216_);
if (v___x_3218_ == 0)
{
lean_object* v___x_3219_; 
lean_dec(v_i_3210_);
lean_dec_ref(v_todo_3207_);
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v_b_3209_);
return v___x_3219_;
}
else
{
lean_object* v___x_3220_; lean_object* v_fst_3221_; lean_object* v_snd_3222_; lean_object* v_fst_3223_; lean_object* v_snd_3224_; lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3257_; 
v___x_3220_ = lean_array_fget_borrowed(v___x_3204_, v_i_3210_);
v_fst_3221_ = lean_ctor_get(v___x_3220_, 0);
v_snd_3222_ = lean_ctor_get(v___x_3220_, 1);
v_fst_3223_ = lean_ctor_get(v_b_3209_, 0);
v_snd_3224_ = lean_ctor_get(v_b_3209_, 1);
v_isSharedCheck_3257_ = !lean_is_exclusive(v_b_3209_);
if (v_isSharedCheck_3257_ == 0)
{
v___x_3226_ = v_b_3209_;
v_isShared_3227_ = v_isSharedCheck_3257_;
goto v_resetjp_3225_;
}
else
{
lean_inc(v_snd_3224_);
lean_inc(v_fst_3223_);
lean_dec(v_b_3209_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3257_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
uint8_t v___x_3228_; 
v___x_3228_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_3205_, v_fst_3221_);
if (v___x_3228_ == 0)
{
lean_object* v___x_3229_; lean_object* v_i_3230_; uint8_t v___x_3231_; 
lean_dec(v_fst_3223_);
v___x_3229_ = lean_unsigned_to_nat(1u);
v_i_3230_ = lean_nat_add(v_i_3210_, v___x_3229_);
v___x_3231_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3205_, v_fst_3221_);
if (v___x_3231_ == 0)
{
lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; 
v___x_3232_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3221_);
v___x_3233_ = lean_nat_add(v_n_3206_, v___x_3232_);
lean_dec(v___x_3232_);
lean_inc(v_snd_3222_);
lean_inc_ref(v_todo_3207_);
v___x_3234_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3233_, v_todo_3207_, v_snd_3222_, v_snd_3224_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_);
if (lean_ptr_tag(v___x_3234_) == 0)
{
lean_object* v_a_3235_; lean_object* v___x_3237_; 
v_a_3235_ = lean_ctor_get(v___x_3234_, 0);
lean_inc(v_a_3235_);
lean_dec_ref_known(v___x_3234_, 1);
if (v_isShared_3227_ == 0)
{
lean_ctor_set(v___x_3226_, 1, v_a_3235_);
lean_ctor_set(v___x_3226_, 0, v_i_3230_);
v___x_3237_ = v___x_3226_;
goto v_reusejp_3236_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v_i_3230_);
lean_ctor_set(v_reuseFailAlloc_3240_, 1, v_a_3235_);
v___x_3237_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3236_;
}
v_reusejp_3236_:
{
lean_object* v___x_3238_; 
v___x_3238_ = lean_nat_add(v_i_3210_, v_step_3217_);
lean_dec(v_i_3210_);
v_b_3209_ = v___x_3237_;
v_i_3210_ = v___x_3238_;
goto _start;
}
}
else
{
lean_object* v_a_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3248_; 
lean_dec(v_i_3230_);
lean_del_object(v___x_3226_);
lean_dec(v_i_3210_);
lean_dec_ref(v_todo_3207_);
v_a_3241_ = lean_ctor_get(v___x_3234_, 0);
v_isSharedCheck_3248_ = !lean_is_exclusive(v___x_3234_);
if (v_isSharedCheck_3248_ == 0)
{
v___x_3243_ = v___x_3234_;
v_isShared_3244_ = v_isSharedCheck_3248_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_a_3241_);
lean_dec(v___x_3234_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3248_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
lean_object* v___x_3246_; 
if (v_isShared_3244_ == 0)
{
v___x_3246_ = v___x_3243_;
goto v_reusejp_3245_;
}
else
{
lean_object* v_reuseFailAlloc_3247_; 
v_reuseFailAlloc_3247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3247_, 0, v_a_3241_);
v___x_3246_ = v_reuseFailAlloc_3247_;
goto v_reusejp_3245_;
}
v_reusejp_3245_:
{
return v___x_3246_;
}
}
}
}
else
{
lean_object* v___x_3250_; 
lean_dec(v_i_3210_);
lean_dec_ref(v_todo_3207_);
if (v_isShared_3227_ == 0)
{
lean_ctor_set(v___x_3226_, 0, v_i_3230_);
v___x_3250_ = v___x_3226_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_i_3230_);
lean_ctor_set(v_reuseFailAlloc_3252_, 1, v_snd_3224_);
v___x_3250_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
lean_object* v___x_3251_; 
v___x_3251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3251_, 0, v___x_3250_);
return v___x_3251_;
}
}
}
else
{
lean_object* v___x_3254_; 
lean_dec(v_i_3210_);
lean_dec_ref(v_todo_3207_);
if (v_isShared_3227_ == 0)
{
v___x_3254_ = v___x_3226_;
goto v_reusejp_3253_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v_fst_3223_);
lean_ctor_set(v_reuseFailAlloc_3256_, 1, v_snd_3224_);
v___x_3254_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3253_;
}
v_reusejp_3253_:
{
lean_object* v___x_3255_; 
v___x_3255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3255_, 0, v___x_3254_);
return v___x_3255_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(lean_object* v___x_3258_, lean_object* v_k_3259_, lean_object* v_n_3260_, lean_object* v_todo_3261_, lean_object* v_range_3262_, lean_object* v_b_3263_, lean_object* v_i_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
lean_object* v_stop_3270_; lean_object* v_step_3271_; uint8_t v___x_3272_; 
v_stop_3270_ = lean_ctor_get(v_range_3262_, 1);
v_step_3271_ = lean_ctor_get(v_range_3262_, 2);
v___x_3272_ = lean_nat_dec_lt(v_i_3264_, v_stop_3270_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; 
lean_dec_ref(v_todo_3261_);
v___x_3273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3273_, 0, v_b_3263_);
return v___x_3273_;
}
else
{
lean_object* v___x_3274_; lean_object* v_fst_3275_; lean_object* v_snd_3276_; lean_object* v_fst_3277_; lean_object* v_snd_3278_; lean_object* v___x_3280_; uint8_t v_isShared_3281_; uint8_t v_isSharedCheck_3311_; 
v___x_3274_ = lean_array_fget_borrowed(v___x_3258_, v_i_3264_);
v_fst_3275_ = lean_ctor_get(v___x_3274_, 0);
v_snd_3276_ = lean_ctor_get(v___x_3274_, 1);
v_fst_3277_ = lean_ctor_get(v_b_3263_, 0);
v_snd_3278_ = lean_ctor_get(v_b_3263_, 1);
v_isSharedCheck_3311_ = !lean_is_exclusive(v_b_3263_);
if (v_isSharedCheck_3311_ == 0)
{
v___x_3280_ = v_b_3263_;
v_isShared_3281_ = v_isSharedCheck_3311_;
goto v_resetjp_3279_;
}
else
{
lean_inc(v_snd_3278_);
lean_inc(v_fst_3277_);
lean_dec(v_b_3263_);
v___x_3280_ = lean_box(0);
v_isShared_3281_ = v_isSharedCheck_3311_;
goto v_resetjp_3279_;
}
v_resetjp_3279_:
{
uint8_t v___x_3282_; 
v___x_3282_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_3259_, v_fst_3275_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; lean_object* v_i_3284_; uint8_t v___x_3285_; 
lean_dec(v_fst_3277_);
v___x_3283_ = lean_unsigned_to_nat(1u);
v_i_3284_ = lean_nat_add(v_i_3264_, v___x_3283_);
v___x_3285_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3259_, v_fst_3275_);
if (v___x_3285_ == 0)
{
lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3286_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3275_);
v___x_3287_ = lean_nat_add(v_n_3260_, v___x_3286_);
lean_dec(v___x_3286_);
lean_inc(v_snd_3276_);
lean_inc_ref(v_todo_3261_);
v___x_3288_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3287_, v_todo_3261_, v_snd_3276_, v_snd_3278_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
if (lean_ptr_tag(v___x_3288_) == 0)
{
lean_object* v_a_3289_; lean_object* v___x_3291_; 
v_a_3289_ = lean_ctor_get(v___x_3288_, 0);
lean_inc(v_a_3289_);
lean_dec_ref_known(v___x_3288_, 1);
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 1, v_a_3289_);
lean_ctor_set(v___x_3280_, 0, v_i_3284_);
v___x_3291_ = v___x_3280_;
goto v_reusejp_3290_;
}
else
{
lean_object* v_reuseFailAlloc_3294_; 
v_reuseFailAlloc_3294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3294_, 0, v_i_3284_);
lean_ctor_set(v_reuseFailAlloc_3294_, 1, v_a_3289_);
v___x_3291_ = v_reuseFailAlloc_3294_;
goto v_reusejp_3290_;
}
v_reusejp_3290_:
{
lean_object* v___x_3292_; lean_object* v___x_3293_; 
v___x_3292_ = lean_nat_add(v_i_3264_, v_step_3271_);
v___x_3293_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_3258_, v_k_3259_, v_n_3260_, v_todo_3261_, v_range_3262_, v___x_3291_, v___x_3292_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
return v___x_3293_;
}
}
else
{
lean_object* v_a_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3302_; 
lean_dec(v_i_3284_);
lean_del_object(v___x_3280_);
lean_dec_ref(v_todo_3261_);
v_a_3295_ = lean_ctor_get(v___x_3288_, 0);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___x_3288_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3297_ = v___x_3288_;
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_a_3295_);
lean_dec(v___x_3288_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_a_3295_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
}
else
{
lean_object* v___x_3304_; 
lean_dec_ref(v_todo_3261_);
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 0, v_i_3284_);
v___x_3304_ = v___x_3280_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3306_; 
v_reuseFailAlloc_3306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3306_, 0, v_i_3284_);
lean_ctor_set(v_reuseFailAlloc_3306_, 1, v_snd_3278_);
v___x_3304_ = v_reuseFailAlloc_3306_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
lean_object* v___x_3305_; 
v___x_3305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3305_, 0, v___x_3304_);
return v___x_3305_;
}
}
}
else
{
lean_object* v___x_3308_; 
lean_dec_ref(v_todo_3261_);
if (v_isShared_3281_ == 0)
{
v___x_3308_ = v___x_3280_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3310_; 
v_reuseFailAlloc_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3310_, 0, v_fst_3277_);
lean_ctor_set(v_reuseFailAlloc_3310_, 1, v_snd_3278_);
v___x_3308_ = v_reuseFailAlloc_3310_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
lean_object* v___x_3309_; 
v___x_3309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3309_, 0, v___x_3308_);
return v___x_3309_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(lean_object* v_cs_3312_, lean_object* v_n_3313_, lean_object* v_todo_3314_, lean_object* v_init_3315_, lean_object* v_x_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
if (!lean_is_scalar(v_x_3316_))
{
lean_object* v_k_3322_; lean_object* v_v_3323_; lean_object* v_l_3324_; lean_object* v_r_3325_; lean_object* v___x_3326_; 
v_k_3322_ = lean_ctor_get(v_x_3316_, 1);
lean_inc(v_k_3322_);
v_v_3323_ = lean_ctor_get(v_x_3316_, 2);
lean_inc(v_v_3323_);
v_l_3324_ = lean_ctor_get(v_x_3316_, 3);
lean_inc(v_l_3324_);
v_r_3325_ = lean_ctor_get(v_x_3316_, 4);
lean_inc(v_r_3325_);
lean_dec_ref_known(v_x_3316_, 5);
lean_inc_ref(v_todo_3314_);
v___x_3326_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3312_, v_n_3313_, v_todo_3314_, v_init_3315_, v_l_3324_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
if (lean_ptr_tag(v___x_3326_) == 0)
{
lean_object* v_a_3327_; lean_object* v_fst_3328_; lean_object* v_base_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; 
v_a_3327_ = lean_ctor_get(v___x_3326_, 0);
lean_inc(v_a_3327_);
lean_dec_ref_known(v___x_3326_, 1);
v_fst_3328_ = lean_ctor_get(v_a_3327_, 0);
lean_inc_n(v_fst_3328_, 2);
v_base_3329_ = lean_ctor_get(v_cs_3312_, 0);
v___x_3330_ = lean_array_get_size(v_base_3329_);
v___x_3331_ = lean_unsigned_to_nat(1u);
v___x_3332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3332_, 0, v_fst_3328_);
lean_ctor_set(v___x_3332_, 1, v___x_3330_);
lean_ctor_set(v___x_3332_, 2, v___x_3331_);
lean_inc_ref(v_todo_3314_);
v___x_3333_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v_base_3329_, v_k_3322_, v_n_3313_, v_todo_3314_, v___x_3332_, v_a_3327_, v_fst_3328_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
lean_dec(v_fst_3328_);
lean_dec_ref_known(v___x_3332_, 3);
if (lean_ptr_tag(v___x_3333_) == 0)
{
lean_object* v_a_3334_; lean_object* v_fst_3335_; lean_object* v_snd_3336_; lean_object* v___x_3338_; uint8_t v_isShared_3339_; uint8_t v_isSharedCheck_3356_; 
v_a_3334_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___x_3333_, 1);
v_fst_3335_ = lean_ctor_get(v_a_3334_, 0);
v_snd_3336_ = lean_ctor_get(v_a_3334_, 1);
v_isSharedCheck_3356_ = !lean_is_exclusive(v_a_3334_);
if (v_isSharedCheck_3356_ == 0)
{
v___x_3338_ = v_a_3334_;
v_isShared_3339_ = v_isSharedCheck_3356_;
goto v_resetjp_3337_;
}
else
{
lean_inc(v_snd_3336_);
lean_inc(v_fst_3335_);
lean_dec(v_a_3334_);
v___x_3338_ = lean_box(0);
v_isShared_3339_ = v_isSharedCheck_3356_;
goto v_resetjp_3337_;
}
v_resetjp_3337_:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3340_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3322_);
lean_dec(v_k_3322_);
v___x_3341_ = lean_nat_add(v_n_3313_, v___x_3340_);
lean_dec(v___x_3340_);
lean_inc_ref(v_todo_3314_);
v___x_3342_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3341_, v_todo_3314_, v_v_3323_, v_snd_3336_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
if (lean_ptr_tag(v___x_3342_) == 0)
{
lean_object* v_a_3343_; lean_object* v___x_3345_; 
v_a_3343_ = lean_ctor_get(v___x_3342_, 0);
lean_inc(v_a_3343_);
lean_dec_ref_known(v___x_3342_, 1);
if (v_isShared_3339_ == 0)
{
lean_ctor_set(v___x_3338_, 1, v_a_3343_);
v___x_3345_ = v___x_3338_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v_fst_3335_);
lean_ctor_set(v_reuseFailAlloc_3347_, 1, v_a_3343_);
v___x_3345_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
v_init_3315_ = v___x_3345_;
v_x_3316_ = v_r_3325_;
goto _start;
}
}
else
{
lean_object* v_a_3348_; lean_object* v___x_3350_; uint8_t v_isShared_3351_; uint8_t v_isSharedCheck_3355_; 
lean_del_object(v___x_3338_);
lean_dec(v_fst_3335_);
lean_dec(v_r_3325_);
lean_dec_ref(v_todo_3314_);
v_a_3348_ = lean_ctor_get(v___x_3342_, 0);
v_isSharedCheck_3355_ = !lean_is_exclusive(v___x_3342_);
if (v_isSharedCheck_3355_ == 0)
{
v___x_3350_ = v___x_3342_;
v_isShared_3351_ = v_isSharedCheck_3355_;
goto v_resetjp_3349_;
}
else
{
lean_inc(v_a_3348_);
lean_dec(v___x_3342_);
v___x_3350_ = lean_box(0);
v_isShared_3351_ = v_isSharedCheck_3355_;
goto v_resetjp_3349_;
}
v_resetjp_3349_:
{
lean_object* v___x_3353_; 
if (v_isShared_3351_ == 0)
{
v___x_3353_ = v___x_3350_;
goto v_reusejp_3352_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v_a_3348_);
v___x_3353_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3352_;
}
v_reusejp_3352_:
{
return v___x_3353_;
}
}
}
}
}
else
{
lean_dec(v_r_3325_);
lean_dec(v_v_3323_);
lean_dec(v_k_3322_);
lean_dec_ref(v_todo_3314_);
return v___x_3333_;
}
}
else
{
lean_dec(v_r_3325_);
lean_dec(v_v_3323_);
lean_dec(v_k_3322_);
lean_dec_ref(v_todo_3314_);
return v___x_3326_;
}
}
else
{
lean_object* v___x_3357_; 
lean_dec_ref(v_todo_3314_);
v___x_3357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3357_, 0, v_init_3315_);
return v___x_3357_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(lean_object* v_cs_3358_, lean_object* v_n_3359_, lean_object* v_todo_3360_, lean_object* v_init_3361_, lean_object* v_x_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
if (!lean_is_scalar(v_x_3362_))
{
lean_object* v_k_3368_; lean_object* v_v_3369_; lean_object* v_l_3370_; lean_object* v_r_3371_; lean_object* v___x_3372_; 
v_k_3368_ = lean_ctor_get(v_x_3362_, 1);
lean_inc(v_k_3368_);
v_v_3369_ = lean_ctor_get(v_x_3362_, 2);
lean_inc(v_v_3369_);
v_l_3370_ = lean_ctor_get(v_x_3362_, 3);
lean_inc(v_l_3370_);
v_r_3371_ = lean_ctor_get(v_x_3362_, 4);
lean_inc(v_r_3371_);
lean_dec_ref_known(v_x_3362_, 5);
lean_inc_ref(v_todo_3360_);
v___x_3372_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3358_, v_n_3359_, v_todo_3360_, v_init_3361_, v_l_3370_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
if (lean_ptr_tag(v___x_3372_) == 0)
{
lean_object* v_a_3373_; lean_object* v_fst_3374_; lean_object* v_base_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
v_a_3373_ = lean_ctor_get(v___x_3372_, 0);
lean_inc(v_a_3373_);
lean_dec_ref_known(v___x_3372_, 1);
v_fst_3374_ = lean_ctor_get(v_a_3373_, 0);
lean_inc_n(v_fst_3374_, 2);
v_base_3375_ = lean_ctor_get(v_cs_3358_, 0);
v___x_3376_ = lean_array_get_size(v_base_3375_);
v___x_3377_ = lean_unsigned_to_nat(1u);
v___x_3378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3378_, 0, v_fst_3374_);
lean_ctor_set(v___x_3378_, 1, v___x_3376_);
lean_ctor_set(v___x_3378_, 2, v___x_3377_);
lean_inc_ref(v_todo_3360_);
v___x_3379_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v_base_3375_, v_k_3368_, v_n_3359_, v_todo_3360_, v___x_3378_, v_a_3373_, v_fst_3374_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
lean_dec(v_fst_3374_);
lean_dec_ref_known(v___x_3378_, 3);
if (lean_ptr_tag(v___x_3379_) == 0)
{
lean_object* v_a_3380_; lean_object* v_fst_3381_; lean_object* v_snd_3382_; lean_object* v___x_3384_; uint8_t v_isShared_3385_; uint8_t v_isSharedCheck_3402_; 
v_a_3380_ = lean_ctor_get(v___x_3379_, 0);
lean_inc(v_a_3380_);
lean_dec_ref_known(v___x_3379_, 1);
v_fst_3381_ = lean_ctor_get(v_a_3380_, 0);
v_snd_3382_ = lean_ctor_get(v_a_3380_, 1);
v_isSharedCheck_3402_ = !lean_is_exclusive(v_a_3380_);
if (v_isSharedCheck_3402_ == 0)
{
v___x_3384_ = v_a_3380_;
v_isShared_3385_ = v_isSharedCheck_3402_;
goto v_resetjp_3383_;
}
else
{
lean_inc(v_snd_3382_);
lean_inc(v_fst_3381_);
lean_dec(v_a_3380_);
v___x_3384_ = lean_box(0);
v_isShared_3385_ = v_isSharedCheck_3402_;
goto v_resetjp_3383_;
}
v_resetjp_3383_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3386_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3368_);
lean_dec(v_k_3368_);
v___x_3387_ = lean_nat_add(v_n_3359_, v___x_3386_);
lean_dec(v___x_3386_);
lean_inc_ref(v_todo_3360_);
v___x_3388_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3387_, v_todo_3360_, v_v_3369_, v_snd_3382_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
if (lean_ptr_tag(v___x_3388_) == 0)
{
lean_object* v_a_3389_; lean_object* v___x_3391_; 
v_a_3389_ = lean_ctor_get(v___x_3388_, 0);
lean_inc(v_a_3389_);
lean_dec_ref_known(v___x_3388_, 1);
if (v_isShared_3385_ == 0)
{
lean_ctor_set(v___x_3384_, 1, v_a_3389_);
v___x_3391_ = v___x_3384_;
goto v_reusejp_3390_;
}
else
{
lean_object* v_reuseFailAlloc_3393_; 
v_reuseFailAlloc_3393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3393_, 0, v_fst_3381_);
lean_ctor_set(v_reuseFailAlloc_3393_, 1, v_a_3389_);
v___x_3391_ = v_reuseFailAlloc_3393_;
goto v_reusejp_3390_;
}
v_reusejp_3390_:
{
lean_object* v___x_3392_; 
v___x_3392_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3358_, v_n_3359_, v_todo_3360_, v___x_3391_, v_r_3371_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
return v___x_3392_;
}
}
else
{
lean_object* v_a_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3401_; 
lean_del_object(v___x_3384_);
lean_dec(v_fst_3381_);
lean_dec(v_r_3371_);
lean_dec_ref(v_todo_3360_);
v_a_3394_ = lean_ctor_get(v___x_3388_, 0);
v_isSharedCheck_3401_ = !lean_is_exclusive(v___x_3388_);
if (v_isSharedCheck_3401_ == 0)
{
v___x_3396_ = v___x_3388_;
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_a_3394_);
lean_dec(v___x_3388_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3399_; 
if (v_isShared_3397_ == 0)
{
v___x_3399_ = v___x_3396_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v_a_3394_);
v___x_3399_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
return v___x_3399_;
}
}
}
}
}
else
{
lean_dec(v_r_3371_);
lean_dec(v_v_3369_);
lean_dec(v_k_3368_);
lean_dec_ref(v_todo_3360_);
return v___x_3379_;
}
}
else
{
lean_dec(v_r_3371_);
lean_dec(v_v_3369_);
lean_dec(v_k_3368_);
lean_dec_ref(v_todo_3360_);
return v___x_3372_;
}
}
else
{
lean_object* v___x_3403_; 
lean_dec_ref(v_todo_3360_);
v___x_3403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3403_, 0, v_init_3361_);
return v___x_3403_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(lean_object* v_n_3404_, lean_object* v_todo_3405_, lean_object* v_init_3406_, lean_object* v_cs_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_){
_start:
{
lean_object* v_base_3413_; lean_object* v_updates_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; 
v_base_3413_ = lean_ctor_get(v_cs_3407_, 0);
lean_inc_ref(v_base_3413_);
v_updates_3414_ = lean_ctor_get(v_cs_3407_, 1);
lean_inc(v_updates_3414_);
v___x_3415_ = lean_unsigned_to_nat(0u);
v___x_3416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3415_);
lean_ctor_set(v___x_3416_, 1, v_init_3406_);
lean_inc_ref(v_todo_3405_);
v___x_3417_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_3407_, v_n_3404_, v_todo_3405_, v___x_3416_, v_updates_3414_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_);
lean_dec_ref(v_cs_3407_);
if (lean_ptr_tag(v___x_3417_) == 0)
{
lean_object* v_a_3418_; lean_object* v___x_3420_; uint8_t v_isShared_3421_; uint8_t v_isSharedCheck_3432_; 
v_a_3418_ = lean_ctor_get(v___x_3417_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___x_3417_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3420_ = v___x_3417_;
v_isShared_3421_ = v_isSharedCheck_3432_;
goto v_resetjp_3419_;
}
else
{
lean_inc(v_a_3418_);
lean_dec(v___x_3417_);
v___x_3420_ = lean_box(0);
v_isShared_3421_ = v_isSharedCheck_3432_;
goto v_resetjp_3419_;
}
v_resetjp_3419_:
{
lean_object* v_fst_3422_; lean_object* v_snd_3423_; lean_object* v___x_3424_; uint8_t v___x_3425_; 
v_fst_3422_ = lean_ctor_get(v_a_3418_, 0);
lean_inc(v_fst_3422_);
v_snd_3423_ = lean_ctor_get(v_a_3418_, 1);
lean_inc(v_snd_3423_);
lean_dec(v_a_3418_);
v___x_3424_ = lean_array_get_size(v_base_3413_);
v___x_3425_ = lean_nat_dec_lt(v_fst_3422_, v___x_3424_);
if (v___x_3425_ == 0)
{
lean_object* v___x_3427_; 
lean_dec(v_fst_3422_);
lean_dec_ref(v_base_3413_);
lean_dec_ref(v_todo_3405_);
if (v_isShared_3421_ == 0)
{
lean_ctor_set(v___x_3420_, 0, v_snd_3423_);
v___x_3427_ = v___x_3420_;
goto v_reusejp_3426_;
}
else
{
lean_object* v_reuseFailAlloc_3428_; 
v_reuseFailAlloc_3428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3428_, 0, v_snd_3423_);
v___x_3427_ = v_reuseFailAlloc_3428_;
goto v_reusejp_3426_;
}
v_reusejp_3426_:
{
return v___x_3427_;
}
}
else
{
size_t v___x_3429_; size_t v___x_3430_; lean_object* v___x_3431_; 
lean_del_object(v___x_3420_);
v___x_3429_ = lean_usize_of_nat(v_fst_3422_);
lean_dec(v_fst_3422_);
v___x_3430_ = lean_usize_of_nat(v___x_3424_);
v___x_3431_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3404_, v_todo_3405_, v_base_3413_, v___x_3429_, v___x_3430_, v_snd_3423_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_);
lean_dec_ref(v_base_3413_);
return v___x_3431_;
}
}
}
else
{
lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3440_; 
lean_dec_ref(v_base_3413_);
lean_dec_ref(v_todo_3405_);
v_a_3433_ = lean_ctor_get(v___x_3417_, 0);
v_isSharedCheck_3440_ = !lean_is_exclusive(v___x_3417_);
if (v_isSharedCheck_3440_ == 0)
{
v___x_3435_ = v___x_3417_;
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_dec(v___x_3417_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3438_; 
if (v_isShared_3436_ == 0)
{
v___x_3438_ = v___x_3435_;
goto v_reusejp_3437_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_a_3433_);
v___x_3438_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3437_;
}
v_reusejp_3437_:
{
return v___x_3438_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object* v_skip_3441_, lean_object* v_todo_3442_, lean_object* v_c_3443_, lean_object* v_result_3444_, lean_object* v_a_3445_, lean_object* v_a_3446_, lean_object* v_a_3447_, lean_object* v_a_3448_){
_start:
{
lean_object* v___y_3451_; lean_object* v_val_3455_; 
if (lean_ptr_tag(v_c_3443_) == 3)
{
lean_object* v_keys_3458_; lean_object* v_i_3459_; lean_object* v_v_3460_; lean_object* v___x_3461_; 
v_keys_3458_ = lean_ctor_get(v_c_3443_, 0);
lean_inc_ref(v_keys_3458_);
v_i_3459_ = lean_ctor_get(v_c_3443_, 1);
lean_inc(v_i_3459_);
v_v_3460_ = lean_ctor_get(v_c_3443_, 2);
lean_inc(v_v_3460_);
lean_dec_ref_known(v_c_3443_, 3);
v___x_3461_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_3441_, v_todo_3442_, v_keys_3458_, v_i_3459_, v_v_3460_, v_result_3444_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
lean_dec_ref(v_keys_3458_);
return v___x_3461_;
}
else
{
lean_object* v_zero_3462_; uint8_t v_isZero_3463_; 
v_zero_3462_ = lean_unsigned_to_nat(0u);
v_isZero_3463_ = lean_nat_dec_eq(v_skip_3441_, v_zero_3462_);
if (v_isZero_3463_ == 1)
{
lean_object* v___x_3464_; lean_object* v___y_3466_; lean_object* v_val_3467_; lean_object* v___y_3482_; lean_object* v___y_3483_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v___y_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; lean_object* v_val_3489_; lean_object* v___y_3493_; lean_object* v___y_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v_val_3503_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v_result_3537_; lean_object* v___y_3538_; lean_object* v___y_3539_; lean_object* v___y_3540_; lean_object* v___y_3541_; lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v_val_3550_; lean_object* v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v_val_3559_; uint8_t v___x_3576_; 
lean_dec(v_skip_3441_);
v___x_3464_ = lean_array_get_size(v_todo_3442_);
v___x_3576_ = lean_nat_dec_eq(v___x_3464_, v_zero_3462_);
if (v___x_3576_ == 0)
{
lean_object* v___x_3577_; lean_object* v_val_3601_; 
v___x_3577_ = l_Lean_instInhabitedExpr;
switch(lean_ptr_tag(v_c_3443_))
{
case 2:
{
lean_object* v___x_3612_; 
lean_inc_ref(v_c_3443_);
v___x_3612_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v_val_3601_ = v___x_3612_;
goto v___jp_3600_;
}
case 3:
{
lean_object* v___x_3613_; 
lean_inc_ref(v_c_3443_);
v___x_3613_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v_val_3601_ = v___x_3613_;
goto v___jp_3600_;
}
default: 
{
lean_inc_ref(v_c_3443_);
v_val_3601_ = v_c_3443_;
goto v___jp_3600_;
}
}
v___jp_3578_:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v_e_3581_; lean_object* v_todo_3582_; lean_object* v___x_3583_; 
v___x_3579_ = lean_unsigned_to_nat(1u);
v___x_3580_ = lean_nat_sub(v___x_3464_, v___x_3579_);
v_e_3581_ = lean_array_get(v___x_3577_, v_todo_3442_, v___x_3580_);
lean_dec(v___x_3580_);
v_todo_3582_ = lean_array_pop(v_todo_3442_);
v___x_3583_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_3581_, v___x_3576_, v___x_3576_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
if (lean_ptr_tag(v___x_3583_) == 0)
{
lean_object* v_a_3584_; lean_object* v_fst_3585_; 
v_a_3584_ = lean_ctor_get(v___x_3583_, 0);
lean_inc(v_a_3584_);
lean_dec_ref_known(v___x_3583_, 1);
v_fst_3585_ = lean_ctor_get(v_a_3584_, 0);
lean_inc(v_fst_3585_);
if (lean_obj_tag(v_fst_3585_) == 0)
{
lean_dec(v_a_3584_);
switch(lean_ptr_tag(v_c_3443_))
{
case 2:
{
lean_object* v___x_3586_; 
v___x_3586_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v___y_3466_ = v_todo_3582_;
v_val_3467_ = v___x_3586_;
goto v___jp_3465_;
}
case 3:
{
lean_object* v___x_3587_; 
v___x_3587_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v___y_3466_ = v_todo_3582_;
v_val_3467_ = v___x_3587_;
goto v___jp_3465_;
}
default: 
{
v___y_3466_ = v_todo_3582_;
v_val_3467_ = v_c_3443_;
goto v___jp_3465_;
}
}
}
else
{
lean_object* v_snd_3588_; lean_object* v___x_3589_; 
v_snd_3588_ = lean_ctor_get(v_a_3584_, 1);
lean_inc(v_snd_3588_);
lean_dec(v_a_3584_);
v___x_3589_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_3443_))
{
case 2:
{
lean_object* v___x_3590_; 
lean_inc_ref(v_c_3443_);
v___x_3590_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v___y_3554_ = v_fst_3585_;
v___y_3555_ = v___x_3589_;
v___y_3556_ = v_snd_3588_;
v___y_3557_ = v_todo_3582_;
v___y_3558_ = v___x_3579_;
v_val_3559_ = v___x_3590_;
goto v___jp_3553_;
}
case 3:
{
lean_object* v___x_3591_; 
lean_inc_ref(v_c_3443_);
v___x_3591_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v___y_3554_ = v_fst_3585_;
v___y_3555_ = v___x_3589_;
v___y_3556_ = v_snd_3588_;
v___y_3557_ = v_todo_3582_;
v___y_3558_ = v___x_3579_;
v_val_3559_ = v___x_3591_;
goto v___jp_3553_;
}
default: 
{
lean_inc_ref(v_c_3443_);
v___y_3554_ = v_fst_3585_;
v___y_3555_ = v___x_3589_;
v___y_3556_ = v_snd_3588_;
v___y_3557_ = v_todo_3582_;
v___y_3558_ = v___x_3579_;
v_val_3559_ = v_c_3443_;
goto v___jp_3553_;
}
}
}
}
else
{
lean_object* v_a_3592_; lean_object* v___x_3594_; uint8_t v_isShared_3595_; uint8_t v_isSharedCheck_3599_; 
lean_dec_ref(v_todo_3582_);
lean_dec_ref(v_result_3444_);
lean_dec_ref(v_c_3443_);
v_a_3592_ = lean_ctor_get(v___x_3583_, 0);
v_isSharedCheck_3599_ = !lean_is_exclusive(v___x_3583_);
if (v_isSharedCheck_3599_ == 0)
{
v___x_3594_ = v___x_3583_;
v_isShared_3595_ = v_isSharedCheck_3599_;
goto v_resetjp_3593_;
}
else
{
lean_inc(v_a_3592_);
lean_dec(v___x_3583_);
v___x_3594_ = lean_box(0);
v_isShared_3595_ = v_isSharedCheck_3599_;
goto v_resetjp_3593_;
}
v_resetjp_3593_:
{
lean_object* v___x_3597_; 
if (v_isShared_3595_ == 0)
{
v___x_3597_ = v___x_3594_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v_a_3592_);
v___x_3597_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
return v___x_3597_;
}
}
}
}
v___jp_3600_:
{
switch(lean_ptr_tag(v_val_3601_))
{
case 0:
{
lean_dec_ref_known(v_val_3601_, 2);
goto v___jp_3578_;
}
case 1:
{
lean_object* v_children_3602_; lean_object* v___x_3603_; uint8_t v___x_3604_; 
v_children_3602_ = lean_ctor_get(v_val_3601_, 1);
lean_inc_ref(v_children_3602_);
lean_dec_ref_known(v_val_3601_, 2);
v___x_3603_ = lean_array_get_size(v_children_3602_);
lean_dec_ref(v_children_3602_);
v___x_3604_ = lean_nat_dec_eq(v___x_3603_, v_zero_3462_);
if (v___x_3604_ == 0)
{
goto v___jp_3578_;
}
else
{
lean_object* v___x_3605_; 
lean_dec_ref(v_c_3443_);
lean_dec_ref(v_todo_3442_);
v___x_3605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3605_, 0, v_result_3444_);
return v___x_3605_;
}
}
case 4:
{
lean_object* v_children_3606_; lean_object* v_base_3607_; lean_object* v_updates_3608_; lean_object* v___x_3609_; uint8_t v___x_3610_; 
v_children_3606_ = lean_ctor_get(v_val_3601_, 1);
lean_inc_ref(v_children_3606_);
lean_dec_ref_known(v_val_3601_, 2);
v_base_3607_ = lean_ctor_get(v_children_3606_, 0);
lean_inc_ref(v_base_3607_);
v_updates_3608_ = lean_ctor_get(v_children_3606_, 1);
lean_inc(v_updates_3608_);
lean_dec_ref(v_children_3606_);
v___x_3609_ = lean_array_get_size(v_base_3607_);
lean_dec_ref(v_base_3607_);
v___x_3610_ = lean_nat_dec_eq(v___x_3609_, v_zero_3462_);
if (v___x_3610_ == 0)
{
lean_dec(v_updates_3608_);
goto v___jp_3578_;
}
else
{
if (!lean_is_scalar(v_updates_3608_))
{
lean_dec_ref_known(v_updates_3608_, 5);
goto v___jp_3578_;
}
else
{
lean_object* v___x_3611_; 
lean_dec_ref(v_c_3443_);
lean_dec_ref(v_todo_3442_);
v___x_3611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3611_, 0, v_result_3444_);
return v___x_3611_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec_ref(v_todo_3442_);
switch(lean_ptr_tag(v_c_3443_))
{
case 2:
{
lean_object* v___x_3614_; 
v___x_3614_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v_val_3455_ = v___x_3614_;
goto v___jp_3454_;
}
case 3:
{
lean_object* v___x_3615_; 
v___x_3615_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v_val_3455_ = v___x_3615_;
goto v___jp_3454_;
}
default: 
{
v_val_3455_ = v_c_3443_;
goto v___jp_3454_;
}
}
}
v___jp_3465_:
{
switch(lean_ptr_tag(v_val_3467_))
{
case 0:
{
lean_object* v_key_3468_; lean_object* v_child_3469_; lean_object* v___x_3470_; 
v_key_3468_ = lean_ctor_get(v_val_3467_, 0);
lean_inc(v_key_3468_);
v_child_3469_ = lean_ctor_get(v_val_3467_, 1);
lean_inc_ref(v_child_3469_);
lean_dec_ref_known(v_val_3467_, 2);
v___x_3470_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3468_);
lean_dec(v_key_3468_);
v_skip_3441_ = v___x_3470_;
v_todo_3442_ = v___y_3466_;
v_c_3443_ = v_child_3469_;
goto _start;
}
case 1:
{
lean_object* v_children_3472_; lean_object* v___x_3473_; uint8_t v___x_3474_; 
v_children_3472_ = lean_ctor_get(v_val_3467_, 1);
lean_inc_ref(v_children_3472_);
lean_dec_ref_known(v_val_3467_, 2);
v___x_3473_ = lean_array_get_size(v_children_3472_);
v___x_3474_ = lean_nat_dec_lt(v_zero_3462_, v___x_3473_);
if (v___x_3474_ == 0)
{
lean_object* v___x_3475_; 
lean_dec_ref(v_children_3472_);
lean_dec_ref(v___y_3466_);
v___x_3475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3475_, 0, v_result_3444_);
return v___x_3475_;
}
else
{
size_t v___x_3476_; size_t v___x_3477_; lean_object* v___x_3478_; 
v___x_3476_ = ((size_t)0ULL);
v___x_3477_ = lean_usize_of_nat(v___x_3473_);
v___x_3478_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v___y_3466_, v_children_3472_, v___x_3476_, v___x_3477_, v_result_3444_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
lean_dec_ref(v_children_3472_);
return v___x_3478_;
}
}
case 4:
{
lean_object* v_children_3479_; lean_object* v___x_3480_; 
v_children_3479_ = lean_ctor_get(v_val_3467_, 1);
lean_inc_ref(v_children_3479_);
lean_dec_ref_known(v_val_3467_, 2);
v___x_3480_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v___y_3466_, v_result_3444_, v_children_3479_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
return v___x_3480_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3481_:
{
lean_object* v___x_3490_; 
v___x_3490_ = l_Array_append___redArg(v___y_3486_, v___y_3485_);
lean_dec_ref(v___y_3485_);
v_skip_3441_ = v_zero_3462_;
v_todo_3442_ = v___x_3490_;
v_c_3443_ = v_val_3489_;
v_result_3444_ = v___y_3483_;
v_a_3445_ = v___y_3488_;
v_a_3446_ = v___y_3482_;
v_a_3447_ = v___y_3484_;
v_a_3448_ = v___y_3487_;
goto _start;
}
v___jp_3492_:
{
switch(lean_ptr_tag(v_val_3503_))
{
case 0:
{
lean_object* v_key_3504_; lean_object* v_child_3505_; uint8_t v___x_3506_; 
v_key_3504_ = lean_ctor_get(v_val_3503_, 0);
lean_inc(v_key_3504_);
v_child_3505_ = lean_ctor_get(v_val_3503_, 1);
lean_inc_ref(v_child_3505_);
lean_dec_ref_known(v_val_3503_, 2);
v___x_3506_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3504_, v___y_3493_);
lean_dec(v___y_3493_);
lean_dec(v_key_3504_);
if (v___x_3506_ == 0)
{
lean_object* v___x_3507_; 
lean_dec_ref(v_child_3505_);
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3496_);
v___x_3507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3507_, 0, v___y_3495_);
return v___x_3507_;
}
else
{
v___y_3482_ = v___y_3494_;
v___y_3483_ = v___y_3495_;
v___y_3484_ = v___y_3497_;
v___y_3485_ = v___y_3496_;
v___y_3486_ = v___y_3499_;
v___y_3487_ = v___y_3500_;
v___y_3488_ = v___y_3501_;
v_val_3489_ = v_child_3505_;
goto v___jp_3481_;
}
}
case 1:
{
lean_object* v_children_3508_; lean_object* v___x_3510_; uint8_t v_isShared_3511_; uint8_t v_isSharedCheck_3526_; 
v_children_3508_ = lean_ctor_get(v_val_3503_, 1);
v_isSharedCheck_3526_ = !lean_is_exclusive(v_val_3503_);
if (v_isSharedCheck_3526_ == 0)
{
lean_object* v_unused_3527_; 
v_unused_3527_ = lean_ctor_get(v_val_3503_, 0);
lean_dec(v_unused_3527_);
v___x_3510_ = v_val_3503_;
v_isShared_3511_ = v_isSharedCheck_3526_;
goto v_resetjp_3509_;
}
else
{
lean_inc(v_children_3508_);
lean_dec(v_val_3503_);
v___x_3510_ = lean_box(0);
v_isShared_3511_ = v_isSharedCheck_3526_;
goto v_resetjp_3509_;
}
v_resetjp_3509_:
{
lean_object* v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = lean_array_get_size(v_children_3508_);
v___x_3513_ = lean_nat_dec_lt(v_zero_3462_, v___x_3512_);
if (v___x_3513_ == 0)
{
lean_object* v___x_3514_; 
lean_del_object(v___x_3510_);
lean_dec_ref(v_children_3508_);
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3496_);
lean_dec(v___y_3493_);
v___x_3514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3514_, 0, v___y_3495_);
return v___x_3514_;
}
else
{
lean_object* v___x_3515_; uint8_t v___x_3516_; 
v___x_3515_ = lean_nat_sub(v___x_3512_, v___y_3502_);
v___x_3516_ = lean_nat_dec_le(v_zero_3462_, v___x_3515_);
if (v___x_3516_ == 0)
{
lean_object* v___x_3517_; 
lean_dec(v___x_3515_);
lean_del_object(v___x_3510_);
lean_dec_ref(v_children_3508_);
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3496_);
lean_dec(v___y_3493_);
v___x_3517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3517_, 0, v___y_3495_);
return v___x_3517_;
}
else
{
lean_object* v___x_3518_; lean_object* v___x_3520_; 
v___x_3518_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_3511_ == 0)
{
lean_ctor_set_tag(v___x_3510_, 0);
lean_ctor_set(v___x_3510_, 1, v___x_3518_);
lean_ctor_set(v___x_3510_, 0, v___y_3493_);
v___x_3520_ = v___x_3510_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v___y_3493_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v___x_3518_);
v___x_3520_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
lean_object* v___x_3521_; 
v___x_3521_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_3508_, v___x_3520_, v_zero_3462_, v___x_3515_);
lean_dec_ref(v___x_3520_);
lean_dec_ref(v_children_3508_);
if (!lean_is_scalar(v___x_3521_))
{
lean_object* v_val_3523_; lean_object* v_snd_3524_; 
v_val_3523_ = lean_ctor_get(v___x_3521_, 0);
lean_inc(v_val_3523_);
lean_dec_ref_known(v___x_3521_, 1);
v_snd_3524_ = lean_ctor_get(v_val_3523_, 1);
lean_inc(v_snd_3524_);
lean_dec(v_val_3523_);
v___y_3482_ = v___y_3494_;
v___y_3483_ = v___y_3495_;
v___y_3484_ = v___y_3497_;
v___y_3485_ = v___y_3496_;
v___y_3486_ = v___y_3499_;
v___y_3487_ = v___y_3500_;
v___y_3488_ = v___y_3501_;
v_val_3489_ = v_snd_3524_;
goto v___jp_3481_;
}
else
{
lean_object* v___x_3522_; 
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3496_);
v___x_3522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3522_, 0, v___y_3495_);
return v___x_3522_;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_3528_; lean_object* v___x_3529_; 
v_children_3528_ = lean_ctor_get(v_val_3503_, 1);
lean_inc_ref(v_children_3528_);
lean_dec_ref_known(v_val_3503_, 2);
lean_inc_ref(v___y_3498_);
v___x_3529_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_3498_, v_children_3528_, v___y_3493_);
if (!lean_is_scalar(v___x_3529_))
{
lean_object* v_val_3531_; 
v_val_3531_ = lean_ctor_get(v___x_3529_, 0);
lean_inc(v_val_3531_);
lean_dec_ref_known(v___x_3529_, 1);
v___y_3482_ = v___y_3494_;
v___y_3483_ = v___y_3495_;
v___y_3484_ = v___y_3497_;
v___y_3485_ = v___y_3496_;
v___y_3486_ = v___y_3499_;
v___y_3487_ = v___y_3500_;
v___y_3488_ = v___y_3501_;
v_val_3489_ = v_val_3531_;
goto v___jp_3481_;
}
else
{
lean_object* v___x_3530_; 
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3496_);
v___x_3530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3530_, 0, v___y_3495_);
return v___x_3530_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3532_:
{
lean_object* v___x_3542_; 
v___x_3542_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__1);
switch(lean_ptr_tag(v_c_3443_))
{
case 2:
{
lean_object* v___x_3543_; 
v___x_3543_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v___y_3493_ = v___y_3533_;
v___y_3494_ = v___y_3539_;
v___y_3495_ = v_result_3537_;
v___y_3496_ = v___y_3534_;
v___y_3497_ = v___y_3540_;
v___y_3498_ = v___x_3542_;
v___y_3499_ = v___y_3535_;
v___y_3500_ = v___y_3541_;
v___y_3501_ = v___y_3538_;
v___y_3502_ = v___y_3536_;
v_val_3503_ = v___x_3543_;
goto v___jp_3492_;
}
case 3:
{
lean_object* v___x_3544_; 
v___x_3544_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v___y_3493_ = v___y_3533_;
v___y_3494_ = v___y_3539_;
v___y_3495_ = v_result_3537_;
v___y_3496_ = v___y_3534_;
v___y_3497_ = v___y_3540_;
v___y_3498_ = v___x_3542_;
v___y_3499_ = v___y_3535_;
v___y_3500_ = v___y_3541_;
v___y_3501_ = v___y_3538_;
v___y_3502_ = v___y_3536_;
v_val_3503_ = v___x_3544_;
goto v___jp_3492_;
}
default: 
{
v___y_3493_ = v___y_3533_;
v___y_3494_ = v___y_3539_;
v___y_3495_ = v_result_3537_;
v___y_3496_ = v___y_3534_;
v___y_3497_ = v___y_3540_;
v___y_3498_ = v___x_3542_;
v___y_3499_ = v___y_3535_;
v___y_3500_ = v___y_3541_;
v___y_3501_ = v___y_3538_;
v___y_3502_ = v___y_3536_;
v_val_3503_ = v_c_3443_;
goto v___jp_3492_;
}
}
}
v___jp_3545_:
{
lean_object* v___x_3551_; 
lean_inc_ref(v___y_3548_);
v___x_3551_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_zero_3462_, v___y_3548_, v_val_3550_, v_result_3444_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
if (lean_ptr_tag(v___x_3551_) == 0)
{
lean_object* v_a_3552_; 
v_a_3552_ = lean_ctor_get(v___x_3551_, 0);
lean_inc(v_a_3552_);
lean_dec_ref_known(v___x_3551_, 1);
v___y_3533_ = v___y_3546_;
v___y_3534_ = v___y_3547_;
v___y_3535_ = v___y_3548_;
v___y_3536_ = v___y_3549_;
v_result_3537_ = v_a_3552_;
v___y_3538_ = v_a_3445_;
v___y_3539_ = v_a_3446_;
v___y_3540_ = v_a_3447_;
v___y_3541_ = v_a_3448_;
goto v___jp_3532_;
}
else
{
lean_dec_ref(v___y_3548_);
lean_dec_ref(v___y_3547_);
lean_dec(v___y_3546_);
lean_dec_ref(v_c_3443_);
return v___x_3551_;
}
}
v___jp_3553_:
{
switch(lean_ptr_tag(v_val_3559_))
{
case 0:
{
lean_object* v_key_3560_; lean_object* v_child_3561_; lean_object* v___x_3562_; uint8_t v___x_3563_; 
v_key_3560_ = lean_ctor_get(v_val_3559_, 0);
lean_inc(v_key_3560_);
v_child_3561_ = lean_ctor_get(v_val_3559_, 1);
lean_inc_ref(v_child_3561_);
lean_dec_ref_known(v_val_3559_, 2);
v___x_3562_ = lean_box(0);
v___x_3563_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_3560_, v___x_3562_);
lean_dec(v_key_3560_);
if (v___x_3563_ == 0)
{
lean_dec_ref(v_child_3561_);
v___y_3533_ = v___y_3554_;
v___y_3534_ = v___y_3556_;
v___y_3535_ = v___y_3557_;
v___y_3536_ = v___y_3558_;
v_result_3537_ = v_result_3444_;
v___y_3538_ = v_a_3445_;
v___y_3539_ = v_a_3446_;
v___y_3540_ = v_a_3447_;
v___y_3541_ = v_a_3448_;
goto v___jp_3532_;
}
else
{
v___y_3546_ = v___y_3554_;
v___y_3547_ = v___y_3556_;
v___y_3548_ = v___y_3557_;
v___y_3549_ = v___y_3558_;
v_val_3550_ = v_child_3561_;
goto v___jp_3545_;
}
}
case 1:
{
lean_object* v_children_3564_; lean_object* v___x_3565_; uint8_t v___x_3566_; 
v_children_3564_ = lean_ctor_get(v_val_3559_, 1);
lean_inc_ref(v_children_3564_);
lean_dec_ref_known(v_val_3559_, 2);
v___x_3565_ = lean_array_get_size(v_children_3564_);
v___x_3566_ = lean_nat_dec_lt(v_zero_3462_, v___x_3565_);
if (v___x_3566_ == 0)
{
lean_dec_ref(v_children_3564_);
v___y_3533_ = v___y_3554_;
v___y_3534_ = v___y_3556_;
v___y_3535_ = v___y_3557_;
v___y_3536_ = v___y_3558_;
v_result_3537_ = v_result_3444_;
v___y_3538_ = v_a_3445_;
v___y_3539_ = v_a_3446_;
v___y_3540_ = v_a_3447_;
v___y_3541_ = v_a_3448_;
goto v___jp_3532_;
}
else
{
lean_object* v___x_3567_; lean_object* v_fst_3568_; lean_object* v_snd_3569_; lean_object* v___x_3570_; uint8_t v___x_3571_; 
v___x_3567_ = lean_array_fget(v_children_3564_, v_zero_3462_);
lean_dec_ref(v_children_3564_);
v_fst_3568_ = lean_ctor_get(v___x_3567_, 0);
lean_inc(v_fst_3568_);
v_snd_3569_ = lean_ctor_get(v___x_3567_, 1);
lean_inc(v_snd_3569_);
lean_dec(v___x_3567_);
v___x_3570_ = lean_box(0);
v___x_3571_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_3568_, v___x_3570_);
lean_dec(v_fst_3568_);
if (v___x_3571_ == 0)
{
lean_dec(v_snd_3569_);
v___y_3533_ = v___y_3554_;
v___y_3534_ = v___y_3556_;
v___y_3535_ = v___y_3557_;
v___y_3536_ = v___y_3558_;
v_result_3537_ = v_result_3444_;
v___y_3538_ = v_a_3445_;
v___y_3539_ = v_a_3446_;
v___y_3540_ = v_a_3447_;
v___y_3541_ = v_a_3448_;
goto v___jp_3532_;
}
else
{
v___y_3546_ = v___y_3554_;
v___y_3547_ = v___y_3556_;
v___y_3548_ = v___y_3557_;
v___y_3549_ = v___y_3558_;
v_val_3550_ = v_snd_3569_;
goto v___jp_3545_;
}
}
}
case 4:
{
lean_object* v_children_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; 
v_children_3572_ = lean_ctor_get(v_val_3559_, 1);
lean_inc_ref(v_children_3572_);
lean_dec_ref_known(v_val_3559_, 2);
v___x_3573_ = lean_box(0);
lean_inc_ref(v___y_3555_);
v___x_3574_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_3555_, v_children_3572_, v___x_3573_);
if (!lean_is_scalar(v___x_3574_))
{
lean_object* v_val_3575_; 
v_val_3575_ = lean_ctor_get(v___x_3574_, 0);
lean_inc(v_val_3575_);
lean_dec_ref_known(v___x_3574_, 1);
v___y_3546_ = v___y_3554_;
v___y_3547_ = v___y_3556_;
v___y_3548_ = v___y_3557_;
v___y_3549_ = v___y_3558_;
v_val_3550_ = v_val_3575_;
goto v___jp_3545_;
}
else
{
v___y_3533_ = v___y_3554_;
v___y_3534_ = v___y_3556_;
v___y_3535_ = v___y_3557_;
v___y_3536_ = v___y_3558_;
v_result_3537_ = v_result_3444_;
v___y_3538_ = v_a_3445_;
v___y_3539_ = v_a_3446_;
v___y_3540_ = v_a_3447_;
v___y_3541_ = v_a_3448_;
goto v___jp_3532_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_one_3616_; lean_object* v_n_3617_; lean_object* v_val_3619_; 
v_one_3616_ = lean_unsigned_to_nat(1u);
v_n_3617_ = lean_nat_sub(v_skip_3441_, v_one_3616_);
lean_dec(v_skip_3441_);
switch(lean_ptr_tag(v_c_3443_))
{
case 2:
{
lean_object* v___x_3634_; 
v___x_3634_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v_val_3619_ = v___x_3634_;
goto v___jp_3618_;
}
case 3:
{
lean_object* v___x_3635_; 
v___x_3635_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_3443_);
v_val_3619_ = v___x_3635_;
goto v___jp_3618_;
}
default: 
{
v_val_3619_ = v_c_3443_;
goto v___jp_3618_;
}
}
v___jp_3618_:
{
switch(lean_ptr_tag(v_val_3619_))
{
case 0:
{
lean_object* v_key_3620_; lean_object* v_child_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; 
v_key_3620_ = lean_ctor_get(v_val_3619_, 0);
lean_inc(v_key_3620_);
v_child_3621_ = lean_ctor_get(v_val_3619_, 1);
lean_inc_ref(v_child_3621_);
lean_dec_ref_known(v_val_3619_, 2);
v___x_3622_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_3620_);
lean_dec(v_key_3620_);
v___x_3623_ = lean_nat_add(v_n_3617_, v___x_3622_);
lean_dec(v___x_3622_);
lean_dec(v_n_3617_);
v_skip_3441_ = v___x_3623_;
v_c_3443_ = v_child_3621_;
goto _start;
}
case 1:
{
lean_object* v_children_3625_; lean_object* v___x_3626_; uint8_t v___x_3627_; 
v_children_3625_ = lean_ctor_get(v_val_3619_, 1);
lean_inc_ref(v_children_3625_);
lean_dec_ref_known(v_val_3619_, 2);
v___x_3626_ = lean_array_get_size(v_children_3625_);
v___x_3627_ = lean_nat_dec_lt(v_zero_3462_, v___x_3626_);
if (v___x_3627_ == 0)
{
lean_object* v___x_3628_; 
lean_dec_ref(v_children_3625_);
lean_dec(v_n_3617_);
lean_dec_ref(v_todo_3442_);
v___x_3628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3628_, 0, v_result_3444_);
return v___x_3628_;
}
else
{
size_t v___x_3629_; size_t v___x_3630_; lean_object* v___x_3631_; 
v___x_3629_ = ((size_t)0ULL);
v___x_3630_ = lean_usize_of_nat(v___x_3626_);
v___x_3631_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3617_, v_todo_3442_, v_children_3625_, v___x_3629_, v___x_3630_, v_result_3444_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
lean_dec_ref(v_children_3625_);
lean_dec(v_n_3617_);
return v___x_3631_;
}
}
case 4:
{
lean_object* v_children_3632_; lean_object* v___x_3633_; 
v_children_3632_ = lean_ctor_get(v_val_3619_, 1);
lean_inc_ref(v_children_3632_);
lean_dec_ref_known(v_val_3619_, 2);
v___x_3633_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3617_, v_todo_3442_, v_result_3444_, v_children_3632_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_);
lean_dec(v_n_3617_);
return v___x_3633_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
v___jp_3450_:
{
lean_object* v___x_3452_; lean_object* v___x_3453_; 
v___x_3452_ = l_Array_append___redArg(v_result_3444_, v___y_3451_);
lean_dec_ref(v___y_3451_);
v___x_3453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3453_, 0, v___x_3452_);
return v___x_3453_;
}
v___jp_3454_:
{
if (lean_ptr_tag(v_val_3455_) == 0)
{
lean_object* v___x_3456_; 
lean_dec_ref_known(v_val_3455_, 2);
v___x_3456_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_3451_ = v___x_3456_;
goto v___jp_3450_;
}
else
{
lean_object* v_vs_3457_; 
v_vs_3457_ = lean_ctor_get(v_val_3455_, 0);
lean_inc_ref(v_vs_3457_);
lean_dec_ref(v_val_3455_);
v___y_3451_ = v_vs_3457_;
goto v___jp_3450_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object* v_todo_3636_, lean_object* v_as_3637_, size_t v_i_3638_, size_t v_stop_3639_, lean_object* v_b_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
uint8_t v___x_3646_; 
v___x_3646_ = lean_usize_dec_eq(v_i_3638_, v_stop_3639_);
if (v___x_3646_ == 0)
{
lean_object* v___x_3647_; lean_object* v_fst_3648_; lean_object* v_snd_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3647_ = lean_array_uget_borrowed(v_as_3637_, v_i_3638_);
v_fst_3648_ = lean_ctor_get(v___x_3647_, 0);
v_snd_3649_ = lean_ctor_get(v___x_3647_, 1);
v___x_3650_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_3648_);
lean_inc(v_snd_3649_);
lean_inc_ref(v_todo_3636_);
v___x_3651_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3650_, v_todo_3636_, v_snd_3649_, v_b_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_);
if (lean_ptr_tag(v___x_3651_) == 0)
{
lean_object* v_a_3652_; size_t v___x_3653_; size_t v___x_3654_; 
v_a_3652_ = lean_ctor_get(v___x_3651_, 0);
lean_inc(v_a_3652_);
lean_dec_ref_known(v___x_3651_, 1);
v___x_3653_ = ((size_t)1ULL);
v___x_3654_ = lean_usize_add(v_i_3638_, v___x_3653_);
v_i_3638_ = v___x_3654_;
v_b_3640_ = v_a_3652_;
goto _start;
}
else
{
lean_dec_ref(v_todo_3636_);
return v___x_3651_;
}
}
else
{
lean_object* v___x_3656_; 
lean_dec_ref(v_todo_3636_);
v___x_3656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3656_, 0, v_b_3640_);
return v___x_3656_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg___boxed(lean_object* v_todo_3657_, lean_object* v_as_3658_, lean_object* v_i_3659_, lean_object* v_stop_3660_, lean_object* v_b_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_){
_start:
{
size_t v_i_boxed_3667_; size_t v_stop_boxed_3668_; lean_object* v_res_3669_; 
v_i_boxed_3667_ = lean_unbox_usize(v_i_3659_);
lean_dec(v_i_3659_);
v_stop_boxed_3668_ = lean_unbox_usize(v_stop_3660_);
lean_dec(v_stop_3660_);
v_res_3669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_3657_, v_as_3658_, v_i_boxed_3667_, v_stop_boxed_3668_, v_b_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_);
lean_dec(v___y_3665_);
lean_dec_ref(v___y_3664_);
lean_dec(v___y_3663_);
lean_dec_ref(v___y_3662_);
lean_dec_ref(v_as_3658_);
return v_res_3669_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg___boxed(lean_object* v_todo_3670_, lean_object* v_as_3671_, lean_object* v_i_3672_, lean_object* v_stop_3673_, lean_object* v_b_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_){
_start:
{
size_t v_i_boxed_3680_; size_t v_stop_boxed_3681_; lean_object* v_res_3682_; 
v_i_boxed_3680_ = lean_unbox_usize(v_i_3672_);
lean_dec(v_i_3672_);
v_stop_boxed_3681_ = lean_unbox_usize(v_stop_3673_);
lean_dec(v_stop_3673_);
v_res_3682_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3670_, v_as_3671_, v_i_boxed_3680_, v_stop_boxed_3681_, v_b_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec_ref(v_as_3671_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg___boxed(lean_object* v_n_3683_, lean_object* v_todo_3684_, lean_object* v_as_3685_, lean_object* v_i_3686_, lean_object* v_stop_3687_, lean_object* v_b_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_){
_start:
{
size_t v_i_boxed_3694_; size_t v_stop_boxed_3695_; lean_object* v_res_3696_; 
v_i_boxed_3694_ = lean_unbox_usize(v_i_3686_);
lean_dec(v_i_3686_);
v_stop_boxed_3695_ = lean_unbox_usize(v_stop_3687_);
lean_dec(v_stop_3687_);
v_res_3696_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_3683_, v_todo_3684_, v_as_3685_, v_i_boxed_3694_, v_stop_boxed_3695_, v_b_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_);
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
lean_dec_ref(v_as_3685_);
lean_dec(v_n_3683_);
return v_res_3696_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg___boxed(lean_object* v_n_3697_, lean_object* v_todo_3698_, lean_object* v_as_3699_, lean_object* v_i_3700_, lean_object* v_stop_3701_, lean_object* v_b_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_){
_start:
{
size_t v_i_boxed_3708_; size_t v_stop_boxed_3709_; lean_object* v_res_3710_; 
v_i_boxed_3708_ = lean_unbox_usize(v_i_3700_);
lean_dec(v_i_3700_);
v_stop_boxed_3709_ = lean_unbox_usize(v_stop_3701_);
lean_dec(v_stop_3701_);
v_res_3710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3697_, v_todo_3698_, v_as_3699_, v_i_boxed_3708_, v_stop_boxed_3709_, v_b_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_);
lean_dec(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
lean_dec_ref(v_as_3699_);
lean_dec(v_n_3697_);
return v_res_3710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg___boxed(lean_object* v_todo_3711_, lean_object* v_init_3712_, lean_object* v_cs_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_){
_start:
{
lean_object* v_res_3719_; 
v_res_3719_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_todo_3711_, v_init_3712_, v_cs_3713_, v___y_3714_, v___y_3715_, v___y_3716_, v___y_3717_);
lean_dec(v___y_3717_);
lean_dec_ref(v___y_3716_);
lean_dec(v___y_3715_);
lean_dec_ref(v___y_3714_);
return v_res_3719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg___boxed(lean_object* v_n_3720_, lean_object* v_todo_3721_, lean_object* v_init_3722_, lean_object* v_cs_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_){
_start:
{
lean_object* v_res_3729_; 
v_res_3729_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3720_, v_todo_3721_, v_init_3722_, v_cs_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_);
lean_dec(v___y_3727_);
lean_dec_ref(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec_ref(v___y_3724_);
lean_dec(v_n_3720_);
return v_res_3729_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg___boxed(lean_object* v_cs_3730_, lean_object* v_todo_3731_, lean_object* v_init_3732_, lean_object* v_x_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_){
_start:
{
lean_object* v_res_3739_; 
v_res_3739_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_3730_, v_todo_3731_, v_init_3732_, v_x_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
lean_dec(v___y_3737_);
lean_dec_ref(v___y_3736_);
lean_dec(v___y_3735_);
lean_dec_ref(v___y_3734_);
lean_dec_ref(v_cs_3730_);
return v_res_3739_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_cs_3740_, lean_object* v_todo_3741_, lean_object* v_init_3742_, lean_object* v_x_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_){
_start:
{
lean_object* v_res_3749_; 
v_res_3749_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_3740_, v_todo_3741_, v_init_3742_, v_x_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
lean_dec(v___y_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v_cs_3740_);
return v_res_3749_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg___boxed(lean_object* v_cs_3750_, lean_object* v_n_3751_, lean_object* v_todo_3752_, lean_object* v_init_3753_, lean_object* v_x_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v_res_3760_; 
v_res_3760_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_3750_, v_n_3751_, v_todo_3752_, v_init_3753_, v_x_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_);
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec(v_n_3751_);
lean_dec_ref(v_cs_3750_);
return v_res_3760_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg___boxed(lean_object* v_cs_3761_, lean_object* v_n_3762_, lean_object* v_todo_3763_, lean_object* v_init_3764_, lean_object* v_x_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_){
_start:
{
lean_object* v_res_3771_; 
v_res_3771_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_3761_, v_n_3762_, v_todo_3763_, v_init_3764_, v_x_3765_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_);
lean_dec(v___y_3769_);
lean_dec_ref(v___y_3768_);
lean_dec(v___y_3767_);
lean_dec_ref(v___y_3766_);
lean_dec(v_n_3762_);
lean_dec_ref(v_cs_3761_);
return v_res_3771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg___boxed(lean_object* v___x_3772_, lean_object* v_k_3773_, lean_object* v_todo_3774_, lean_object* v_range_3775_, lean_object* v_b_3776_, lean_object* v_i_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_){
_start:
{
lean_object* v_res_3783_; 
v_res_3783_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v___x_3772_, v_k_3773_, v_todo_3774_, v_range_3775_, v_b_3776_, v_i_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
lean_dec(v___y_3781_);
lean_dec_ref(v___y_3780_);
lean_dec(v___y_3779_);
lean_dec_ref(v___y_3778_);
lean_dec(v_i_3777_);
lean_dec_ref(v_range_3775_);
lean_dec(v_k_3773_);
lean_dec_ref(v___x_3772_);
return v_res_3783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v___x_3784_, lean_object* v_k_3785_, lean_object* v_todo_3786_, lean_object* v_range_3787_, lean_object* v_b_3788_, lean_object* v_i_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_){
_start:
{
lean_object* v_res_3795_; 
v_res_3795_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_3784_, v_k_3785_, v_todo_3786_, v_range_3787_, v_b_3788_, v_i_3789_, v___y_3790_, v___y_3791_, v___y_3792_, v___y_3793_);
lean_dec(v___y_3793_);
lean_dec_ref(v___y_3792_);
lean_dec(v___y_3791_);
lean_dec_ref(v___y_3790_);
lean_dec_ref(v_range_3787_);
lean_dec(v_k_3785_);
lean_dec_ref(v___x_3784_);
return v_res_3795_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg___boxed(lean_object* v___x_3796_, lean_object* v_k_3797_, lean_object* v_n_3798_, lean_object* v_todo_3799_, lean_object* v_range_3800_, lean_object* v_b_3801_, lean_object* v_i_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_){
_start:
{
lean_object* v_res_3808_; 
v_res_3808_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v___x_3796_, v_k_3797_, v_n_3798_, v_todo_3799_, v_range_3800_, v_b_3801_, v_i_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
lean_dec(v___y_3804_);
lean_dec_ref(v___y_3803_);
lean_dec(v_i_3802_);
lean_dec_ref(v_range_3800_);
lean_dec(v_n_3798_);
lean_dec(v_k_3797_);
lean_dec_ref(v___x_3796_);
return v_res_3808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v___x_3809_, lean_object* v_k_3810_, lean_object* v_n_3811_, lean_object* v_todo_3812_, lean_object* v_range_3813_, lean_object* v_b_3814_, lean_object* v_i_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_){
_start:
{
lean_object* v_res_3821_; 
v_res_3821_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_3809_, v_k_3810_, v_n_3811_, v_todo_3812_, v_range_3813_, v_b_3814_, v_i_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_);
lean_dec(v___y_3819_);
lean_dec_ref(v___y_3818_);
lean_dec(v___y_3817_);
lean_dec_ref(v___y_3816_);
lean_dec_ref(v_range_3813_);
lean_dec(v_n_3811_);
lean_dec(v_k_3810_);
lean_dec_ref(v___x_3809_);
return v_res_3821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg___boxed(lean_object* v_skip_3822_, lean_object* v_todo_3823_, lean_object* v_c_3824_, lean_object* v_result_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_){
_start:
{
lean_object* v_res_3831_; 
v_res_3831_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_3822_, v_todo_3823_, v_c_3824_, v_result_3825_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_);
lean_dec(v_a_3829_);
lean_dec_ref(v_a_3828_);
lean_dec(v_a_3827_);
lean_dec_ref(v_a_3826_);
return v_res_3831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object* v_00_u03b1_3832_, lean_object* v_skip_3833_, lean_object* v_todo_3834_, lean_object* v_c_3835_, lean_object* v_result_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_){
_start:
{
lean_object* v___x_3842_; 
v___x_3842_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_3833_, v_todo_3834_, v_c_3835_, v_result_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_);
return v___x_3842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object* v_00_u03b1_3843_, lean_object* v_skip_3844_, lean_object* v_todo_3845_, lean_object* v_c_3846_, lean_object* v_result_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_){
_start:
{
lean_object* v_res_3853_; 
v_res_3853_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(v_00_u03b1_3843_, v_skip_3844_, v_todo_3845_, v_c_3846_, v_result_3847_, v_a_3848_, v_a_3849_, v_a_3850_, v_a_3851_);
lean_dec(v_a_3851_);
lean_dec_ref(v_a_3850_);
lean_dec(v_a_3849_);
lean_dec_ref(v_a_3848_);
return v_res_3853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object* v_00_u03b1_3854_, lean_object* v_todo_3855_, lean_object* v_as_3856_, size_t v_i_3857_, size_t v_stop_3858_, lean_object* v_b_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_){
_start:
{
lean_object* v___x_3865_; 
v___x_3865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3855_, v_as_3856_, v_i_3857_, v_stop_3858_, v_b_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object* v_00_u03b1_3866_, lean_object* v_todo_3867_, lean_object* v_as_3868_, lean_object* v_i_3869_, lean_object* v_stop_3870_, lean_object* v_b_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_){
_start:
{
size_t v_i_boxed_3877_; size_t v_stop_boxed_3878_; lean_object* v_res_3879_; 
v_i_boxed_3877_ = lean_unbox_usize(v_i_3869_);
lean_dec(v_i_3869_);
v_stop_boxed_3878_ = lean_unbox_usize(v_stop_3870_);
lean_dec(v_stop_3870_);
v_res_3879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(v_00_u03b1_3866_, v_todo_3867_, v_as_3868_, v_i_boxed_3877_, v_stop_boxed_3878_, v_b_3871_, v___y_3872_, v___y_3873_, v___y_3874_, v___y_3875_);
lean_dec(v___y_3875_);
lean_dec_ref(v___y_3874_);
lean_dec(v___y_3873_);
lean_dec_ref(v___y_3872_);
lean_dec_ref(v_as_3868_);
return v_res_3879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object* v_00_u03b1_3880_, lean_object* v_todo_3881_, lean_object* v_init_3882_, lean_object* v_cs_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_){
_start:
{
lean_object* v___x_3889_; 
v___x_3889_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_todo_3881_, v_init_3882_, v_cs_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_);
return v___x_3889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object* v_00_u03b1_3890_, lean_object* v_todo_3891_, lean_object* v_init_3892_, lean_object* v_cs_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_){
_start:
{
lean_object* v_res_3899_; 
v_res_3899_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(v_00_u03b1_3890_, v_todo_3891_, v_init_3892_, v_cs_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec(v___y_3895_);
lean_dec_ref(v___y_3894_);
return v_res_3899_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(lean_object* v_00_u03b1_3900_, lean_object* v_n_3901_, lean_object* v_todo_3902_, lean_object* v_as_3903_, size_t v_i_3904_, size_t v_stop_3905_, lean_object* v_b_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___redArg(v_n_3901_, v_todo_3902_, v_as_3903_, v_i_3904_, v_stop_3905_, v_b_3906_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2___boxed(lean_object* v_00_u03b1_3913_, lean_object* v_n_3914_, lean_object* v_todo_3915_, lean_object* v_as_3916_, lean_object* v_i_3917_, lean_object* v_stop_3918_, lean_object* v_b_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_){
_start:
{
size_t v_i_boxed_3925_; size_t v_stop_boxed_3926_; lean_object* v_res_3927_; 
v_i_boxed_3925_ = lean_unbox_usize(v_i_3917_);
lean_dec(v_i_3917_);
v_stop_boxed_3926_ = lean_unbox_usize(v_stop_3918_);
lean_dec(v_stop_3918_);
v_res_3927_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2(v_00_u03b1_3913_, v_n_3914_, v_todo_3915_, v_as_3916_, v_i_boxed_3925_, v_stop_boxed_3926_, v_b_3919_, v___y_3920_, v___y_3921_, v___y_3922_, v___y_3923_);
lean_dec(v___y_3923_);
lean_dec_ref(v___y_3922_);
lean_dec(v___y_3921_);
lean_dec_ref(v___y_3920_);
lean_dec_ref(v_as_3916_);
lean_dec(v_n_3914_);
return v_res_3927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(lean_object* v_00_u03b1_3928_, lean_object* v_n_3929_, lean_object* v_todo_3930_, lean_object* v_init_3931_, lean_object* v_cs_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_){
_start:
{
lean_object* v___x_3938_; 
v___x_3938_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___redArg(v_n_3929_, v_todo_3930_, v_init_3931_, v_cs_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_);
return v___x_3938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3___boxed(lean_object* v_00_u03b1_3939_, lean_object* v_n_3940_, lean_object* v_todo_3941_, lean_object* v_init_3942_, lean_object* v_cs_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_){
_start:
{
lean_object* v_res_3949_; 
v_res_3949_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3(v_00_u03b1_3939_, v_n_3940_, v_todo_3941_, v_init_3942_, v_cs_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_);
lean_dec(v___y_3947_);
lean_dec_ref(v___y_3946_);
lean_dec(v___y_3945_);
lean_dec_ref(v___y_3944_);
lean_dec(v_n_3940_);
return v_res_3949_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object* v_00_u03b1_3950_, lean_object* v_todo_3951_, lean_object* v_as_3952_, size_t v_i_3953_, size_t v_stop_3954_, lean_object* v_b_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_){
_start:
{
lean_object* v___x_3961_; 
v___x_3961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_3951_, v_as_3952_, v_i_3953_, v_stop_3954_, v_b_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_);
return v___x_3961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3962_, lean_object* v_todo_3963_, lean_object* v_as_3964_, lean_object* v_i_3965_, lean_object* v_stop_3966_, lean_object* v_b_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_){
_start:
{
size_t v_i_boxed_3973_; size_t v_stop_boxed_3974_; lean_object* v_res_3975_; 
v_i_boxed_3973_ = lean_unbox_usize(v_i_3965_);
lean_dec(v_i_3965_);
v_stop_boxed_3974_ = lean_unbox_usize(v_stop_3966_);
lean_dec(v_stop_3966_);
v_res_3975_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(v_00_u03b1_3962_, v_todo_3963_, v_as_3964_, v_i_boxed_3973_, v_stop_boxed_3974_, v_b_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_);
lean_dec(v___y_3971_);
lean_dec_ref(v___y_3970_);
lean_dec(v___y_3969_);
lean_dec_ref(v___y_3968_);
lean_dec_ref(v_as_3964_);
return v_res_3975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object* v_00_u03b1_3976_, lean_object* v___x_3977_, lean_object* v_k_3978_, lean_object* v_todo_3979_, lean_object* v_range_3980_, lean_object* v_b_3981_, lean_object* v_i_3982_, lean_object* v_hs_3983_, lean_object* v_hl_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_){
_start:
{
lean_object* v___x_3990_; 
v___x_3990_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v___x_3977_, v_k_3978_, v_todo_3979_, v_range_3980_, v_b_3981_, v_i_3982_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_);
return v___x_3990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3991_, lean_object* v___x_3992_, lean_object* v_k_3993_, lean_object* v_todo_3994_, lean_object* v_range_3995_, lean_object* v_b_3996_, lean_object* v_i_3997_, lean_object* v_hs_3998_, lean_object* v_hl_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_){
_start:
{
lean_object* v_res_4005_; 
v_res_4005_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(v_00_u03b1_3991_, v___x_3992_, v_k_3993_, v_todo_3994_, v_range_3995_, v_b_3996_, v_i_3997_, v_hs_3998_, v_hl_3999_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_);
lean_dec(v___y_4003_);
lean_dec_ref(v___y_4002_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_4000_);
lean_dec(v_i_3997_);
lean_dec_ref(v_range_3995_);
lean_dec(v_k_3993_);
lean_dec_ref(v___x_3992_);
return v_res_4005_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(lean_object* v_00_u03b1_4006_, lean_object* v_cs_4007_, lean_object* v_todo_4008_, lean_object* v_init_4009_, lean_object* v_x_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_){
_start:
{
lean_object* v___x_4016_; 
v___x_4016_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___redArg(v_cs_4007_, v_todo_4008_, v_init_4009_, v_x_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
return v___x_4016_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4017_, lean_object* v_cs_4018_, lean_object* v_todo_4019_, lean_object* v_init_4020_, lean_object* v_x_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_){
_start:
{
lean_object* v_res_4027_; 
v_res_4027_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3(v_00_u03b1_4017_, v_cs_4018_, v_todo_4019_, v_init_4020_, v_x_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
lean_dec(v___y_4025_);
lean_dec_ref(v___y_4024_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec_ref(v_cs_4018_);
return v_res_4027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(lean_object* v_00_u03b1_4028_, lean_object* v_n_4029_, lean_object* v_todo_4030_, lean_object* v_as_4031_, size_t v_i_4032_, size_t v_stop_4033_, lean_object* v_b_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_){
_start:
{
lean_object* v___x_4040_; 
v___x_4040_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___redArg(v_n_4029_, v_todo_4030_, v_as_4031_, v_i_4032_, v_stop_4033_, v_b_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_);
return v___x_4040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5___boxed(lean_object* v_00_u03b1_4041_, lean_object* v_n_4042_, lean_object* v_todo_4043_, lean_object* v_as_4044_, lean_object* v_i_4045_, lean_object* v_stop_4046_, lean_object* v_b_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_){
_start:
{
size_t v_i_boxed_4053_; size_t v_stop_boxed_4054_; lean_object* v_res_4055_; 
v_i_boxed_4053_ = lean_unbox_usize(v_i_4045_);
lean_dec(v_i_4045_);
v_stop_boxed_4054_ = lean_unbox_usize(v_stop_4046_);
lean_dec(v_stop_4046_);
v_res_4055_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__2_spec__5(v_00_u03b1_4041_, v_n_4042_, v_todo_4043_, v_as_4044_, v_i_boxed_4053_, v_stop_boxed_4054_, v_b_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_);
lean_dec(v___y_4051_);
lean_dec_ref(v___y_4050_);
lean_dec(v___y_4049_);
lean_dec_ref(v___y_4048_);
lean_dec_ref(v_as_4044_);
lean_dec(v_n_4042_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(lean_object* v_00_u03b1_4056_, lean_object* v___x_4057_, lean_object* v_k_4058_, lean_object* v_n_4059_, lean_object* v_todo_4060_, lean_object* v_range_4061_, lean_object* v_b_4062_, lean_object* v_i_4063_, lean_object* v_hs_4064_, lean_object* v_hl_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_){
_start:
{
lean_object* v___x_4071_; 
v___x_4071_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___redArg(v___x_4057_, v_k_4058_, v_n_4059_, v_todo_4060_, v_range_4061_, v_b_4062_, v_i_4063_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
return v___x_4071_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7___boxed(lean_object* v_00_u03b1_4072_, lean_object* v___x_4073_, lean_object* v_k_4074_, lean_object* v_n_4075_, lean_object* v_todo_4076_, lean_object* v_range_4077_, lean_object* v_b_4078_, lean_object* v_i_4079_, lean_object* v_hs_4080_, lean_object* v_hl_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7(v_00_u03b1_4072_, v___x_4073_, v_k_4074_, v_n_4075_, v_todo_4076_, v_range_4077_, v_b_4078_, v_i_4079_, v_hs_4080_, v_hl_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_);
lean_dec(v___y_4085_);
lean_dec_ref(v___y_4084_);
lean_dec(v___y_4083_);
lean_dec_ref(v___y_4082_);
lean_dec(v_i_4079_);
lean_dec_ref(v_range_4077_);
lean_dec(v_n_4075_);
lean_dec(v_k_4074_);
lean_dec_ref(v___x_4073_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(lean_object* v_00_u03b1_4088_, lean_object* v_cs_4089_, lean_object* v_n_4090_, lean_object* v_todo_4091_, lean_object* v_init_4092_, lean_object* v_x_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_){
_start:
{
lean_object* v___x_4099_; 
v___x_4099_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___redArg(v_cs_4089_, v_n_4090_, v_todo_4091_, v_init_4092_, v_x_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_);
return v___x_4099_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8___boxed(lean_object* v_00_u03b1_4100_, lean_object* v_cs_4101_, lean_object* v_n_4102_, lean_object* v_todo_4103_, lean_object* v_init_4104_, lean_object* v_x_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_){
_start:
{
lean_object* v_res_4111_; 
v_res_4111_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8(v_00_u03b1_4100_, v_cs_4101_, v_n_4102_, v_todo_4103_, v_init_4104_, v_x_4105_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_);
lean_dec(v___y_4109_);
lean_dec_ref(v___y_4108_);
lean_dec(v___y_4107_);
lean_dec_ref(v___y_4106_);
lean_dec(v_n_4102_);
lean_dec_ref(v_cs_4101_);
return v_res_4111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_4112_, lean_object* v___x_4113_, lean_object* v_k_4114_, lean_object* v_todo_4115_, lean_object* v_range_4116_, lean_object* v_b_4117_, lean_object* v_i_4118_, lean_object* v_hs_4119_, lean_object* v_hl_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_){
_start:
{
lean_object* v___x_4126_; 
v___x_4126_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___redArg(v___x_4113_, v_k_4114_, v_todo_4115_, v_range_4116_, v_b_4117_, v_i_4118_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
return v___x_4126_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4127_, lean_object* v___x_4128_, lean_object* v_k_4129_, lean_object* v_todo_4130_, lean_object* v_range_4131_, lean_object* v_b_4132_, lean_object* v_i_4133_, lean_object* v_hs_4134_, lean_object* v_hl_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_){
_start:
{
lean_object* v_res_4141_; 
v_res_4141_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2_spec__3(v_00_u03b1_4127_, v___x_4128_, v_k_4129_, v_todo_4130_, v_range_4131_, v_b_4132_, v_i_4133_, v_hs_4134_, v_hl_4135_, v___y_4136_, v___y_4137_, v___y_4138_, v___y_4139_);
lean_dec(v___y_4139_);
lean_dec_ref(v___y_4138_);
lean_dec(v___y_4137_);
lean_dec_ref(v___y_4136_);
lean_dec_ref(v_range_4131_);
lean_dec(v_k_4129_);
lean_dec_ref(v___x_4128_);
return v_res_4141_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_4142_, lean_object* v_cs_4143_, lean_object* v_todo_4144_, lean_object* v_init_4145_, lean_object* v_x_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_){
_start:
{
lean_object* v___x_4152_; 
v___x_4152_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___redArg(v_cs_4143_, v_todo_4144_, v_init_4145_, v_x_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_4153_, lean_object* v_cs_4154_, lean_object* v_todo_4155_, lean_object* v_init_4156_, lean_object* v_x_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_){
_start:
{
lean_object* v_res_4163_; 
v_res_4163_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__3_spec__5(v_00_u03b1_4153_, v_cs_4154_, v_todo_4155_, v_init_4156_, v_x_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec_ref(v_cs_4154_);
return v_res_4163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_4164_, lean_object* v___x_4165_, lean_object* v_k_4166_, lean_object* v_n_4167_, lean_object* v_todo_4168_, lean_object* v_range_4169_, lean_object* v_b_4170_, lean_object* v_i_4171_, lean_object* v_hs_4172_, lean_object* v_hl_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_){
_start:
{
lean_object* v___x_4179_; 
v___x_4179_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___redArg(v___x_4165_, v_k_4166_, v_n_4167_, v_todo_4168_, v_range_4169_, v_b_4170_, v_i_4171_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_);
return v___x_4179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b1_4180_, lean_object* v___x_4181_, lean_object* v_k_4182_, lean_object* v_n_4183_, lean_object* v_todo_4184_, lean_object* v_range_4185_, lean_object* v_b_4186_, lean_object* v_i_4187_, lean_object* v_hs_4188_, lean_object* v_hl_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
lean_object* v_res_4195_; 
v_res_4195_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__7_spec__10(v_00_u03b1_4180_, v___x_4181_, v_k_4182_, v_n_4183_, v_todo_4184_, v_range_4185_, v_b_4186_, v_i_4187_, v_hs_4188_, v_hl_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_);
lean_dec(v___y_4193_);
lean_dec_ref(v___y_4192_);
lean_dec(v___y_4191_);
lean_dec_ref(v___y_4190_);
lean_dec_ref(v_range_4185_);
lean_dec(v_n_4183_);
lean_dec(v_k_4182_);
lean_dec_ref(v___x_4181_);
return v_res_4195_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(lean_object* v_00_u03b1_4196_, lean_object* v_cs_4197_, lean_object* v_n_4198_, lean_object* v_todo_4199_, lean_object* v_init_4200_, lean_object* v_x_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_){
_start:
{
lean_object* v___x_4207_; 
v___x_4207_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___redArg(v_cs_4197_, v_n_4198_, v_todo_4199_, v_init_4200_, v_x_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_);
return v___x_4207_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12___boxed(lean_object* v_00_u03b1_4208_, lean_object* v_cs_4209_, lean_object* v_n_4210_, lean_object* v_todo_4211_, lean_object* v_init_4212_, lean_object* v_x_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_){
_start:
{
lean_object* v_res_4219_; 
v_res_4219_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__3_spec__8_spec__12(v_00_u03b1_4208_, v_cs_4209_, v_n_4210_, v_todo_4211_, v_init_4212_, v_x_4213_, v___y_4214_, v___y_4215_, v___y_4216_, v___y_4217_);
lean_dec(v___y_4217_);
lean_dec_ref(v___y_4216_);
lean_dec(v___y_4215_);
lean_dec_ref(v___y_4214_);
lean_dec(v_n_4210_);
lean_dec_ref(v_cs_4209_);
return v_res_4219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(lean_object* v_result_4220_, lean_object* v_k_4221_, lean_object* v_c_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_, lean_object* v___y_4225_, lean_object* v___y_4226_){
_start:
{
lean_object* v___x_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; 
v___x_4228_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_4221_);
v___x_4229_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_4230_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_4228_, v___x_4229_, v_c_4222_, v_result_4220_, v___y_4223_, v___y_4224_, v___y_4225_, v___y_4226_);
return v___x_4230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed(lean_object* v_result_4231_, lean_object* v_k_4232_, lean_object* v_c_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(v_result_4231_, v_k_4232_, v_c_4233_, v___y_4234_, v___y_4235_, v___y_4236_, v___y_4237_);
lean_dec(v___y_4237_);
lean_dec_ref(v___y_4236_);
lean_dec(v___y_4235_);
lean_dec_ref(v___y_4234_);
lean_dec(v_k_4232_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(lean_object* v_f_4240_, lean_object* v_keys_4241_, lean_object* v_vals_4242_, lean_object* v_i_4243_, lean_object* v_acc_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_){
_start:
{
lean_object* v___x_4250_; uint8_t v___x_4251_; 
v___x_4250_ = lean_array_get_size(v_keys_4241_);
v___x_4251_ = lean_nat_dec_lt(v_i_4243_, v___x_4250_);
if (v___x_4251_ == 0)
{
lean_object* v___x_4252_; 
lean_dec(v_i_4243_);
lean_dec_ref(v_f_4240_);
v___x_4252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4252_, 0, v_acc_4244_);
return v___x_4252_;
}
else
{
lean_object* v_k_4253_; lean_object* v_v_4254_; lean_object* v___x_4255_; 
v_k_4253_ = lean_array_fget_borrowed(v_keys_4241_, v_i_4243_);
v_v_4254_ = lean_array_fget_borrowed(v_vals_4242_, v_i_4243_);
lean_inc_ref(v_f_4240_);
lean_inc(v___y_4248_);
lean_inc_ref(v___y_4247_);
lean_inc(v___y_4246_);
lean_inc_ref(v___y_4245_);
lean_inc(v_v_4254_);
lean_inc(v_k_4253_);
v___x_4255_ = lean_apply_8(v_f_4240_, v_acc_4244_, v_k_4253_, v_v_4254_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_, lean_box(0));
if (lean_ptr_tag(v___x_4255_) == 0)
{
lean_object* v_a_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v_a_4256_ = lean_ctor_get(v___x_4255_, 0);
lean_inc(v_a_4256_);
lean_dec_ref_known(v___x_4255_, 1);
v___x_4257_ = lean_unsigned_to_nat(1u);
v___x_4258_ = lean_nat_add(v_i_4243_, v___x_4257_);
lean_dec(v_i_4243_);
v_i_4243_ = v___x_4258_;
v_acc_4244_ = v_a_4256_;
goto _start;
}
else
{
lean_dec(v_i_4243_);
lean_dec_ref(v_f_4240_);
return v___x_4255_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_4260_, lean_object* v_keys_4261_, lean_object* v_vals_4262_, lean_object* v_i_4263_, lean_object* v_acc_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_, lean_object* v___y_4269_){
_start:
{
lean_object* v_res_4270_; 
v_res_4270_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4260_, v_keys_4261_, v_vals_4262_, v_i_4263_, v_acc_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
lean_dec(v___y_4268_);
lean_dec_ref(v___y_4267_);
lean_dec(v___y_4266_);
lean_dec_ref(v___y_4265_);
lean_dec_ref(v_vals_4262_);
lean_dec_ref(v_keys_4261_);
return v_res_4270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4271_, lean_object* v_as_4272_, size_t v_i_4273_, size_t v_stop_4274_, lean_object* v_b_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_){
_start:
{
lean_object* v_a_4282_; lean_object* v___y_4287_; uint8_t v___x_4289_; 
v___x_4289_ = lean_usize_dec_eq(v_i_4273_, v_stop_4274_);
if (v___x_4289_ == 0)
{
lean_object* v___x_4290_; 
v___x_4290_ = lean_array_uget_borrowed(v_as_4272_, v_i_4273_);
switch(lean_obj_tag(v___x_4290_))
{
case 0:
{
lean_object* v_key_4291_; lean_object* v_val_4292_; lean_object* v___x_4293_; 
v_key_4291_ = lean_ctor_get(v___x_4290_, 0);
v_val_4292_ = lean_ctor_get(v___x_4290_, 1);
lean_inc_ref(v_f_4271_);
lean_inc(v___y_4279_);
lean_inc_ref(v___y_4278_);
lean_inc(v___y_4277_);
lean_inc_ref(v___y_4276_);
lean_inc(v_val_4292_);
lean_inc(v_key_4291_);
v___x_4293_ = lean_apply_8(v_f_4271_, v_b_4275_, v_key_4291_, v_val_4292_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, lean_box(0));
v___y_4287_ = v___x_4293_;
goto v___jp_4286_;
}
case 1:
{
lean_object* v_node_4294_; lean_object* v___x_4295_; 
v_node_4294_ = lean_ctor_get(v___x_4290_, 0);
lean_inc(v_node_4294_);
lean_inc_ref(v_f_4271_);
v___x_4295_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4271_, v_node_4294_, v_b_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_);
v___y_4287_ = v___x_4295_;
goto v___jp_4286_;
}
case 2:
{
v_a_4282_ = v_b_4275_;
goto v___jp_4281_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4296_; 
lean_dec_ref(v_f_4271_);
v___x_4296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4296_, 0, v_b_4275_);
return v___x_4296_;
}
v___jp_4281_:
{
size_t v___x_4283_; size_t v___x_4284_; 
v___x_4283_ = ((size_t)1ULL);
v___x_4284_ = lean_usize_add(v_i_4273_, v___x_4283_);
v_i_4273_ = v___x_4284_;
v_b_4275_ = v_a_4282_;
goto _start;
}
v___jp_4286_:
{
if (lean_ptr_tag(v___y_4287_) == 0)
{
lean_object* v_a_4288_; 
v_a_4288_ = lean_ctor_get(v___y_4287_, 0);
lean_inc(v_a_4288_);
lean_dec_ref_known(v___y_4287_, 1);
v_a_4282_ = v_a_4288_;
goto v___jp_4281_;
}
else
{
lean_dec_ref(v_f_4271_);
return v___y_4287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(lean_object* v_f_4297_, lean_object* v_x_4298_, lean_object* v_x_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_){
_start:
{
if (lean_ptr_tag(v_x_4298_) == 0)
{
lean_object* v_es_4305_; lean_object* v___x_4307_; uint8_t v_isShared_4308_; uint8_t v_isSharedCheck_4318_; 
v_es_4305_ = lean_ctor_get(v_x_4298_, 0);
v_isSharedCheck_4318_ = !lean_is_exclusive(v_x_4298_);
if (v_isSharedCheck_4318_ == 0)
{
v___x_4307_ = v_x_4298_;
v_isShared_4308_ = v_isSharedCheck_4318_;
goto v_resetjp_4306_;
}
else
{
lean_inc(v_es_4305_);
lean_dec(v_x_4298_);
v___x_4307_ = lean_box(0);
v_isShared_4308_ = v_isSharedCheck_4318_;
goto v_resetjp_4306_;
}
v_resetjp_4306_:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; uint8_t v___x_4311_; 
v___x_4309_ = lean_unsigned_to_nat(0u);
v___x_4310_ = lean_array_get_size(v_es_4305_);
v___x_4311_ = lean_nat_dec_lt(v___x_4309_, v___x_4310_);
if (v___x_4311_ == 0)
{
lean_object* v___x_4313_; 
lean_dec_ref(v_es_4305_);
lean_dec_ref(v_f_4297_);
if (v_isShared_4308_ == 0)
{
lean_ctor_set(v___x_4307_, 0, v_x_4299_);
v___x_4313_ = v___x_4307_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v_x_4299_);
v___x_4313_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
return v___x_4313_;
}
}
else
{
size_t v___x_4315_; size_t v___x_4316_; lean_object* v___x_4317_; 
lean_del_object(v___x_4307_);
v___x_4315_ = ((size_t)0ULL);
v___x_4316_ = lean_usize_of_nat(v___x_4310_);
v___x_4317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4297_, v_es_4305_, v___x_4315_, v___x_4316_, v_x_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_);
lean_dec_ref(v_es_4305_);
return v___x_4317_;
}
}
}
else
{
lean_object* v_ks_4319_; lean_object* v_vs_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; 
v_ks_4319_ = lean_ctor_get(v_x_4298_, 0);
lean_inc_ref(v_ks_4319_);
v_vs_4320_ = lean_ctor_get(v_x_4298_, 1);
lean_inc_ref(v_vs_4320_);
lean_dec_ref_known(v_x_4298_, 2);
v___x_4321_ = lean_unsigned_to_nat(0u);
v___x_4322_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4297_, v_ks_4319_, v_vs_4320_, v___x_4321_, v_x_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_);
lean_dec_ref(v_vs_4320_);
lean_dec_ref(v_ks_4319_);
return v___x_4322_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg___boxed(lean_object* v_f_4323_, lean_object* v_x_4324_, lean_object* v_x_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_){
_start:
{
lean_object* v_res_4331_; 
v_res_4331_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4323_, v_x_4324_, v_x_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_);
lean_dec(v___y_4329_);
lean_dec_ref(v___y_4328_);
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
return v_res_4331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_4332_, lean_object* v_as_4333_, lean_object* v_i_4334_, lean_object* v_stop_4335_, lean_object* v_b_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_){
_start:
{
size_t v_i_boxed_4342_; size_t v_stop_boxed_4343_; lean_object* v_res_4344_; 
v_i_boxed_4342_ = lean_unbox_usize(v_i_4334_);
lean_dec(v_i_4334_);
v_stop_boxed_4343_ = lean_unbox_usize(v_stop_4335_);
lean_dec(v_stop_4335_);
v_res_4344_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4332_, v_as_4333_, v_i_boxed_4342_, v_stop_boxed_4343_, v_b_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_);
lean_dec(v___y_4340_);
lean_dec_ref(v___y_4339_);
lean_dec(v___y_4338_);
lean_dec_ref(v___y_4337_);
lean_dec_ref(v_as_4333_);
return v_res_4344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(lean_object* v_e_4345_, uint8_t v___x_4346_, lean_object* v___f_4347_, lean_object* v_d_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_){
_start:
{
uint8_t v___x_4354_; lean_object* v___x_4355_; 
v___x_4354_ = 0;
v___x_4355_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_4345_, v___x_4354_, v___x_4346_, v___y_4349_, v___y_4350_, v___y_4351_, v___y_4352_);
if (lean_ptr_tag(v___x_4355_) == 0)
{
lean_object* v_a_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4372_; 
v_a_4356_ = lean_ctor_get(v___x_4355_, 0);
v_isSharedCheck_4372_ = !lean_is_exclusive(v___x_4355_);
if (v_isSharedCheck_4372_ == 0)
{
v___x_4358_ = v___x_4355_;
v_isShared_4359_ = v_isSharedCheck_4372_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_a_4356_);
lean_dec(v___x_4355_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4372_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v_fst_4360_; 
v_fst_4360_ = lean_ctor_get(v_a_4356_, 0);
lean_inc(v_fst_4360_);
if (lean_obj_tag(v_fst_4360_) == 0)
{
lean_object* v___x_4361_; lean_object* v___x_4362_; 
lean_del_object(v___x_4358_);
lean_dec(v_a_4356_);
v___x_4361_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_4362_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v___f_4347_, v_d_4348_, v___x_4361_, v___y_4349_, v___y_4350_, v___y_4351_, v___y_4352_);
return v___x_4362_;
}
else
{
lean_object* v_snd_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; 
lean_dec_ref(v___f_4347_);
v_snd_4363_ = lean_ctor_get(v_a_4356_, 1);
lean_inc(v_snd_4363_);
lean_dec(v_a_4356_);
v___x_4364_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_4348_);
v___x_4365_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_4348_, v_fst_4360_);
lean_dec(v_fst_4360_);
lean_dec_ref(v_d_4348_);
if (!lean_is_scalar(v___x_4365_))
{
lean_object* v_val_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; 
lean_del_object(v___x_4358_);
v_val_4369_ = lean_ctor_get(v___x_4365_, 0);
lean_inc(v_val_4369_);
lean_dec_ref_known(v___x_4365_, 1);
v___x_4370_ = lean_unsigned_to_nat(0u);
v___x_4371_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_4370_, v_snd_4363_, v_val_4369_, v___x_4364_, v___y_4349_, v___y_4350_, v___y_4351_, v___y_4352_);
return v___x_4371_;
}
else
{
lean_object* v___x_4367_; 
lean_dec(v_snd_4363_);
if (v_isShared_4359_ == 0)
{
lean_ctor_set(v___x_4358_, 0, v___x_4364_);
v___x_4367_ = v___x_4358_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v___x_4364_);
v___x_4367_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
return v___x_4367_;
}
}
}
}
}
else
{
lean_object* v_a_4373_; lean_object* v___x_4375_; uint8_t v_isShared_4376_; uint8_t v_isSharedCheck_4380_; 
lean_dec_ref(v_d_4348_);
lean_dec_ref(v___f_4347_);
v_a_4373_ = lean_ctor_get(v___x_4355_, 0);
v_isSharedCheck_4380_ = !lean_is_exclusive(v___x_4355_);
if (v_isSharedCheck_4380_ == 0)
{
v___x_4375_ = v___x_4355_;
v_isShared_4376_ = v_isSharedCheck_4380_;
goto v_resetjp_4374_;
}
else
{
lean_inc(v_a_4373_);
lean_dec(v___x_4355_);
v___x_4375_ = lean_box(0);
v_isShared_4376_ = v_isSharedCheck_4380_;
goto v_resetjp_4374_;
}
v_resetjp_4374_:
{
lean_object* v___x_4378_; 
if (v_isShared_4376_ == 0)
{
v___x_4378_ = v___x_4375_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v_a_4373_);
v___x_4378_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
return v___x_4378_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1___boxed(lean_object* v_e_4381_, lean_object* v___x_4382_, lean_object* v___f_4383_, lean_object* v_d_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
uint8_t v___x_1199__boxed_4390_; lean_object* v_res_4391_; 
v___x_1199__boxed_4390_ = lean_unbox(v___x_4382_);
v_res_4391_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_4381_, v___x_1199__boxed_4390_, v___f_4383_, v_d_4384_, v___y_4385_, v___y_4386_, v___y_4387_, v___y_4388_);
lean_dec(v___y_4388_);
lean_dec_ref(v___y_4387_);
lean_dec(v___y_4386_);
lean_dec_ref(v___y_4385_);
return v_res_4391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg(lean_object* v_d_4393_, lean_object* v_e_4394_, lean_object* v_a_4395_, lean_object* v_a_4396_, lean_object* v_a_4397_, lean_object* v_a_4398_){
_start:
{
lean_object* v___y_4401_; lean_object* v___x_4418_; uint8_t v_transparency_4419_; lean_object* v___f_4420_; uint8_t v___x_4421_; uint8_t v___x_4422_; uint8_t v___x_4423_; 
v___x_4418_ = l_Lean_Meta_Context_config(v_a_4395_);
v_transparency_4419_ = lean_ctor_get_uint8(v___x_4418_, 9);
lean_dec_ref(v___x_4418_);
v___f_4420_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0));
v___x_4421_ = 1;
v___x_4422_ = 2;
v___x_4423_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4419_, v___x_4422_);
if (v___x_4423_ == 0)
{
lean_object* v_keyedConfig_4424_; uint8_t v_trackZetaDelta_4425_; lean_object* v_zetaDeltaSet_4426_; lean_object* v_lctx_4427_; lean_object* v_localInstances_4428_; lean_object* v_defEqCtx_x3f_4429_; lean_object* v_synthPendingDepth_4430_; lean_object* v_customCanUnfoldPredicate_x3f_4431_; uint8_t v_univApprox_4432_; uint8_t v_inTypeClassResolution_4433_; uint8_t v_cacheInferType_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; 
v_keyedConfig_4424_ = lean_ctor_get(v_a_4395_, 0);
v_trackZetaDelta_4425_ = lean_ctor_get_uint8(v_a_4395_, sizeof(void*)*7);
v_zetaDeltaSet_4426_ = lean_ctor_get(v_a_4395_, 1);
v_lctx_4427_ = lean_ctor_get(v_a_4395_, 2);
v_localInstances_4428_ = lean_ctor_get(v_a_4395_, 3);
v_defEqCtx_x3f_4429_ = lean_ctor_get(v_a_4395_, 4);
v_synthPendingDepth_4430_ = lean_ctor_get(v_a_4395_, 5);
v_customCanUnfoldPredicate_x3f_4431_ = lean_ctor_get(v_a_4395_, 6);
v_univApprox_4432_ = lean_ctor_get_uint8(v_a_4395_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4433_ = lean_ctor_get_uint8(v_a_4395_, sizeof(void*)*7 + 2);
v_cacheInferType_4434_ = lean_ctor_get_uint8(v_a_4395_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4424_);
v___x_4435_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4422_, v_keyedConfig_4424_);
lean_inc(v_customCanUnfoldPredicate_x3f_4431_);
lean_inc(v_synthPendingDepth_4430_);
lean_inc(v_defEqCtx_x3f_4429_);
lean_inc_ref(v_localInstances_4428_);
lean_inc_ref(v_lctx_4427_);
lean_inc(v_zetaDeltaSet_4426_);
v___x_4436_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4436_, 0, v___x_4435_);
lean_ctor_set(v___x_4436_, 1, v_zetaDeltaSet_4426_);
lean_ctor_set(v___x_4436_, 2, v_lctx_4427_);
lean_ctor_set(v___x_4436_, 3, v_localInstances_4428_);
lean_ctor_set(v___x_4436_, 4, v_defEqCtx_x3f_4429_);
lean_ctor_set(v___x_4436_, 5, v_synthPendingDepth_4430_);
lean_ctor_set(v___x_4436_, 6, v_customCanUnfoldPredicate_x3f_4431_);
lean_ctor_set_uint8(v___x_4436_, sizeof(void*)*7, v_trackZetaDelta_4425_);
lean_ctor_set_uint8(v___x_4436_, sizeof(void*)*7 + 1, v_univApprox_4432_);
lean_ctor_set_uint8(v___x_4436_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4433_);
lean_ctor_set_uint8(v___x_4436_, sizeof(void*)*7 + 3, v_cacheInferType_4434_);
v___x_4437_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_4394_, v___x_4421_, v___f_4420_, v_d_4393_, v___x_4436_, v_a_4396_, v_a_4397_, v_a_4398_);
lean_dec_ref_known(v___x_4436_, 7);
v___y_4401_ = v___x_4437_;
goto v___jp_4400_;
}
else
{
lean_object* v___x_4438_; 
v___x_4438_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_4394_, v___x_4421_, v___f_4420_, v_d_4393_, v_a_4395_, v_a_4396_, v_a_4397_, v_a_4398_);
v___y_4401_ = v___x_4438_;
goto v___jp_4400_;
}
v___jp_4400_:
{
if (lean_ptr_tag(v___y_4401_) == 0)
{
lean_object* v_a_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4409_; 
v_a_4402_ = lean_ctor_get(v___y_4401_, 0);
v_isSharedCheck_4409_ = !lean_is_exclusive(v___y_4401_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4404_ = v___y_4401_;
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_a_4402_);
lean_dec(v___y_4401_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4407_; 
if (v_isShared_4405_ == 0)
{
v___x_4407_ = v___x_4404_;
goto v_reusejp_4406_;
}
else
{
lean_object* v_reuseFailAlloc_4408_; 
v_reuseFailAlloc_4408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4408_, 0, v_a_4402_);
v___x_4407_ = v_reuseFailAlloc_4408_;
goto v_reusejp_4406_;
}
v_reusejp_4406_:
{
return v___x_4407_;
}
}
}
else
{
lean_object* v_a_4410_; lean_object* v___x_4412_; uint8_t v_isShared_4413_; uint8_t v_isSharedCheck_4417_; 
v_a_4410_ = lean_ctor_get(v___y_4401_, 0);
v_isSharedCheck_4417_ = !lean_is_exclusive(v___y_4401_);
if (v_isSharedCheck_4417_ == 0)
{
v___x_4412_ = v___y_4401_;
v_isShared_4413_ = v_isSharedCheck_4417_;
goto v_resetjp_4411_;
}
else
{
lean_inc(v_a_4410_);
lean_dec(v___y_4401_);
v___x_4412_ = lean_box(0);
v_isShared_4413_ = v_isSharedCheck_4417_;
goto v_resetjp_4411_;
}
v_resetjp_4411_:
{
lean_object* v___x_4415_; 
if (v_isShared_4413_ == 0)
{
v___x_4415_ = v___x_4412_;
goto v_reusejp_4414_;
}
else
{
lean_object* v_reuseFailAlloc_4416_; 
v_reuseFailAlloc_4416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4416_, 0, v_a_4410_);
v___x_4415_ = v_reuseFailAlloc_4416_;
goto v_reusejp_4414_;
}
v_reusejp_4414_:
{
return v___x_4415_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___boxed(lean_object* v_d_4439_, lean_object* v_e_4440_, lean_object* v_a_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_, lean_object* v_a_4444_, lean_object* v_a_4445_){
_start:
{
lean_object* v_res_4446_; 
v_res_4446_ = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_4439_, v_e_4440_, v_a_4441_, v_a_4442_, v_a_4443_, v_a_4444_);
lean_dec(v_a_4444_);
lean_dec_ref(v_a_4443_);
lean_dec(v_a_4442_);
lean_dec_ref(v_a_4441_);
return v_res_4446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify(lean_object* v_00_u03b1_4447_, lean_object* v_d_4448_, lean_object* v_e_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_, lean_object* v_a_4453_){
_start:
{
lean_object* v___x_4455_; 
v___x_4455_ = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_4448_, v_e_4449_, v_a_4450_, v_a_4451_, v_a_4452_, v_a_4453_);
return v___x_4455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___boxed(lean_object* v_00_u03b1_4456_, lean_object* v_d_4457_, lean_object* v_e_4458_, lean_object* v_a_4459_, lean_object* v_a_4460_, lean_object* v_a_4461_, lean_object* v_a_4462_, lean_object* v_a_4463_){
_start:
{
lean_object* v_res_4464_; 
v_res_4464_ = l_Lean_Meta_DiscrTree_getUnify(v_00_u03b1_4456_, v_d_4457_, v_e_4458_, v_a_4459_, v_a_4460_, v_a_4461_, v_a_4462_);
lean_dec(v_a_4462_);
lean_dec_ref(v_a_4461_);
lean_dec(v_a_4460_);
lean_dec_ref(v_a_4459_);
return v_res_4464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(lean_object* v_map_4465_, lean_object* v_f_4466_, lean_object* v_init_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_, lean_object* v___y_4471_){
_start:
{
lean_object* v___x_4473_; 
v___x_4473_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4466_, v_map_4465_, v_init_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_);
return v___x_4473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg___boxed(lean_object* v_map_4474_, lean_object* v_f_4475_, lean_object* v_init_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_){
_start:
{
lean_object* v_res_4482_; 
v_res_4482_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(v_map_4474_, v_f_4475_, v_init_4476_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_);
lean_dec(v___y_4480_);
lean_dec_ref(v___y_4479_);
lean_dec(v___y_4478_);
lean_dec_ref(v___y_4477_);
return v_res_4482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(lean_object* v_00_u03c3_4483_, lean_object* v_00_u03b2_4484_, lean_object* v_map_4485_, lean_object* v_f_4486_, lean_object* v_init_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_){
_start:
{
lean_object* v___x_4493_; 
v___x_4493_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4486_, v_map_4485_, v_init_4487_, v___y_4488_, v___y_4489_, v___y_4490_, v___y_4491_);
return v___x_4493_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___boxed(lean_object* v_00_u03c3_4494_, lean_object* v_00_u03b2_4495_, lean_object* v_map_4496_, lean_object* v_f_4497_, lean_object* v_init_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_){
_start:
{
lean_object* v_res_4504_; 
v_res_4504_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(v_00_u03c3_4494_, v_00_u03b2_4495_, v_map_4496_, v_f_4497_, v_init_4498_, v___y_4499_, v___y_4500_, v___y_4501_, v___y_4502_);
lean_dec(v___y_4502_);
lean_dec_ref(v___y_4501_);
lean_dec(v___y_4500_);
lean_dec_ref(v___y_4499_);
return v_res_4504_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(lean_object* v_00_u03c3_4505_, lean_object* v_00_u03b1_4506_, lean_object* v_00_u03b2_4507_, lean_object* v_f_4508_, lean_object* v_x_4509_, lean_object* v_x_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_){
_start:
{
lean_object* v___x_4516_; 
v___x_4516_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_4508_, v_x_4509_, v_x_4510_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_);
return v___x_4516_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___boxed(lean_object* v_00_u03c3_4517_, lean_object* v_00_u03b1_4518_, lean_object* v_00_u03b2_4519_, lean_object* v_f_4520_, lean_object* v_x_4521_, lean_object* v_x_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_){
_start:
{
lean_object* v_res_4528_; 
v_res_4528_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(v_00_u03c3_4517_, v_00_u03b1_4518_, v_00_u03b2_4519_, v_f_4520_, v_x_4521_, v_x_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_);
lean_dec(v___y_4526_);
lean_dec_ref(v___y_4525_);
lean_dec(v___y_4524_);
lean_dec_ref(v___y_4523_);
return v_res_4528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4529_, lean_object* v_00_u03b2_4530_, lean_object* v_00_u03c3_4531_, lean_object* v_f_4532_, lean_object* v_as_4533_, size_t v_i_4534_, size_t v_stop_4535_, lean_object* v_b_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_){
_start:
{
lean_object* v___x_4542_; 
v___x_4542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_4532_, v_as_4533_, v_i_4534_, v_stop_4535_, v_b_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_);
return v___x_4542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4543_, lean_object* v_00_u03b2_4544_, lean_object* v_00_u03c3_4545_, lean_object* v_f_4546_, lean_object* v_as_4547_, lean_object* v_i_4548_, lean_object* v_stop_4549_, lean_object* v_b_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_){
_start:
{
size_t v_i_boxed_4556_; size_t v_stop_boxed_4557_; lean_object* v_res_4558_; 
v_i_boxed_4556_ = lean_unbox_usize(v_i_4548_);
lean_dec(v_i_4548_);
v_stop_boxed_4557_ = lean_unbox_usize(v_stop_4549_);
lean_dec(v_stop_4549_);
v_res_4558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(v_00_u03b1_4543_, v_00_u03b2_4544_, v_00_u03c3_4545_, v_f_4546_, v_as_4547_, v_i_boxed_4556_, v_stop_boxed_4557_, v_b_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_);
lean_dec(v___y_4554_);
lean_dec_ref(v___y_4553_);
lean_dec(v___y_4552_);
lean_dec_ref(v___y_4551_);
lean_dec_ref(v_as_4547_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(lean_object* v_00_u03c3_4559_, lean_object* v_00_u03b1_4560_, lean_object* v_00_u03b2_4561_, lean_object* v_f_4562_, lean_object* v_keys_4563_, lean_object* v_vals_4564_, lean_object* v_heq_4565_, lean_object* v_i_4566_, lean_object* v_acc_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_){
_start:
{
lean_object* v___x_4573_; 
v___x_4573_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_4562_, v_keys_4563_, v_vals_4564_, v_i_4566_, v_acc_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_);
return v___x_4573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03c3_4574_, lean_object* v_00_u03b1_4575_, lean_object* v_00_u03b2_4576_, lean_object* v_f_4577_, lean_object* v_keys_4578_, lean_object* v_vals_4579_, lean_object* v_heq_4580_, lean_object* v_i_4581_, lean_object* v_acc_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v_res_4588_; 
v_res_4588_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(v_00_u03c3_4574_, v_00_u03b1_4575_, v_00_u03b2_4576_, v_f_4577_, v_keys_4578_, v_vals_4579_, v_heq_4580_, v_i_4581_, v_acc_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
lean_dec_ref(v_vals_4579_);
lean_dec_ref(v_keys_4578_);
return v_res_4588_;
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
