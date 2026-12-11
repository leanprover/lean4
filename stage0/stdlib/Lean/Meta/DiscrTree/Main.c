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
lean_object* l_Lean_Meta_whnfCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_etaExpandedStrict_x3f(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_throwIsDefEqStuck___redArg();
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint64_t l_Lean_Meta_DiscrTree_Key_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isStrictImplicit(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
case 3:
{
lean_object* v_a_2_; 
v_a_2_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_a_2_);
return v_a_2_;
}
case 4:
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
case 4:
{
lean_object* v_declName_155_; lean_object* v___x_176_; uint8_t v___x_177_; 
v_declName_155_ = lean_ctor_get(v_f_154_, 0);
lean_inc(v_declName_155_);
lean_dec_ref_known(v_f_154_, 2);
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__7));
v___x_177_ = lean_name_eq(v_declName_155_, v___x_176_);
if (v___x_177_ == 0)
{
goto v___jp_165_;
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_178_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = lean_nat_dec_eq(v___x_178_, v___x_179_);
lean_dec(v___x_178_);
if (v___x_180_ == 0)
{
goto v___jp_165_;
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; 
lean_dec(v_declName_155_);
v___x_181_ = l_Lean_Expr_appArg_x21(v_e_153_);
lean_dec_ref(v_e_153_);
v___x_182_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop(v___x_181_);
if (lean_obj_tag(v___x_182_) == 0)
{
return v___x_182_;
}
else
{
lean_object* v_val_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_191_; 
v_val_183_ = lean_ctor_get(v___x_182_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_182_);
if (v_isSharedCheck_191_ == 0)
{
v___x_185_ = v___x_182_;
v_isShared_186_ = v_isSharedCheck_191_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_val_183_);
lean_dec(v___x_182_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_191_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_187_; lean_object* v___x_189_; 
v___x_187_ = lean_nat_add(v_val_183_, v___x_179_);
lean_dec(v_val_183_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 0, v___x_187_);
v___x_189_ = v___x_185_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_187_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
}
v___jp_156_:
{
lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__2));
v___x_158_ = lean_name_eq(v_declName_155_, v___x_157_);
lean_dec(v_declName_155_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; 
lean_dec_ref(v_e_153_);
v___x_159_ = lean_box(0);
return v___x_159_;
}
else
{
lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_160_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
lean_dec_ref(v_e_153_);
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = lean_nat_dec_eq(v___x_160_, v___x_161_);
lean_dec(v___x_160_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; 
v___x_163_ = lean_box(0);
return v___x_163_;
}
else
{
lean_object* v___x_164_; 
v___x_164_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f_loop___closed__0));
return v___x_164_;
}
}
}
v___jp_165_:
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNumeral___closed__5));
v___x_167_ = lean_name_eq(v_declName_155_, v___x_166_);
if (v___x_167_ == 0)
{
goto v___jp_156_;
}
else
{
lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_168_ = l_Lean_Expr_getAppNumArgs(v_e_153_);
v___x_169_ = lean_unsigned_to_nat(3u);
v___x_170_ = lean_nat_dec_eq(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
lean_dec(v___x_168_);
goto v___jp_156_;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
lean_dec(v_declName_155_);
v___x_171_ = lean_unsigned_to_nat(1u);
v___x_172_ = lean_nat_sub(v___x_168_, v___x_171_);
lean_dec(v___x_168_);
v___x_173_ = lean_nat_sub(v___x_172_, v___x_171_);
lean_dec(v___x_172_);
v___x_174_ = l_Lean_Expr_getRevArg_x21(v_e_153_, v___x_173_);
lean_dec_ref(v_e_153_);
v_e_153_ = v___x_174_;
goto _start;
}
}
}
}
case 9:
{
lean_object* v_a_192_; 
lean_dec_ref(v_e_153_);
v_a_192_ = lean_ctor_get(v_f_154_, 0);
lean_inc_ref(v_a_192_);
lean_dec_ref_known(v_f_154_, 1);
if (lean_obj_tag(v_a_192_) == 0)
{
lean_object* v_val_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_200_; 
v_val_193_ = lean_ctor_get(v_a_192_, 0);
v_isSharedCheck_200_ = !lean_is_exclusive(v_a_192_);
if (v_isSharedCheck_200_ == 0)
{
v___x_195_ = v_a_192_;
v_isShared_196_ = v_isSharedCheck_200_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_val_193_);
lean_dec(v_a_192_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_200_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_198_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set_tag(v___x_195_, 1);
v___x_198_ = v___x_195_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v_val_193_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
}
else
{
lean_object* v___x_201_; 
lean_dec_ref(v_a_192_);
v___x_201_ = lean_box(0);
return v___x_201_;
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
if (lean_obj_tag(v___x_206_) == 0)
{
lean_object* v___x_207_; 
v___x_207_ = lean_box(0);
return v___x_207_;
}
else
{
lean_object* v_val_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_216_; 
v_val_208_ = lean_ctor_get(v___x_206_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_216_ == 0)
{
v___x_210_ = v___x_206_;
v_isShared_211_ = v_isSharedCheck_216_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_val_208_);
lean_dec(v___x_206_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_216_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_214_; 
v___x_212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_212_, 0, v_val_208_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 0, v___x_212_);
v___x_214_ = v___x_210_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_212_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isNatType(lean_object* v_e_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v___x_225_; 
lean_inc(v_a_223_);
lean_inc_ref(v_a_222_);
lean_inc(v_a_221_);
lean_inc_ref(v_a_220_);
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
case 1:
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
case 7:
{
uint8_t v___x_403_; 
v___x_403_ = 0;
return v___x_403_;
}
case 9:
{
uint8_t v___x_404_; 
v___x_404_ = 0;
return v___x_404_;
}
case 11:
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(lean_object* v_e_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey_step(v_e_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_);
if (lean_obj_tag(v___x_456_) == 0)
{
lean_object* v_a_457_; lean_object* v___x_458_; 
v_a_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc(v_a_457_);
v___x_458_ = l_Lean_Expr_etaExpandedStrict_x3f(v_a_457_);
if (lean_obj_tag(v___x_458_) == 0)
{
return v___x_456_;
}
else
{
lean_object* v_val_459_; 
lean_dec_ref_known(v___x_456_, 1);
v_val_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_val_459_);
lean_dec_ref_known(v___x_458_, 1);
v_e_450_ = v_val_459_;
goto _start;
}
}
else
{
return v___x_456_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey___boxed(lean_object* v_e_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(v_e_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT(lean_object* v_e_468_, uint8_t v_root_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
if (v_root_469_ == 0)
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_Meta_DiscrTree_reduce(v_e_468_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
return v___x_475_;
}
else
{
lean_object* v___x_476_; 
v___x_476_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_reduceUntilBadKey(v_e_468_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_reduceDT___boxed(lean_object* v_e_477_, lean_object* v_root_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_){
_start:
{
uint8_t v_root_boxed_484_; lean_object* v_res_485_; 
v_root_boxed_484_ = lean_unbox(v_root_478_);
v_res_485_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_477_, v_root_boxed_484_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
lean_dec(v_a_482_);
lean_dec_ref(v_a_481_);
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(lean_object* v_n_486_, lean_object* v_todo_487_){
_start:
{
lean_object* v_zero_488_; uint8_t v_isZero_489_; 
v_zero_488_ = lean_unsigned_to_nat(0u);
v_isZero_489_ = lean_nat_dec_eq(v_n_486_, v_zero_488_);
if (v_isZero_489_ == 1)
{
lean_dec(v_n_486_);
return v_todo_487_;
}
else
{
lean_object* v_one_490_; lean_object* v_n_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v_one_490_ = lean_unsigned_to_nat(1u);
v_n_491_ = lean_nat_sub(v_n_486_, v_one_490_);
lean_dec(v_n_486_);
v___x_492_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpStar;
v___x_493_ = lean_array_push(v_todo_487_, v___x_492_);
v_n_486_ = v_n_491_;
v_todo_487_ = v___x_493_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(uint8_t v_root_495_, lean_object* v_todo_496_, lean_object* v_e_497_, uint8_t v_noIndexAtArgs_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
lean_object* v_v_505_; lean_object* v___y_510_; lean_object* v_todo_511_; uint8_t v___x_514_; 
v___x_514_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_497_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_497_, v_root_495_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
if (lean_obj_tag(v___x_515_) == 0)
{
lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_644_; 
v_a_516_ = lean_ctor_get(v___x_515_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_644_ == 0)
{
v___x_518_ = v___x_515_;
v_isShared_519_ = v_isSharedCheck_644_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_dec(v___x_515_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_644_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; lean_object* v_k_522_; lean_object* v_nargs_523_; lean_object* v_todo_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; 
v___x_520_ = l_Lean_Expr_getAppFn(v_a_516_);
switch(lean_obj_tag(v___x_520_))
{
case 1:
{
lean_object* v_fvarId_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
lean_del_object(v___x_518_);
v_fvarId_553_ = lean_ctor_get(v___x_520_, 0);
v___x_554_ = l_Lean_Expr_getAppNumArgs(v_a_516_);
lean_inc(v___x_554_);
lean_inc(v_fvarId_553_);
v___x_555_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_555_, 0, v_fvarId_553_);
lean_ctor_set(v___x_555_, 1, v___x_554_);
v_k_522_ = v___x_555_;
v_nargs_523_ = v___x_554_;
v_todo_524_ = v_todo_496_;
v___y_525_ = v_a_499_;
v___y_526_ = v_a_500_;
v___y_527_ = v_a_501_;
v___y_528_ = v_a_502_;
goto v___jp_521_;
}
case 2:
{
lean_object* v_mvarId_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
lean_dec(v_a_516_);
v_mvarId_556_ = lean_ctor_get(v___x_520_, 0);
lean_inc(v_mvarId_556_);
lean_dec_ref_known(v___x_520_, 1);
v___x_557_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_tmpMVarId));
v___x_558_ = l_Lean_instBEqMVarId_beq(v_mvarId_556_, v___x_557_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; 
lean_del_object(v___x_518_);
v___x_559_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_556_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
if (lean_obj_tag(v___x_559_) == 0)
{
lean_object* v_a_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_575_; 
v_a_560_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_575_ == 0)
{
v___x_562_ = v___x_559_;
v_isShared_563_ = v_isSharedCheck_575_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_a_560_);
lean_dec(v___x_559_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_575_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
uint8_t v___x_564_; 
v___x_564_ = lean_unbox(v_a_560_);
lean_dec(v_a_560_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_568_; 
v___x_565_ = lean_box(0);
v___x_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_566_, 0, v___x_565_);
lean_ctor_set(v___x_566_, 1, v_todo_496_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 0, v___x_566_);
v___x_568_ = v___x_562_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
else
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_573_; 
v___x_570_ = lean_box(1);
v___x_571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_571_, 0, v___x_570_);
lean_ctor_set(v___x_571_, 1, v_todo_496_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 0, v___x_571_);
v___x_573_ = v___x_562_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v___x_571_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
return v___x_573_;
}
}
}
}
else
{
lean_object* v_a_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_583_; 
lean_dec_ref(v_todo_496_);
v_a_576_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_583_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_583_ == 0)
{
v___x_578_ = v___x_559_;
v_isShared_579_ = v_isSharedCheck_583_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_a_576_);
lean_dec(v___x_559_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_583_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_581_; 
if (v_isShared_579_ == 0)
{
v___x_581_ = v___x_578_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_a_576_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_587_; 
lean_dec(v_mvarId_556_);
v___x_584_ = lean_box(0);
v___x_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
lean_ctor_set(v___x_585_, 1, v_todo_496_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 0, v___x_585_);
v___x_587_ = v___x_518_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_585_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
}
case 4:
{
lean_object* v_declName_589_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; 
lean_del_object(v___x_518_);
v_declName_589_ = lean_ctor_get(v___x_520_, 0);
if (v_root_495_ == 0)
{
lean_object* v___x_597_; 
lean_inc(v_a_516_);
v___x_597_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v_a_516_);
if (lean_obj_tag(v___x_597_) == 0)
{
lean_object* v___x_598_; 
v___x_598_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_isOffset(v_declName_589_, v_a_516_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
if (lean_obj_tag(v___x_598_) == 0)
{
lean_object* v_a_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_609_; 
v_a_599_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_609_ == 0)
{
v___x_601_ = v___x_598_;
v_isShared_602_ = v_isSharedCheck_609_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_a_599_);
lean_dec(v___x_598_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_609_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
uint8_t v___x_603_; 
v___x_603_ = lean_unbox(v_a_599_);
lean_dec(v_a_599_);
if (v___x_603_ == 0)
{
lean_del_object(v___x_601_);
v___y_591_ = v_a_499_;
v___y_592_ = v_a_500_;
v___y_593_ = v_a_501_;
v___y_594_ = v_a_502_;
goto v___jp_590_;
}
else
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_607_; 
lean_dec_ref_known(v___x_520_, 2);
lean_dec(v_a_516_);
v___x_604_ = lean_box(0);
v___x_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v_todo_496_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 0, v___x_605_);
v___x_607_ = v___x_601_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_605_);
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
else
{
lean_object* v_a_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_617_; 
lean_dec_ref_known(v___x_520_, 2);
lean_dec(v_a_516_);
lean_dec_ref(v_todo_496_);
v_a_610_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_617_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_617_ == 0)
{
v___x_612_ = v___x_598_;
v_isShared_613_ = v_isSharedCheck_617_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_a_610_);
lean_dec(v___x_598_);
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
else
{
lean_object* v_val_618_; 
lean_dec_ref_known(v___x_520_, 2);
lean_dec(v_a_516_);
v_val_618_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_val_618_);
lean_dec_ref_known(v___x_597_, 1);
v_v_505_ = v_val_618_;
goto v___jp_504_;
}
}
else
{
v___y_591_ = v_a_499_;
v___y_592_ = v_a_500_;
v___y_593_ = v_a_501_;
v___y_594_ = v_a_502_;
goto v___jp_590_;
}
v___jp_590_:
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = l_Lean_Expr_getAppNumArgs(v_a_516_);
lean_inc(v___x_595_);
lean_inc(v_declName_589_);
v___x_596_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_596_, 0, v_declName_589_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
v_k_522_ = v___x_596_;
v_nargs_523_ = v___x_595_;
v_todo_524_ = v_todo_496_;
v___y_525_ = v___y_591_;
v___y_526_ = v___y_592_;
v___y_527_ = v___y_593_;
v___y_528_ = v___y_594_;
goto v___jp_521_;
}
}
case 7:
{
lean_object* v_binderType_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_624_; 
lean_dec(v_a_516_);
v_binderType_619_ = lean_ctor_get(v___x_520_, 1);
lean_inc_ref(v_binderType_619_);
lean_dec_ref_known(v___x_520_, 3);
v___x_620_ = lean_box(5);
v___x_621_ = lean_array_push(v_todo_496_, v_binderType_619_);
v___x_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_620_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 0, v___x_622_);
v___x_624_ = v___x_518_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_622_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
case 9:
{
lean_object* v_a_626_; 
lean_del_object(v___x_518_);
lean_dec(v_a_516_);
v_a_626_ = lean_ctor_get(v___x_520_, 0);
lean_inc_ref(v_a_626_);
lean_dec_ref_known(v___x_520_, 1);
v_v_505_ = v_a_626_;
goto v___jp_504_;
}
case 11:
{
lean_object* v_typeName_627_; lean_object* v_idx_628_; lean_object* v_struct_629_; lean_object* v___x_630_; lean_object* v___y_632_; lean_object* v_env_636_; uint8_t v___x_637_; 
lean_del_object(v___x_518_);
v_typeName_627_ = lean_ctor_get(v___x_520_, 0);
v_idx_628_ = lean_ctor_get(v___x_520_, 1);
v_struct_629_ = lean_ctor_get(v___x_520_, 2);
v___x_630_ = lean_st_ref_get(v_a_502_);
v_env_636_ = lean_ctor_get(v___x_630_, 0);
lean_inc_ref(v_env_636_);
lean_dec(v___x_630_);
v___x_637_ = l_Lean_isClass(v_env_636_, v_typeName_627_);
if (v___x_637_ == 0)
{
lean_inc_ref(v_struct_629_);
v___y_632_ = v_struct_629_;
goto v___jp_631_;
}
else
{
lean_object* v___x_638_; 
lean_inc_ref(v_struct_629_);
v___x_638_ = l_Lean_Meta_DiscrTree_mkNoindexAnnotation(v_struct_629_);
v___y_632_ = v___x_638_;
goto v___jp_631_;
}
v___jp_631_:
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_633_ = l_Lean_Expr_getAppNumArgs(v_a_516_);
lean_inc(v___x_633_);
lean_inc(v_idx_628_);
lean_inc(v_typeName_627_);
v___x_634_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_634_, 0, v_typeName_627_);
lean_ctor_set(v___x_634_, 1, v_idx_628_);
lean_ctor_set(v___x_634_, 2, v___x_633_);
v___x_635_ = lean_array_push(v_todo_496_, v___y_632_);
v_k_522_ = v___x_634_;
v_nargs_523_ = v___x_633_;
v_todo_524_ = v___x_635_;
v___y_525_ = v_a_499_;
v___y_526_ = v_a_500_;
v___y_527_ = v_a_501_;
v___y_528_ = v_a_502_;
goto v___jp_521_;
}
}
default: 
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_642_; 
lean_dec_ref(v___x_520_);
lean_dec(v_a_516_);
v___x_639_ = lean_box(1);
v___x_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
lean_ctor_set(v___x_640_, 1, v_todo_496_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 0, v___x_640_);
v___x_642_ = v___x_518_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_640_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
v___jp_521_:
{
lean_object* v___x_529_; 
lean_inc(v_nargs_523_);
v___x_529_ = l_Lean_Meta_getFunInfoNArgs(v___x_520_, v_nargs_523_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
if (lean_obj_tag(v___x_529_) == 0)
{
if (v_noIndexAtArgs_498_ == 0)
{
lean_object* v_a_530_; lean_object* v_paramInfo_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v_a_530_ = lean_ctor_get(v___x_529_, 0);
lean_inc(v_a_530_);
lean_dec_ref_known(v___x_529_, 1);
v_paramInfo_531_ = lean_ctor_get(v_a_530_, 0);
lean_inc_ref(v_paramInfo_531_);
lean_dec(v_a_530_);
v___x_532_ = lean_unsigned_to_nat(1u);
v___x_533_ = lean_nat_sub(v_nargs_523_, v___x_532_);
lean_dec(v_nargs_523_);
v___x_534_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgsAux(v_paramInfo_531_, v___x_533_, v_a_516_, v_todo_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
lean_dec_ref(v_paramInfo_531_);
if (lean_obj_tag(v___x_534_) == 0)
{
lean_object* v_a_535_; 
v_a_535_ = lean_ctor_get(v___x_534_, 0);
lean_inc(v_a_535_);
lean_dec_ref_known(v___x_534_, 1);
v___y_510_ = v_k_522_;
v_todo_511_ = v_a_535_;
goto v___jp_509_;
}
else
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_543_; 
lean_dec(v_k_522_);
v_a_536_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_543_ == 0)
{
v___x_538_ = v___x_534_;
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v___x_534_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_a_536_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
else
{
lean_object* v___x_544_; 
lean_dec_ref_known(v___x_529_, 1);
lean_dec(v_a_516_);
v___x_544_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushWildcards(v_nargs_523_, v_todo_524_);
v___y_510_ = v_k_522_;
v_todo_511_ = v___x_544_;
goto v___jp_509_;
}
}
else
{
lean_object* v_a_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_552_; 
lean_dec_ref(v_todo_524_);
lean_dec(v_nargs_523_);
lean_dec(v_k_522_);
lean_dec(v_a_516_);
v_a_545_ = lean_ctor_get(v___x_529_, 0);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_529_);
if (v_isSharedCheck_552_ == 0)
{
v___x_547_ = v___x_529_;
v_isShared_548_ = v_isSharedCheck_552_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_a_545_);
lean_dec(v___x_529_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_552_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_550_; 
if (v_isShared_548_ == 0)
{
v___x_550_ = v___x_547_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_a_545_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
}
}
else
{
lean_object* v_a_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_652_; 
lean_dec_ref(v_todo_496_);
v_a_645_ = lean_ctor_get(v___x_515_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_652_ == 0)
{
v___x_647_ = v___x_515_;
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_a_645_);
lean_dec(v___x_515_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_650_; 
if (v_isShared_648_ == 0)
{
v___x_650_ = v___x_647_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_a_645_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
}
else
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
lean_dec_ref(v_e_497_);
v___x_653_ = lean_box(0);
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
lean_ctor_set(v___x_654_, 1, v_todo_496_);
v___x_655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_655_, 0, v___x_654_);
return v___x_655_;
}
v___jp_504_:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_506_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_506_, 0, v_v_505_);
v___x_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
lean_ctor_set(v___x_507_, 1, v_todo_496_);
v___x_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
return v___x_508_;
}
v___jp_509_:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v___y_510_);
lean_ctor_set(v___x_512_, 1, v_todo_511_);
v___x_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs___boxed(lean_object* v_root_656_, lean_object* v_todo_657_, lean_object* v_e_658_, lean_object* v_noIndexAtArgs_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
uint8_t v_root_boxed_665_; uint8_t v_noIndexAtArgs_boxed_666_; lean_object* v_res_667_; 
v_root_boxed_665_ = lean_unbox(v_root_656_);
v_noIndexAtArgs_boxed_666_ = lean_unbox(v_noIndexAtArgs_659_);
v_res_667_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(v_root_boxed_665_, v_todo_657_, v_e_658_, v_noIndexAtArgs_boxed_666_, v_a_660_, v_a_661_, v_a_662_, v_a_663_);
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux(uint8_t v_root_668_, lean_object* v_todo_669_, lean_object* v_keys_670_, uint8_t v_noIndexAtArgs_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; uint8_t v___x_679_; 
v___x_677_ = lean_array_get_size(v_todo_669_);
v___x_678_ = lean_unsigned_to_nat(0u);
v___x_679_ = lean_nat_dec_eq(v___x_677_, v___x_678_);
if (v___x_679_ == 0)
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v_e_683_; lean_object* v_todo_684_; lean_object* v___x_685_; 
v___x_680_ = l_Lean_instInhabitedExpr;
v___x_681_ = lean_unsigned_to_nat(1u);
v___x_682_ = lean_nat_sub(v___x_677_, v___x_681_);
v_e_683_ = lean_array_get(v___x_680_, v_todo_669_, v___x_682_);
lean_dec(v___x_682_);
v_todo_684_ = lean_array_pop(v_todo_669_);
v___x_685_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_pushArgs(v_root_668_, v_todo_684_, v_e_683_, v_noIndexAtArgs_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_);
if (lean_obj_tag(v___x_685_) == 0)
{
lean_object* v_a_686_; lean_object* v_fst_687_; lean_object* v_snd_688_; lean_object* v___x_689_; 
v_a_686_ = lean_ctor_get(v___x_685_, 0);
lean_inc(v_a_686_);
lean_dec_ref_known(v___x_685_, 1);
v_fst_687_ = lean_ctor_get(v_a_686_, 0);
lean_inc(v_fst_687_);
v_snd_688_ = lean_ctor_get(v_a_686_, 1);
lean_inc(v_snd_688_);
lean_dec(v_a_686_);
v___x_689_ = lean_array_push(v_keys_670_, v_fst_687_);
v_root_668_ = v___x_679_;
v_todo_669_ = v_snd_688_;
v_keys_670_ = v___x_689_;
goto _start;
}
else
{
lean_object* v_a_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_698_; 
lean_dec_ref(v_keys_670_);
v_a_691_ = lean_ctor_get(v___x_685_, 0);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_685_);
if (v_isSharedCheck_698_ == 0)
{
v___x_693_ = v___x_685_;
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_a_691_);
lean_dec(v___x_685_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_696_; 
if (v_isShared_694_ == 0)
{
v___x_696_ = v___x_693_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_a_691_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
}
else
{
lean_object* v___x_699_; 
lean_dec_ref(v_todo_669_);
v___x_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_699_, 0, v_keys_670_);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPathAux___boxed(lean_object* v_root_700_, lean_object* v_todo_701_, lean_object* v_keys_702_, lean_object* v_noIndexAtArgs_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
uint8_t v_root_boxed_709_; uint8_t v_noIndexAtArgs_boxed_710_; lean_object* v_res_711_; 
v_root_boxed_709_ = lean_unbox(v_root_700_);
v_noIndexAtArgs_boxed_710_ = lean_unbox(v_noIndexAtArgs_703_);
v_res_711_ = l_Lean_Meta_DiscrTree_mkPathAux(v_root_boxed_709_, v_todo_701_, v_keys_702_, v_noIndexAtArgs_boxed_710_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
lean_dec(v_a_707_);
lean_dec_ref(v_a_706_);
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
return v_res_711_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_initCapacity(void){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = lean_unsigned_to_nat(8u);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath(lean_object* v_e_713_, uint8_t v_noIndexAtArgs_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v___y_721_; lean_object* v___x_738_; uint8_t v_transparency_739_; lean_object* v___x_740_; lean_object* v_todo_741_; uint8_t v___x_742_; lean_object* v___x_743_; uint8_t v___x_744_; uint8_t v___x_745_; 
v___x_738_ = l_Lean_Meta_Context_config(v_a_715_);
v_transparency_739_ = lean_ctor_get_uint8(v___x_738_, 9);
lean_dec_ref(v___x_738_);
v___x_740_ = lean_unsigned_to_nat(8u);
v_todo_741_ = lean_mk_empty_array_with_capacity(v___x_740_);
v___x_742_ = 1;
lean_inc_ref(v_todo_741_);
v___x_743_ = lean_array_push(v_todo_741_, v_e_713_);
v___x_744_ = 2;
v___x_745_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_739_, v___x_744_);
if (v___x_745_ == 0)
{
lean_object* v_keyedConfig_746_; uint8_t v_trackZetaDelta_747_; lean_object* v_zetaDeltaSet_748_; lean_object* v_lctx_749_; lean_object* v_localInstances_750_; lean_object* v_defEqCtx_x3f_751_; lean_object* v_synthPendingDepth_752_; lean_object* v_customCanUnfoldPredicate_x3f_753_; uint8_t v_univApprox_754_; uint8_t v_inTypeClassResolution_755_; uint8_t v_cacheInferType_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v_keyedConfig_746_ = lean_ctor_get(v_a_715_, 0);
v_trackZetaDelta_747_ = lean_ctor_get_uint8(v_a_715_, sizeof(void*)*7);
v_zetaDeltaSet_748_ = lean_ctor_get(v_a_715_, 1);
v_lctx_749_ = lean_ctor_get(v_a_715_, 2);
v_localInstances_750_ = lean_ctor_get(v_a_715_, 3);
v_defEqCtx_x3f_751_ = lean_ctor_get(v_a_715_, 4);
v_synthPendingDepth_752_ = lean_ctor_get(v_a_715_, 5);
v_customCanUnfoldPredicate_x3f_753_ = lean_ctor_get(v_a_715_, 6);
v_univApprox_754_ = lean_ctor_get_uint8(v_a_715_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_755_ = lean_ctor_get_uint8(v_a_715_, sizeof(void*)*7 + 2);
v_cacheInferType_756_ = lean_ctor_get_uint8(v_a_715_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_746_);
v___x_757_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_744_, v_keyedConfig_746_);
lean_inc(v_customCanUnfoldPredicate_x3f_753_);
lean_inc(v_synthPendingDepth_752_);
lean_inc(v_defEqCtx_x3f_751_);
lean_inc_ref(v_localInstances_750_);
lean_inc_ref(v_lctx_749_);
lean_inc(v_zetaDeltaSet_748_);
v___x_758_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_758_, 0, v___x_757_);
lean_ctor_set(v___x_758_, 1, v_zetaDeltaSet_748_);
lean_ctor_set(v___x_758_, 2, v_lctx_749_);
lean_ctor_set(v___x_758_, 3, v_localInstances_750_);
lean_ctor_set(v___x_758_, 4, v_defEqCtx_x3f_751_);
lean_ctor_set(v___x_758_, 5, v_synthPendingDepth_752_);
lean_ctor_set(v___x_758_, 6, v_customCanUnfoldPredicate_x3f_753_);
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*7, v_trackZetaDelta_747_);
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*7 + 1, v_univApprox_754_);
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*7 + 2, v_inTypeClassResolution_755_);
lean_ctor_set_uint8(v___x_758_, sizeof(void*)*7 + 3, v_cacheInferType_756_);
v___x_759_ = l_Lean_Meta_DiscrTree_mkPathAux(v___x_742_, v___x_743_, v_todo_741_, v_noIndexAtArgs_714_, v___x_758_, v_a_716_, v_a_717_, v_a_718_);
lean_dec_ref_known(v___x_758_, 7);
v___y_721_ = v___x_759_;
goto v___jp_720_;
}
else
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_Meta_DiscrTree_mkPathAux(v___x_742_, v___x_743_, v_todo_741_, v_noIndexAtArgs_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_);
v___y_721_ = v___x_760_;
goto v___jp_720_;
}
v___jp_720_:
{
if (lean_obj_tag(v___y_721_) == 0)
{
lean_object* v_a_722_; lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_729_; 
v_a_722_ = lean_ctor_get(v___y_721_, 0);
v_isSharedCheck_729_ = !lean_is_exclusive(v___y_721_);
if (v_isSharedCheck_729_ == 0)
{
v___x_724_ = v___y_721_;
v_isShared_725_ = v_isSharedCheck_729_;
goto v_resetjp_723_;
}
else
{
lean_inc(v_a_722_);
lean_dec(v___y_721_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_729_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_727_; 
if (v_isShared_725_ == 0)
{
v___x_727_ = v___x_724_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v_a_722_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
return v___x_727_;
}
}
}
else
{
lean_object* v_a_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_737_; 
v_a_730_ = lean_ctor_get(v___y_721_, 0);
v_isSharedCheck_737_ = !lean_is_exclusive(v___y_721_);
if (v_isSharedCheck_737_ == 0)
{
v___x_732_ = v___y_721_;
v_isShared_733_ = v_isSharedCheck_737_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_a_730_);
lean_dec(v___y_721_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_737_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v___x_735_; 
if (v_isShared_733_ == 0)
{
v___x_735_ = v___x_732_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_a_730_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkPath___boxed(lean_object* v_e_761_, lean_object* v_noIndexAtArgs_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_768_; lean_object* v_res_769_; 
v_noIndexAtArgs_boxed_768_ = lean_unbox(v_noIndexAtArgs_762_);
v_res_769_ = l_Lean_Meta_DiscrTree_mkPath(v_e_761_, v_noIndexAtArgs_boxed_768_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg(lean_object* v_inst_770_, lean_object* v_d_771_, lean_object* v_e_772_, lean_object* v_v_773_, uint8_t v_noIndexAtArgs_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = l_Lean_Meta_DiscrTree_mkPath(v_e_772_, v_noIndexAtArgs_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
if (lean_obj_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_789_; 
v_a_781_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_789_ == 0)
{
v___x_783_ = v___x_780_;
v_isShared_784_ = v_isSharedCheck_789_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_a_781_);
lean_dec(v___x_780_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_789_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_785_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_770_, v_d_771_, v_a_781_, v_v_773_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_785_);
v___x_787_ = v___x_783_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_785_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
else
{
lean_object* v_a_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_797_; 
lean_dec(v_v_773_);
lean_dec_ref(v_d_771_);
lean_dec_ref(v_inst_770_);
v_a_790_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_797_ == 0)
{
v___x_792_ = v___x_780_;
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_a_790_);
lean_dec(v___x_780_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_795_; 
if (v_isShared_793_ == 0)
{
v___x_795_ = v___x_792_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_a_790_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___redArg___boxed(lean_object* v_inst_798_, lean_object* v_d_799_, lean_object* v_e_800_, lean_object* v_v_801_, lean_object* v_noIndexAtArgs_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_808_; lean_object* v_res_809_; 
v_noIndexAtArgs_boxed_808_ = lean_unbox(v_noIndexAtArgs_802_);
v_res_809_ = l_Lean_Meta_DiscrTree_insert___redArg(v_inst_798_, v_d_799_, v_e_800_, v_v_801_, v_noIndexAtArgs_boxed_808_, v_a_803_, v_a_804_, v_a_805_, v_a_806_);
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert(lean_object* v_00_u03b1_810_, lean_object* v_inst_811_, lean_object* v_d_812_, lean_object* v_e_813_, lean_object* v_v_814_, uint8_t v_noIndexAtArgs_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Lean_Meta_DiscrTree_insert___redArg(v_inst_811_, v_d_812_, v_e_813_, v_v_814_, v_noIndexAtArgs_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insert___boxed(lean_object* v_00_u03b1_822_, lean_object* v_inst_823_, lean_object* v_d_824_, lean_object* v_e_825_, lean_object* v_v_826_, lean_object* v_noIndexAtArgs_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_833_; lean_object* v_res_834_; 
v_noIndexAtArgs_boxed_833_ = lean_unbox(v_noIndexAtArgs_827_);
v_res_834_ = l_Lean_Meta_DiscrTree_insert(v_00_u03b1_822_, v_inst_823_, v_d_824_, v_e_825_, v_v_826_, v_noIndexAtArgs_boxed_833_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
lean_dec(v_a_831_);
lean_dec_ref(v_a_830_);
lean_dec(v_a_829_);
lean_dec_ref(v_a_828_);
return v_res_834_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4(void){
_start:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_849_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_850_ = lean_array_get_size(v___x_849_);
return v___x_850_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_857_ = lean_array_get_size(v___x_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(lean_object* v_inst_858_, lean_object* v_d_859_, lean_object* v_e_860_, lean_object* v_v_861_, uint8_t v_noIndexAtArgs_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_Lean_Meta_DiscrTree_mkPath(v_e_860_, v_noIndexAtArgs_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_);
if (lean_obj_tag(v___x_868_) == 0)
{
lean_object* v_a_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_893_; 
v_a_869_ = lean_ctor_get(v___x_868_, 0);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_868_);
if (v_isSharedCheck_893_ == 0)
{
v___x_871_ = v___x_868_;
v_isShared_872_ = v_isSharedCheck_893_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_dec(v___x_868_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_893_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_886_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__6));
v___x_887_ = lean_array_get_size(v_a_869_);
v___x_888_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__7);
v___x_889_ = lean_nat_dec_eq(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
goto v___jp_878_;
}
else
{
lean_object* v___x_890_; uint8_t v___x_891_; 
v___x_890_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_891_ = l_Array_isEqvAux___redArg(v_a_869_, v___x_886_, v___x_890_, v___x_887_);
if (v___x_891_ == 0)
{
goto v___jp_878_;
}
else
{
lean_object* v___x_892_; 
lean_del_object(v___x_871_);
lean_dec(v_a_869_);
lean_dec(v_v_861_);
lean_dec_ref(v_inst_858_);
v___x_892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_892_, 0, v_d_859_);
return v___x_892_;
}
}
v___jp_873_:
{
lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_874_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_858_, v_d_859_, v_a_869_, v_v_861_);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 0, v___x_874_);
v___x_876_ = v___x_871_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_874_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
v___jp_878_:
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; uint8_t v___x_882_; 
v___x_879_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__3));
v___x_880_ = lean_array_get_size(v_a_869_);
v___x_881_ = lean_obj_once(&l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4, &l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4_once, _init_l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__4);
v___x_882_ = lean_nat_dec_eq(v___x_880_, v___x_881_);
if (v___x_882_ == 0)
{
goto v___jp_873_;
}
else
{
lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_883_ = ((lean_object*)(l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___closed__5));
v___x_884_ = l_Array_isEqvAux___redArg(v_a_869_, v___x_879_, v___x_883_, v___x_880_);
if (v___x_884_ == 0)
{
goto v___jp_873_;
}
else
{
lean_object* v___x_885_; 
lean_del_object(v___x_871_);
lean_dec(v_a_869_);
lean_dec(v_v_861_);
lean_dec_ref(v_inst_858_);
v___x_885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_885_, 0, v_d_859_);
return v___x_885_;
}
}
}
}
}
else
{
lean_object* v_a_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_901_; 
lean_dec(v_v_861_);
lean_dec_ref(v_d_859_);
lean_dec_ref(v_inst_858_);
v_a_894_ = lean_ctor_get(v___x_868_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v___x_868_);
if (v_isSharedCheck_901_ == 0)
{
v___x_896_ = v___x_868_;
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_a_894_);
lean_dec(v___x_868_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_899_; 
if (v_isShared_897_ == 0)
{
v___x_899_ = v___x_896_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_a_894_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___redArg___boxed(lean_object* v_inst_902_, lean_object* v_d_903_, lean_object* v_e_904_, lean_object* v_v_905_, lean_object* v_noIndexAtArgs_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_912_; lean_object* v_res_913_; 
v_noIndexAtArgs_boxed_912_ = lean_unbox(v_noIndexAtArgs_906_);
v_res_913_ = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_902_, v_d_903_, v_e_904_, v_v_905_, v_noIndexAtArgs_boxed_912_, v_a_907_, v_a_908_, v_a_909_, v_a_910_);
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific(lean_object* v_00_u03b1_914_, lean_object* v_inst_915_, lean_object* v_d_916_, lean_object* v_e_917_, lean_object* v_v_918_, uint8_t v_noIndexAtArgs_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
lean_object* v___x_925_; 
v___x_925_ = l_Lean_Meta_DiscrTree_insertIfSpecific___redArg(v_inst_915_, v_d_916_, v_e_917_, v_v_918_, v_noIndexAtArgs_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertIfSpecific___boxed(lean_object* v_00_u03b1_926_, lean_object* v_inst_927_, lean_object* v_d_928_, lean_object* v_e_929_, lean_object* v_v_930_, lean_object* v_noIndexAtArgs_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_){
_start:
{
uint8_t v_noIndexAtArgs_boxed_937_; lean_object* v_res_938_; 
v_noIndexAtArgs_boxed_937_ = lean_unbox(v_noIndexAtArgs_931_);
v_res_938_ = l_Lean_Meta_DiscrTree_insertIfSpecific(v_00_u03b1_926_, v_inst_927_, v_d_928_, v_e_929_, v_v_930_, v_noIndexAtArgs_boxed_937_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
lean_dec(v_a_935_);
lean_dec_ref(v_a_934_);
lean_dec(v_a_933_);
lean_dec_ref(v_a_932_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(lean_object* v_declName_939_, lean_object* v___y_940_){
_start:
{
lean_object* v___x_942_; lean_object* v_env_943_; uint8_t v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_942_ = lean_st_ref_get(v___y_940_);
v_env_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc_ref(v_env_943_);
lean_dec(v___x_942_);
v___x_944_ = l_Lean_isRecCore(v_env_943_, v_declName_939_);
v___x_945_ = lean_box(v___x_944_);
v___x_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg___boxed(lean_object* v_declName_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_declName_947_, v___y_948_);
lean_dec(v___y_948_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(lean_object* v_declName_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_declName_951_, v___y_955_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___boxed(lean_object* v_declName_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v_res_964_; 
v_res_964_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1(v_declName_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(lean_object* v_a_965_, lean_object* v_b_966_){
_start:
{
lean_object* v_array_968_; lean_object* v_start_969_; lean_object* v_stop_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_987_; 
v_array_968_ = lean_ctor_get(v_a_965_, 0);
v_start_969_ = lean_ctor_get(v_a_965_, 1);
v_stop_970_ = lean_ctor_get(v_a_965_, 2);
v_isSharedCheck_987_ = !lean_is_exclusive(v_a_965_);
if (v_isSharedCheck_987_ == 0)
{
v___x_972_ = v_a_965_;
v_isShared_973_ = v_isSharedCheck_987_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_stop_970_);
lean_inc(v_start_969_);
lean_inc(v_array_968_);
lean_dec(v_a_965_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_987_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
uint8_t v___x_974_; 
v___x_974_ = lean_nat_dec_lt(v_start_969_, v_stop_970_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; 
lean_del_object(v___x_972_);
lean_dec(v_stop_970_);
lean_dec(v_start_969_);
lean_dec_ref(v_array_968_);
v___x_975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_975_, 0, v_b_966_);
return v___x_975_;
}
else
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_980_; 
v___x_976_ = lean_box(0);
v___x_977_ = lean_unsigned_to_nat(1u);
v___x_978_ = lean_nat_add(v_start_969_, v___x_977_);
lean_inc_ref(v_array_968_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 1, v___x_978_);
v___x_980_ = v___x_972_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_array_968_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_978_);
lean_ctor_set(v_reuseFailAlloc_986_, 2, v_stop_970_);
v___x_980_ = v_reuseFailAlloc_986_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_981_; uint8_t v___x_982_; 
v___x_981_ = lean_array_fget(v_array_968_, v_start_969_);
lean_dec(v_start_969_);
lean_dec_ref(v_array_968_);
v___x_982_ = l_Lean_Expr_hasExprMVar(v___x_981_);
lean_dec(v___x_981_);
if (v___x_982_ == 0)
{
v_a_965_ = v___x_980_;
v_b_966_ = v___x_976_;
goto _start;
}
else
{
lean_object* v___x_984_; 
v___x_984_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_984_) == 0)
{
lean_dec_ref_known(v___x_984_, 1);
v_a_965_ = v___x_980_;
v_b_966_ = v___x_976_;
goto _start;
}
else
{
lean_dec_ref(v___x_980_);
return v___x_984_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg___boxed(lean_object* v_a_988_, lean_object* v_b_989_, lean_object* v___y_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_a_988_, v_b_989_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_992_, lean_object* v___y_993_){
_start:
{
lean_object* v___x_995_; lean_object* v_env_996_; uint8_t v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_995_ = lean_st_ref_get(v___y_993_);
v_env_996_ = lean_ctor_get(v___x_995_, 0);
lean_inc_ref(v_env_996_);
lean_dec(v___x_995_);
v___x_997_ = l_Lean_getReducibilityStatusCore(v_env_996_, v_declName_992_);
v___x_998_ = lean_box(v___x_997_);
v___x_999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_999_, 0, v___x_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1000_, v___y_1001_);
lean_dec(v___y_1001_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(lean_object* v_declName_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
lean_object* v___x_1010_; lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1025_; 
v___x_1010_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1004_, v___y_1008_);
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1025_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1013_ = v___x_1010_;
v_isShared_1014_ = v_isSharedCheck_1025_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v___x_1010_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1025_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
uint8_t v___x_1021_; 
v___x_1021_ = lean_unbox(v_a_1011_);
lean_dec(v_a_1011_);
if (v___x_1021_ == 0)
{
uint8_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
lean_del_object(v___x_1013_);
v___x_1022_ = 1;
v___x_1023_ = lean_box(v___x_1022_);
v___x_1024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
else
{
goto v___jp_1015_;
}
v___jp_1015_:
{
uint8_t v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1019_; 
v___x_1016_ = 0;
v___x_1017_ = lean_box(v___x_1016_);
if (v_isShared_1014_ == 0)
{
lean_ctor_set(v___x_1013_, 0, v___x_1017_);
v___x_1019_ = v___x_1013_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_1017_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
return v___x_1019_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0___boxed(lean_object* v_declName_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
return v_res_1032_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3(void){
_start:
{
lean_object* v___x_1041_; lean_object* v_dummy_1042_; 
v___x_1041_ = lean_box(0);
v_dummy_1042_ = l_Lean_Expr_sort___override(v___x_1041_);
return v_dummy_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(lean_object* v_e_1043_, uint8_t v_isMatch_1044_, uint8_t v_root_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1043_, v_root_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
if (lean_obj_tag(v___x_1051_) == 0)
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1208_; 
v_a_1052_ = lean_ctor_get(v___x_1051_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1051_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1054_ = v___x_1051_;
v_isShared_1055_ = v_isSharedCheck_1208_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v___x_1051_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1208_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___y_1057_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; 
if (v_root_1045_ == 0)
{
lean_object* v___x_1196_; 
lean_inc(v_a_1052_);
v___x_1196_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_toNatLit_x3f(v_a_1052_);
if (lean_obj_tag(v___x_1196_) == 0)
{
v___y_1067_ = v_a_1046_;
v___y_1068_ = v_a_1047_;
v___y_1069_ = v_a_1048_;
v___y_1070_ = v_a_1049_;
goto v___jp_1066_;
}
else
{
lean_object* v_val_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1207_; 
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_val_1197_ = lean_ctor_get(v___x_1196_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1196_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1199_ = v___x_1196_;
v_isShared_1200_ = v_isSharedCheck_1207_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_val_1197_);
lean_dec(v___x_1196_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1207_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1202_; 
if (v_isShared_1200_ == 0)
{
lean_ctor_set_tag(v___x_1199_, 2);
v___x_1202_ = v___x_1199_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_val_1197_);
v___x_1202_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1203_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1204_);
return v___x_1205_;
}
}
}
}
else
{
v___y_1067_ = v_a_1046_;
v___y_1068_ = v_a_1047_;
v___y_1069_ = v_a_1048_;
v___y_1070_ = v_a_1049_;
goto v___jp_1066_;
}
v___jp_1056_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1064_; 
v___x_1058_ = l_Lean_Expr_getAppNumArgs(v_a_1052_);
lean_inc(v___x_1058_);
v___x_1059_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___y_1057_);
lean_ctor_set(v___x_1059_, 1, v___x_1058_);
v___x_1060_ = lean_mk_empty_array_with_capacity(v___x_1058_);
lean_dec(v___x_1058_);
v___x_1061_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1052_, v___x_1060_);
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1059_);
lean_ctor_set(v___x_1062_, 1, v___x_1061_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 0, v___x_1062_);
v___x_1064_ = v___x_1054_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v___x_1062_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
return v___x_1064_;
}
}
v___jp_1066_:
{
lean_object* v___x_1071_; 
v___x_1071_ = l_Lean_Expr_getAppFn(v_a_1052_);
switch(lean_obj_tag(v___x_1071_))
{
case 1:
{
lean_object* v_fvarId_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
lean_del_object(v___x_1054_);
v_fvarId_1072_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_fvarId_1072_);
lean_dec_ref_known(v___x_1071_, 1);
v___x_1073_ = l_Lean_Expr_getAppNumArgs(v_a_1052_);
lean_inc(v___x_1073_);
v___x_1074_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1074_, 0, v_fvarId_1072_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = lean_mk_empty_array_with_capacity(v___x_1073_);
lean_dec(v___x_1073_);
v___x_1076_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1052_, v___x_1075_);
v___x_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1074_);
lean_ctor_set(v___x_1077_, 1, v___x_1076_);
v___x_1078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1078_, 0, v___x_1077_);
return v___x_1078_;
}
case 2:
{
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
if (v_isMatch_1044_ == 0)
{
lean_object* v_mvarId_1079_; lean_object* v___x_1080_; uint8_t v_isDefEqStuckEx_1081_; 
v_mvarId_1079_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_mvarId_1079_);
lean_dec_ref_known(v___x_1071_, 1);
v___x_1080_ = l_Lean_Meta_Context_config(v___y_1067_);
v_isDefEqStuckEx_1081_ = lean_ctor_get_uint8(v___x_1080_, 4);
lean_dec_ref(v___x_1080_);
if (v_isDefEqStuckEx_1081_ == 0)
{
lean_object* v___x_1082_; 
v___x_1082_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1079_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_);
if (lean_obj_tag(v___x_1082_) == 0)
{
lean_object* v_a_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1096_; 
v_a_1083_ = lean_ctor_get(v___x_1082_, 0);
v_isSharedCheck_1096_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1085_ = v___x_1082_;
v_isShared_1086_ = v_isSharedCheck_1096_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_a_1083_);
lean_dec(v___x_1082_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1096_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
uint8_t v___x_1087_; 
v___x_1087_ = lean_unbox(v_a_1083_);
lean_dec(v_a_1083_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; lean_object* v___x_1090_; 
v___x_1088_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1088_);
v___x_1090_ = v___x_1085_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___x_1088_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
return v___x_1090_;
}
}
else
{
lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1092_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1092_);
v___x_1094_ = v___x_1085_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_1092_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
else
{
lean_object* v_a_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1104_; 
v_a_1097_ = lean_ctor_get(v___x_1082_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1099_ = v___x_1082_;
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_a_1097_);
lean_dec(v___x_1082_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1102_; 
if (v_isShared_1100_ == 0)
{
v___x_1102_ = v___x_1099_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_a_1097_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
return v___x_1102_;
}
}
}
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
lean_dec(v_mvarId_1079_);
v___x_1105_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__1));
v___x_1106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
return v___x_1106_;
}
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_dec_ref_known(v___x_1071_, 1);
v___x_1107_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
v___x_1108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
return v___x_1108_;
}
}
case 4:
{
lean_object* v_declName_1109_; lean_object* v___x_1110_; uint8_t v_isDefEqStuckEx_1111_; 
v_declName_1109_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_declName_1109_);
lean_dec_ref_known(v___x_1071_, 2);
v___x_1110_ = l_Lean_Meta_Context_config(v___y_1067_);
v_isDefEqStuckEx_1111_ = lean_ctor_get_uint8(v___x_1110_, 4);
lean_dec_ref(v___x_1110_);
if (v_isDefEqStuckEx_1111_ == 0)
{
v___y_1057_ = v_declName_1109_;
goto v___jp_1056_;
}
else
{
uint8_t v___x_1112_; 
v___x_1112_ = l_Lean_Expr_hasExprMVar(v_a_1052_);
if (v___x_1112_ == 0)
{
v___y_1057_ = v_declName_1109_;
goto v___jp_1056_;
}
else
{
lean_object* v___x_1113_; 
lean_inc(v_declName_1109_);
v___x_1113_ = l_Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0(v_declName_1109_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_);
if (lean_obj_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; uint8_t v___x_1115_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1113_, 1);
v___x_1115_ = lean_unbox(v_a_1114_);
lean_dec(v_a_1114_);
if (v___x_1115_ == 0)
{
lean_object* v___x_1116_; lean_object* v_env_1117_; lean_object* v___x_1118_; 
v___x_1116_ = lean_st_ref_get(v___y_1070_);
v_env_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc_ref(v_env_1117_);
lean_dec(v___x_1116_);
v___x_1118_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1117_, v_a_1052_);
if (lean_obj_tag(v___x_1118_) == 0)
{
lean_object* v___x_1119_; lean_object* v_a_1120_; uint8_t v___x_1121_; 
lean_inc(v_declName_1109_);
v___x_1119_ = l_Lean_isRec___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__1___redArg(v_declName_1109_, v___y_1070_);
v_a_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_a_1120_);
lean_dec_ref(v___x_1119_);
v___x_1121_ = lean_unbox(v_a_1120_);
lean_dec(v_a_1120_);
if (v___x_1121_ == 0)
{
v___y_1057_ = v_declName_1109_;
goto v___jp_1056_;
}
else
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1122_) == 0)
{
lean_dec_ref_known(v___x_1122_, 1);
v___y_1057_ = v_declName_1109_;
goto v___jp_1056_;
}
else
{
lean_object* v_a_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1130_; 
lean_dec(v_declName_1109_);
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1125_ = v___x_1122_;
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_a_1123_);
lean_dec(v___x_1122_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1128_; 
if (v_isShared_1126_ == 0)
{
v___x_1128_ = v___x_1125_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_a_1123_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
}
}
}
else
{
lean_object* v_val_1131_; lean_object* v_numDiscrs_1132_; lean_object* v_nargs_1133_; lean_object* v_dummy_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v_val_1131_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_val_1131_);
lean_dec_ref_known(v___x_1118_, 1);
v_numDiscrs_1132_ = lean_ctor_get(v_val_1131_, 1);
lean_inc(v_numDiscrs_1132_);
v_nargs_1133_ = l_Lean_Expr_getAppNumArgs(v_a_1052_);
v_dummy_1134_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3, &l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3_once, _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__3);
lean_inc(v_nargs_1133_);
v___x_1135_ = lean_mk_array(v_nargs_1133_, v_dummy_1134_);
v___x_1136_ = lean_unsigned_to_nat(1u);
v___x_1137_ = lean_nat_sub(v_nargs_1133_, v___x_1136_);
lean_dec(v_nargs_1133_);
lean_inc(v_a_1052_);
v___x_1138_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_1052_, v___x_1135_, v___x_1137_);
v___x_1139_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v_val_1131_);
lean_dec(v_val_1131_);
v___x_1140_ = lean_nat_add(v___x_1139_, v_numDiscrs_1132_);
lean_dec(v_numDiscrs_1132_);
v___x_1141_ = l_Array_toSubarray___redArg(v___x_1138_, v___x_1139_, v___x_1140_);
v___x_1142_ = lean_box(0);
v___x_1143_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v___x_1141_, v___x_1142_);
if (lean_obj_tag(v___x_1143_) == 0)
{
lean_dec_ref_known(v___x_1143_, 1);
v___y_1057_ = v_declName_1109_;
goto v___jp_1056_;
}
else
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
lean_dec(v_declName_1109_);
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1146_ = v___x_1143_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1143_);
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
else
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1152_) == 0)
{
lean_dec_ref_known(v___x_1152_, 1);
v___y_1057_ = v_declName_1109_;
goto v___jp_1056_;
}
else
{
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
lean_dec(v_declName_1109_);
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_a_1153_ = lean_ctor_get(v___x_1152_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1152_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1152_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1152_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
}
}
else
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec(v_declName_1109_);
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_a_1161_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1113_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1113_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
}
}
case 7:
{
lean_object* v_binderType_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_binderType_1169_ = lean_ctor_get(v___x_1071_, 1);
lean_inc_ref(v_binderType_1169_);
lean_dec_ref_known(v___x_1071_, 3);
v___x_1170_ = lean_box(5);
v___x_1171_ = lean_unsigned_to_nat(1u);
v___x_1172_ = lean_mk_empty_array_with_capacity(v___x_1171_);
v___x_1173_ = lean_array_push(v___x_1172_, v_binderType_1169_);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1170_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
v___x_1175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
return v___x_1175_;
}
case 9:
{
lean_object* v_a_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v_a_1176_ = lean_ctor_get(v___x_1071_, 0);
lean_inc_ref(v_a_1176_);
lean_dec_ref_known(v___x_1071_, 1);
v___x_1177_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1177_, 0, v_a_1176_);
v___x_1178_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_1179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1177_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
v___x_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
return v___x_1180_;
}
case 11:
{
lean_object* v_typeName_1181_; lean_object* v_idx_1182_; lean_object* v_struct_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
lean_del_object(v___x_1054_);
v_typeName_1181_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_typeName_1181_);
v_idx_1182_ = lean_ctor_get(v___x_1071_, 1);
lean_inc(v_idx_1182_);
v_struct_1183_ = lean_ctor_get(v___x_1071_, 2);
lean_inc_ref(v_struct_1183_);
lean_dec_ref_known(v___x_1071_, 3);
v___x_1184_ = l_Lean_Expr_getAppNumArgs(v_a_1052_);
lean_inc(v___x_1184_);
v___x_1185_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1185_, 0, v_typeName_1181_);
lean_ctor_set(v___x_1185_, 1, v_idx_1182_);
lean_ctor_set(v___x_1185_, 2, v___x_1184_);
v___x_1186_ = lean_unsigned_to_nat(1u);
v___x_1187_ = lean_mk_empty_array_with_capacity(v___x_1186_);
v___x_1188_ = lean_array_push(v___x_1187_, v_struct_1183_);
v___x_1189_ = lean_mk_empty_array_with_capacity(v___x_1184_);
lean_dec(v___x_1184_);
v___x_1190_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1052_, v___x_1189_);
v___x_1191_ = l_Array_append___redArg(v___x_1188_, v___x_1190_);
lean_dec_ref(v___x_1190_);
v___x_1192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1185_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
v___x_1193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1193_, 0, v___x_1192_);
return v___x_1193_;
}
default: 
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
lean_dec_ref(v___x_1071_);
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v___x_1194_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__2));
v___x_1195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
return v___x_1195_;
}
}
}
}
}
else
{
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1216_; 
v_a_1209_ = lean_ctor_get(v___x_1051_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1051_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1211_ = v___x_1051_;
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v___x_1051_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
if (v_isShared_1212_ == 0)
{
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v_a_1209_);
v___x_1214_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
return v___x_1214_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___boxed(lean_object* v_e_1217_, lean_object* v_isMatch_1218_, lean_object* v_root_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
uint8_t v_isMatch_boxed_1225_; uint8_t v_root_boxed_1226_; lean_object* v_res_1227_; 
v_isMatch_boxed_1225_ = lean_unbox(v_isMatch_1218_);
v_root_boxed_1226_ = lean_unbox(v_root_1219_);
v_res_1227_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1217_, v_isMatch_boxed_1225_, v_root_boxed_1226_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_);
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___redArg(v_declName_1228_, v___y_1232_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__0_spec__0(v_declName_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(lean_object* v_inst_1242_, lean_object* v_R_1243_, lean_object* v_a_1244_, lean_object* v_b_1245_, lean_object* v_c_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v___x_1252_; 
v___x_1252_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___redArg(v_a_1244_, v_b_1245_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2___boxed(lean_object* v_inst_1253_, lean_object* v_R_1254_, lean_object* v_a_1255_, lean_object* v_b_1256_, lean_object* v_c_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs_spec__2(v_inst_1253_, v_R_1254_, v_a_1255_, v_b_1256_, v_c_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
lean_dec(v___y_1261_);
lean_dec_ref(v___y_1260_);
lean_dec(v___y_1259_);
lean_dec_ref(v___y_1258_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(lean_object* v_e_1264_, uint8_t v_root_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_){
_start:
{
uint8_t v___x_1271_; lean_object* v___x_1272_; 
v___x_1271_ = 1;
v___x_1272_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1264_, v___x_1271_, v_root_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs___boxed(lean_object* v_e_1273_, lean_object* v_root_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
uint8_t v_root_boxed_1280_; lean_object* v_res_1281_; 
v_root_boxed_1280_ = lean_unbox(v_root_1274_);
v_res_1281_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchKeyArgs(v_e_1273_, v_root_boxed_1280_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_);
lean_dec(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(lean_object* v_e_1282_, uint8_t v_root_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_){
_start:
{
uint8_t v___x_1289_; lean_object* v___x_1290_; 
v___x_1289_ = 0;
v___x_1290_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1282_, v___x_1289_, v_root_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs___boxed(lean_object* v_e_1291_, lean_object* v_root_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
uint8_t v_root_boxed_1298_; lean_object* v_res_1299_; 
v_root_boxed_1298_ = lean_unbox(v_root_1292_);
v_res_1299_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnifyKeyArgs(v_e_1291_, v_root_boxed_1298_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1300_, lean_object* v_vals_1301_, lean_object* v_i_1302_, lean_object* v_k_1303_){
_start:
{
lean_object* v___x_1304_; uint8_t v___x_1305_; 
v___x_1304_ = lean_array_get_size(v_keys_1300_);
v___x_1305_ = lean_nat_dec_lt(v_i_1302_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; 
lean_dec(v_i_1302_);
v___x_1306_ = lean_box(0);
return v___x_1306_;
}
else
{
lean_object* v_k_x27_1307_; uint8_t v___x_1308_; 
v_k_x27_1307_ = lean_array_fget_borrowed(v_keys_1300_, v_i_1302_);
v___x_1308_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_1303_, v_k_x27_1307_);
if (v___x_1308_ == 0)
{
lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1309_ = lean_unsigned_to_nat(1u);
v___x_1310_ = lean_nat_add(v_i_1302_, v___x_1309_);
lean_dec(v_i_1302_);
v_i_1302_ = v___x_1310_;
goto _start;
}
else
{
lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1312_ = lean_array_fget_borrowed(v_vals_1301_, v_i_1302_);
lean_dec(v_i_1302_);
lean_inc(v___x_1312_);
v___x_1313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1312_);
return v___x_1313_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1314_, lean_object* v_vals_1315_, lean_object* v_i_1316_, lean_object* v_k_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1314_, v_vals_1315_, v_i_1316_, v_k_1317_);
lean_dec(v_k_1317_);
lean_dec_ref(v_vals_1315_);
lean_dec_ref(v_keys_1314_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(lean_object* v_x_1319_, size_t v_x_1320_, lean_object* v_x_1321_){
_start:
{
if (lean_obj_tag(v_x_1319_) == 0)
{
lean_object* v_es_1322_; lean_object* v___x_1323_; size_t v___x_1324_; size_t v___x_1325_; lean_object* v_j_1326_; lean_object* v___x_1327_; 
v_es_1322_ = lean_ctor_get(v_x_1319_, 0);
v___x_1323_ = lean_box(2);
v___x_1324_ = ((size_t)31ULL);
v___x_1325_ = lean_usize_land(v_x_1320_, v___x_1324_);
v_j_1326_ = lean_usize_to_nat(v___x_1325_);
v___x_1327_ = lean_array_get_borrowed(v___x_1323_, v_es_1322_, v_j_1326_);
lean_dec(v_j_1326_);
switch(lean_obj_tag(v___x_1327_))
{
case 0:
{
lean_object* v_key_1328_; lean_object* v_val_1329_; uint8_t v___x_1330_; 
v_key_1328_ = lean_ctor_get(v___x_1327_, 0);
v_val_1329_ = lean_ctor_get(v___x_1327_, 1);
v___x_1330_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_1321_, v_key_1328_);
if (v___x_1330_ == 0)
{
lean_object* v___x_1331_; 
v___x_1331_ = lean_box(0);
return v___x_1331_;
}
else
{
lean_object* v___x_1332_; 
lean_inc(v_val_1329_);
v___x_1332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1332_, 0, v_val_1329_);
return v___x_1332_;
}
}
case 1:
{
lean_object* v_node_1333_; size_t v___x_1334_; size_t v___x_1335_; 
v_node_1333_ = lean_ctor_get(v___x_1327_, 0);
v___x_1334_ = ((size_t)5ULL);
v___x_1335_ = lean_usize_shift_right(v_x_1320_, v___x_1334_);
v_x_1319_ = v_node_1333_;
v_x_1320_ = v___x_1335_;
goto _start;
}
default: 
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_box(0);
return v___x_1337_;
}
}
}
else
{
lean_object* v_ks_1338_; lean_object* v_vs_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v_ks_1338_ = lean_ctor_get(v_x_1319_, 0);
v_vs_1339_ = lean_ctor_get(v_x_1319_, 1);
v___x_1340_ = lean_unsigned_to_nat(0u);
v___x_1341_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_ks_1338_, v_vs_1339_, v___x_1340_, v_x_1321_);
return v___x_1341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg___boxed(lean_object* v_x_1342_, lean_object* v_x_1343_, lean_object* v_x_1344_){
_start:
{
size_t v_x_209__boxed_1345_; lean_object* v_res_1346_; 
v_x_209__boxed_1345_ = lean_unbox_usize(v_x_1343_);
lean_dec(v_x_1343_);
v_res_1346_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1342_, v_x_209__boxed_1345_, v_x_1344_);
lean_dec(v_x_1344_);
lean_dec_ref(v_x_1342_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(lean_object* v_x_1347_, lean_object* v_x_1348_){
_start:
{
uint64_t v___x_1349_; size_t v___x_1350_; lean_object* v___x_1351_; 
v___x_1349_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_1348_);
v___x_1350_ = lean_uint64_to_usize(v___x_1349_);
v___x_1351_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1347_, v___x_1350_, v_x_1348_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg___boxed(lean_object* v_x_1352_, lean_object* v_x_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1352_, v_x_1353_);
lean_dec(v_x_1353_);
lean_dec_ref(v_x_1352_);
return v_res_1354_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1(void){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v_result_1359_; lean_object* v___x_1360_; 
v___x_1357_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_1358_ = lean_unsigned_to_nat(8u);
v_result_1359_ = lean_mk_empty_array_with_capacity(v___x_1358_);
v___x_1360_ = l_Array_append___redArg(v_result_1359_, v___x_1357_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(lean_object* v_d_1361_){
_start:
{
lean_object* v___x_1362_; lean_object* v_result_1363_; lean_object* v_val_1365_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1362_ = lean_unsigned_to_nat(8u);
v_result_1363_ = lean_mk_empty_array_with_capacity(v___x_1362_);
v___x_1369_ = lean_box(0);
v___x_1370_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1361_, v___x_1369_);
if (lean_obj_tag(v___x_1370_) == 0)
{
return v_result_1363_;
}
else
{
lean_object* v_val_1371_; 
v_val_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_val_1371_);
lean_dec_ref_known(v___x_1370_, 1);
switch(lean_obj_tag(v_val_1371_))
{
case 2:
{
lean_object* v___x_1372_; 
v___x_1372_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1371_);
v_val_1365_ = v___x_1372_;
goto v___jp_1364_;
}
case 3:
{
lean_object* v___x_1373_; 
v___x_1373_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_1371_);
v_val_1365_ = v___x_1373_;
goto v___jp_1364_;
}
default: 
{
v_val_1365_ = v_val_1371_;
goto v___jp_1364_;
}
}
}
v___jp_1364_:
{
if (lean_obj_tag(v_val_1365_) == 0)
{
lean_object* v___x_1366_; 
lean_dec_ref_known(v_val_1365_, 2);
lean_dec_ref(v_result_1363_);
v___x_1366_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1, &l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__1);
return v___x_1366_;
}
else
{
lean_object* v_vs_1367_; lean_object* v___x_1368_; 
v_vs_1367_ = lean_ctor_get(v_val_1365_, 0);
lean_inc_ref(v_vs_1367_);
lean_dec_ref_known(v_val_1365_, 2);
v___x_1368_ = l_Array_append___redArg(v_result_1363_, v_vs_1367_);
lean_dec_ref(v_vs_1367_);
return v___x_1368_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___boxed(lean_object* v_d_1374_){
_start:
{
lean_object* v_res_1375_; 
v_res_1375_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1374_);
lean_dec_ref(v_d_1374_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(lean_object* v_00_u03b1_1376_, lean_object* v_d_1377_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_1379_, lean_object* v_d_1380_){
_start:
{
lean_object* v_res_1381_; 
v_res_1381_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult(v_00_u03b1_1379_, v_d_1380_);
lean_dec_ref(v_d_1380_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(lean_object* v_00_u03b2_1382_, lean_object* v_x_1383_, lean_object* v_x_1384_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_x_1383_, v_x_1384_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___boxed(lean_object* v_00_u03b2_1386_, lean_object* v_x_1387_, lean_object* v_x_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0(v_00_u03b2_1386_, v_x_1387_, v_x_1388_);
lean_dec(v_x_1388_);
lean_dec_ref(v_x_1387_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(lean_object* v_00_u03b2_1390_, lean_object* v_x_1391_, size_t v_x_1392_, lean_object* v_x_1393_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___redArg(v_x_1391_, v_x_1392_, v_x_1393_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1395_, lean_object* v_x_1396_, lean_object* v_x_1397_, lean_object* v_x_1398_){
_start:
{
size_t v_x_322__boxed_1399_; lean_object* v_res_1400_; 
v_x_322__boxed_1399_ = lean_unbox_usize(v_x_1397_);
lean_dec(v_x_1397_);
v_res_1400_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0(v_00_u03b2_1395_, v_x_1396_, v_x_322__boxed_1399_, v_x_1398_);
lean_dec(v_x_1398_);
lean_dec_ref(v_x_1396_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1401_, lean_object* v_keys_1402_, lean_object* v_vals_1403_, lean_object* v_heq_1404_, lean_object* v_i_1405_, lean_object* v_k_1406_){
_start:
{
lean_object* v___x_1407_; 
v___x_1407_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___redArg(v_keys_1402_, v_vals_1403_, v_i_1405_, v_k_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1408_, lean_object* v_keys_1409_, lean_object* v_vals_1410_, lean_object* v_heq_1411_, lean_object* v_i_1412_, lean_object* v_k_1413_){
_start:
{
lean_object* v_res_1414_; 
v_res_1414_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0_spec__0_spec__1(v_00_u03b2_1408_, v_keys_1409_, v_vals_1410_, v_heq_1411_, v_i_1412_, v_k_1413_);
lean_dec(v_k_1413_);
lean_dec_ref(v_vals_1410_);
lean_dec_ref(v_keys_1409_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(lean_object* v_todo_1415_, lean_object* v_ks_1416_, lean_object* v_i_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
lean_object* v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = lean_array_get_size(v_ks_1416_);
v___x_1424_ = lean_nat_dec_lt(v_i_1417_, v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
lean_dec(v_i_1417_);
v___x_1425_ = lean_array_get_size(v_todo_1415_);
lean_dec_ref(v_todo_1415_);
v___x_1426_ = lean_unsigned_to_nat(0u);
v___x_1427_ = lean_nat_dec_eq(v___x_1425_, v___x_1426_);
v___x_1428_ = lean_box(v___x_1427_);
v___x_1429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1428_);
return v___x_1429_;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
v___x_1430_ = lean_array_get_size(v_todo_1415_);
v___x_1431_ = lean_unsigned_to_nat(0u);
v___x_1432_ = lean_nat_dec_eq(v___x_1430_, v___x_1431_);
if (v___x_1432_ == 0)
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v_e_1436_; lean_object* v_todo_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; uint8_t v___x_1440_; 
v___x_1433_ = l_Lean_instInhabitedExpr;
v___x_1434_ = lean_unsigned_to_nat(1u);
v___x_1435_ = lean_nat_sub(v___x_1430_, v___x_1434_);
v_e_1436_ = lean_array_get(v___x_1433_, v_todo_1415_, v___x_1435_);
lean_dec(v___x_1435_);
v_todo_1437_ = lean_array_pop(v_todo_1415_);
v___x_1438_ = lean_array_fget_borrowed(v_ks_1416_, v_i_1417_);
v___x_1439_ = lean_box(0);
v___x_1440_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1438_, v___x_1439_);
if (v___x_1440_ == 0)
{
lean_object* v___x_1441_; 
v___x_1441_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1436_, v___x_1424_, v___x_1440_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
if (lean_obj_tag(v___x_1441_) == 0)
{
lean_object* v_a_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1456_; 
v_a_1442_ = lean_ctor_get(v___x_1441_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1441_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1444_ = v___x_1441_;
v_isShared_1445_ = v_isSharedCheck_1456_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_a_1442_);
lean_dec(v___x_1441_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1456_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v_fst_1446_; lean_object* v_snd_1447_; uint8_t v___x_1448_; 
v_fst_1446_ = lean_ctor_get(v_a_1442_, 0);
lean_inc(v_fst_1446_);
v_snd_1447_ = lean_ctor_get(v_a_1442_, 1);
lean_inc(v_snd_1447_);
lean_dec(v_a_1442_);
v___x_1448_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_1438_, v_fst_1446_);
lean_dec(v_fst_1446_);
if (v___x_1448_ == 0)
{
lean_object* v___x_1449_; lean_object* v___x_1451_; 
lean_dec(v_snd_1447_);
lean_dec_ref(v_todo_1437_);
lean_dec(v_i_1417_);
v___x_1449_ = lean_box(v___x_1448_);
if (v_isShared_1445_ == 0)
{
lean_ctor_set(v___x_1444_, 0, v___x_1449_);
v___x_1451_ = v___x_1444_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v___x_1449_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
return v___x_1451_;
}
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; 
lean_del_object(v___x_1444_);
v___x_1453_ = l_Array_append___redArg(v_todo_1437_, v_snd_1447_);
lean_dec(v_snd_1447_);
v___x_1454_ = lean_nat_add(v_i_1417_, v___x_1434_);
lean_dec(v_i_1417_);
v_todo_1415_ = v___x_1453_;
v_i_1417_ = v___x_1454_;
goto _start;
}
}
}
else
{
lean_object* v_a_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1464_; 
lean_dec_ref(v_todo_1437_);
lean_dec(v_i_1417_);
v_a_1457_ = lean_ctor_get(v___x_1441_, 0);
v_isSharedCheck_1464_ = !lean_is_exclusive(v___x_1441_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1459_ = v___x_1441_;
v_isShared_1460_ = v_isSharedCheck_1464_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_a_1457_);
lean_dec(v___x_1441_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1464_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v___x_1462_; 
if (v_isShared_1460_ == 0)
{
v___x_1462_ = v___x_1459_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v_a_1457_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
}
}
else
{
lean_object* v___x_1465_; 
lean_dec(v_e_1436_);
v___x_1465_ = lean_nat_add(v_i_1417_, v___x_1434_);
lean_dec(v_i_1417_);
v_todo_1415_ = v_todo_1437_;
v_i_1417_ = v___x_1465_;
goto _start;
}
}
else
{
uint8_t v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; 
lean_dec(v_i_1417_);
lean_dec_ref(v_todo_1415_);
v___x_1467_ = 0;
v___x_1468_ = lean_box(v___x_1467_);
v___x_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1468_);
return v___x_1469_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1___boxed(lean_object* v_todo_1470_, lean_object* v_ks_1471_, lean_object* v_i_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v_res_1478_; 
v_res_1478_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1470_, v_ks_1471_, v_i_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec_ref(v_ks_1471_);
return v_res_1478_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object* v_a_1479_, lean_object* v_b_1480_){
_start:
{
lean_object* v_fst_1481_; lean_object* v_fst_1482_; uint8_t v___x_1483_; 
v_fst_1481_ = lean_ctor_get(v_a_1479_, 0);
v_fst_1482_ = lean_ctor_get(v_b_1480_, 0);
v___x_1483_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_1481_, v_fst_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_a_1484_, lean_object* v_b_1485_){
_start:
{
uint8_t v_res_1486_; lean_object* v_r_1487_; 
v_res_1486_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1484_, v_b_1485_);
lean_dec_ref(v_b_1485_);
lean_dec_ref(v_a_1484_);
v_r_1487_ = lean_box(v_res_1486_);
return v_r_1487_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(lean_object* v_as_1488_, lean_object* v_k_1489_, lean_object* v_x_1490_, lean_object* v_x_1491_){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v_m_1494_; lean_object* v_a_1495_; uint8_t v___x_1496_; 
v___x_1492_ = lean_nat_add(v_x_1490_, v_x_1491_);
v___x_1493_ = lean_unsigned_to_nat(1u);
v_m_1494_ = lean_nat_shiftr(v___x_1492_, v___x_1493_);
lean_dec(v___x_1492_);
v_a_1495_ = lean_array_fget_borrowed(v_as_1488_, v_m_1494_);
v___x_1496_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_1495_, v_k_1489_);
if (v___x_1496_ == 0)
{
uint8_t v___x_1497_; 
lean_dec(v_x_1491_);
v___x_1497_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_k_1489_, v_a_1495_);
if (v___x_1497_ == 0)
{
lean_object* v___x_1498_; 
lean_dec(v_m_1494_);
lean_dec(v_x_1490_);
lean_inc(v_a_1495_);
v___x_1498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1498_, 0, v_a_1495_);
return v___x_1498_;
}
else
{
lean_object* v___x_1499_; uint8_t v___x_1500_; 
v___x_1499_ = lean_unsigned_to_nat(0u);
v___x_1500_ = lean_nat_dec_eq(v_m_1494_, v___x_1499_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; uint8_t v___x_1502_; 
v___x_1501_ = lean_nat_sub(v_m_1494_, v___x_1493_);
lean_dec(v_m_1494_);
v___x_1502_ = lean_nat_dec_lt(v___x_1501_, v_x_1490_);
if (v___x_1502_ == 0)
{
v_x_1491_ = v___x_1501_;
goto _start;
}
else
{
lean_object* v___x_1504_; 
lean_dec(v___x_1501_);
lean_dec(v_x_1490_);
v___x_1504_ = lean_box(0);
return v___x_1504_;
}
}
else
{
lean_object* v___x_1505_; 
lean_dec(v_m_1494_);
lean_dec(v_x_1490_);
v___x_1505_ = lean_box(0);
return v___x_1505_;
}
}
}
else
{
lean_object* v___x_1506_; uint8_t v___x_1507_; 
lean_dec(v_x_1490_);
v___x_1506_ = lean_nat_add(v_m_1494_, v___x_1493_);
lean_dec(v_m_1494_);
v___x_1507_ = lean_nat_dec_le(v___x_1506_, v_x_1491_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
lean_dec(v___x_1506_);
lean_dec(v_x_1491_);
v___x_1508_ = lean_box(0);
return v___x_1508_;
}
else
{
v_x_1490_ = v___x_1506_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object* v_as_1510_, lean_object* v_k_1511_, lean_object* v_x_1512_, lean_object* v_x_1513_){
_start:
{
lean_object* v_res_1514_; 
v_res_1514_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1510_, v_k_1511_, v_x_1512_, v_x_1513_);
lean_dec_ref(v_k_1511_);
lean_dec_ref(v_as_1510_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(lean_object* v_todo_1517_, lean_object* v_c_1518_, lean_object* v_result_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
lean_object* v___y_1526_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v_val_1537_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1546_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v_val_1550_; lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v_result_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1592_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v_val_1596_; lean_object* v___y_1600_; lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v_val_1604_; 
if (lean_obj_tag(v_c_1518_) == 3)
{
lean_object* v_keys_1618_; lean_object* v_i_1619_; lean_object* v_v_1620_; lean_object* v___x_1621_; 
v_keys_1618_ = lean_ctor_get(v_c_1518_, 0);
lean_inc_ref(v_keys_1618_);
v_i_1619_ = lean_ctor_get(v_c_1518_, 1);
lean_inc(v_i_1619_);
v_v_1620_ = lean_ctor_get(v_c_1518_, 2);
lean_inc(v_v_1620_);
lean_dec_ref_known(v_c_1518_, 3);
v___x_1621_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__1(v_todo_1517_, v_keys_1618_, v_i_1619_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
lean_dec_ref(v_keys_1618_);
if (lean_obj_tag(v___x_1621_) == 0)
{
lean_object* v_a_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1634_; 
v_a_1622_ = lean_ctor_get(v___x_1621_, 0);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1621_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1624_ = v___x_1621_;
v_isShared_1625_ = v_isSharedCheck_1634_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_a_1622_);
lean_dec(v___x_1621_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1634_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
uint8_t v___x_1626_; 
v___x_1626_ = lean_unbox(v_a_1622_);
lean_dec(v_a_1622_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1628_; 
lean_dec(v_v_1620_);
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 0, v_result_1519_);
v___x_1628_ = v___x_1624_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_result_1519_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1632_; 
v___x_1630_ = lean_array_push(v_result_1519_, v_v_1620_);
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 0, v___x_1630_);
v___x_1632_ = v___x_1624_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1630_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
}
else
{
lean_object* v_a_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1642_; 
lean_dec(v_v_1620_);
lean_dec_ref(v_result_1519_);
v_a_1635_ = lean_ctor_get(v___x_1621_, 0);
v_isSharedCheck_1642_ = !lean_is_exclusive(v___x_1621_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1637_ = v___x_1621_;
v_isShared_1638_ = v_isSharedCheck_1642_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_a_1635_);
lean_dec(v___x_1621_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1642_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
lean_object* v___x_1640_; 
if (v_isShared_1638_ == 0)
{
v___x_1640_ = v___x_1637_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v_a_1635_);
v___x_1640_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
return v___x_1640_;
}
}
}
}
else
{
lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v_val_1646_; uint8_t v___x_1649_; 
v___x_1643_ = lean_array_get_size(v_todo_1517_);
v___x_1644_ = lean_unsigned_to_nat(0u);
v___x_1649_ = lean_nat_dec_eq(v___x_1643_, v___x_1644_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; lean_object* v_val_1676_; 
v___x_1650_ = l_Lean_instInhabitedExpr;
switch(lean_obj_tag(v_c_1518_))
{
case 2:
{
lean_object* v___x_1681_; 
lean_inc_ref(v_c_1518_);
v___x_1681_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v_val_1676_ = v___x_1681_;
goto v___jp_1675_;
}
case 3:
{
lean_object* v___x_1682_; 
lean_inc_ref(v_c_1518_);
v___x_1682_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v_val_1676_ = v___x_1682_;
goto v___jp_1675_;
}
default: 
{
lean_inc_ref(v_c_1518_);
v_val_1676_ = v_c_1518_;
goto v___jp_1675_;
}
}
v___jp_1651_:
{
lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v_e_1654_; lean_object* v_todo_1655_; uint8_t v___x_1656_; lean_object* v___x_1657_; 
v___x_1652_ = lean_unsigned_to_nat(1u);
v___x_1653_ = lean_nat_sub(v___x_1643_, v___x_1652_);
v_e_1654_ = lean_array_get(v___x_1650_, v_todo_1517_, v___x_1653_);
lean_dec(v___x_1653_);
v_todo_1655_ = lean_array_pop(v_todo_1517_);
v___x_1656_ = 1;
v___x_1657_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1654_, v___x_1656_, v___x_1649_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
if (lean_obj_tag(v___x_1657_) == 0)
{
lean_object* v_a_1658_; 
v_a_1658_ = lean_ctor_get(v___x_1657_, 0);
lean_inc(v_a_1658_);
lean_dec_ref_known(v___x_1657_, 1);
switch(lean_obj_tag(v_c_1518_))
{
case 2:
{
lean_object* v_fst_1659_; lean_object* v_snd_1660_; lean_object* v___x_1661_; 
v_fst_1659_ = lean_ctor_get(v_a_1658_, 0);
lean_inc(v_fst_1659_);
v_snd_1660_ = lean_ctor_get(v_a_1658_, 1);
lean_inc(v_snd_1660_);
lean_dec(v_a_1658_);
lean_inc_ref(v_c_1518_);
v___x_1661_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v___y_1600_ = v_fst_1659_;
v___y_1601_ = v_snd_1660_;
v___y_1602_ = v_todo_1655_;
v___y_1603_ = v___x_1652_;
v_val_1604_ = v___x_1661_;
goto v___jp_1599_;
}
case 3:
{
lean_object* v_fst_1662_; lean_object* v_snd_1663_; lean_object* v___x_1664_; 
v_fst_1662_ = lean_ctor_get(v_a_1658_, 0);
lean_inc(v_fst_1662_);
v_snd_1663_ = lean_ctor_get(v_a_1658_, 1);
lean_inc(v_snd_1663_);
lean_dec(v_a_1658_);
lean_inc_ref(v_c_1518_);
v___x_1664_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v___y_1600_ = v_fst_1662_;
v___y_1601_ = v_snd_1663_;
v___y_1602_ = v_todo_1655_;
v___y_1603_ = v___x_1652_;
v_val_1604_ = v___x_1664_;
goto v___jp_1599_;
}
default: 
{
lean_object* v_fst_1665_; lean_object* v_snd_1666_; 
v_fst_1665_ = lean_ctor_get(v_a_1658_, 0);
lean_inc(v_fst_1665_);
v_snd_1666_ = lean_ctor_get(v_a_1658_, 1);
lean_inc(v_snd_1666_);
lean_dec(v_a_1658_);
lean_inc_ref(v_c_1518_);
v___y_1600_ = v_fst_1665_;
v___y_1601_ = v_snd_1666_;
v___y_1602_ = v_todo_1655_;
v___y_1603_ = v___x_1652_;
v_val_1604_ = v_c_1518_;
goto v___jp_1599_;
}
}
}
else
{
lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1674_; 
lean_dec_ref(v_todo_1655_);
lean_dec_ref(v_result_1519_);
lean_dec_ref(v_c_1518_);
v_a_1667_ = lean_ctor_get(v___x_1657_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1669_ = v___x_1657_;
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1657_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1670_ == 0)
{
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_a_1667_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
}
v___jp_1675_:
{
if (lean_obj_tag(v_val_1676_) == 0)
{
lean_dec_ref_known(v_val_1676_, 2);
goto v___jp_1651_;
}
else
{
lean_object* v_children_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v_children_1677_ = lean_ctor_get(v_val_1676_, 1);
lean_inc_ref(v_children_1677_);
lean_dec_ref_known(v_val_1676_, 2);
v___x_1678_ = lean_array_get_size(v_children_1677_);
lean_dec_ref(v_children_1677_);
v___x_1679_ = lean_nat_dec_eq(v___x_1678_, v___x_1644_);
if (v___x_1679_ == 0)
{
goto v___jp_1651_;
}
else
{
lean_object* v___x_1680_; 
lean_dec_ref(v_c_1518_);
lean_dec_ref(v_todo_1517_);
v___x_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1680_, 0, v_result_1519_);
return v___x_1680_;
}
}
}
}
else
{
lean_dec_ref(v_todo_1517_);
switch(lean_obj_tag(v_c_1518_))
{
case 2:
{
lean_object* v___x_1683_; 
v___x_1683_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v_val_1646_ = v___x_1683_;
goto v___jp_1645_;
}
case 3:
{
lean_object* v___x_1684_; 
v___x_1684_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v_val_1646_ = v___x_1684_;
goto v___jp_1645_;
}
default: 
{
v_val_1646_ = v_c_1518_;
goto v___jp_1645_;
}
}
}
v___jp_1645_:
{
if (lean_obj_tag(v_val_1646_) == 0)
{
lean_object* v___x_1647_; 
lean_dec_ref_known(v_val_1646_, 2);
v___x_1647_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_1526_ = v___x_1647_;
goto v___jp_1525_;
}
else
{
lean_object* v_vs_1648_; 
v_vs_1648_ = lean_ctor_get(v_val_1646_, 0);
lean_inc_ref(v_vs_1648_);
lean_dec_ref_known(v_val_1646_, 2);
v___y_1526_ = v_vs_1648_;
goto v___jp_1525_;
}
}
}
v___jp_1525_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = l_Array_append___redArg(v_result_1519_, v___y_1526_);
lean_dec_ref(v___y_1526_);
v___x_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
return v___x_1528_;
}
v___jp_1529_:
{
lean_object* v___x_1538_; 
v___x_1538_ = l_Array_append___redArg(v___y_1533_, v___y_1532_);
lean_dec_ref(v___y_1532_);
v_todo_1517_ = v___x_1538_;
v_c_1518_ = v_val_1537_;
v_result_1519_ = v___y_1535_;
v___y_1520_ = v___y_1534_;
v___y_1521_ = v___y_1531_;
v___y_1522_ = v___y_1536_;
v___y_1523_ = v___y_1530_;
goto _start;
}
v___jp_1540_:
{
if (lean_obj_tag(v_val_1550_) == 0)
{
lean_object* v_key_1551_; lean_object* v_child_1552_; uint8_t v___x_1553_; 
v_key_1551_ = lean_ctor_get(v_val_1550_, 0);
lean_inc(v_key_1551_);
v_child_1552_ = lean_ctor_get(v_val_1550_, 1);
lean_inc_ref(v_child_1552_);
lean_dec_ref_known(v_val_1550_, 2);
v___x_1553_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1551_, v___y_1541_);
lean_dec(v___y_1541_);
lean_dec(v_key_1551_);
if (v___x_1553_ == 0)
{
lean_object* v___x_1554_; 
lean_dec_ref(v_child_1552_);
lean_dec_ref(v___y_1545_);
lean_dec_ref(v___y_1544_);
v___x_1554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1554_, 0, v___y_1547_);
return v___x_1554_;
}
else
{
v___y_1530_ = v___y_1543_;
v___y_1531_ = v___y_1542_;
v___y_1532_ = v___y_1545_;
v___y_1533_ = v___y_1544_;
v___y_1534_ = v___y_1546_;
v___y_1535_ = v___y_1547_;
v___y_1536_ = v___y_1549_;
v_val_1537_ = v_child_1552_;
goto v___jp_1529_;
}
}
else
{
lean_object* v_children_1555_; lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1574_; 
v_children_1555_ = lean_ctor_get(v_val_1550_, 1);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_val_1550_);
if (v_isSharedCheck_1574_ == 0)
{
lean_object* v_unused_1575_; 
v_unused_1575_ = lean_ctor_get(v_val_1550_, 0);
lean_dec(v_unused_1575_);
v___x_1557_ = v_val_1550_;
v_isShared_1558_ = v_isSharedCheck_1574_;
goto v_resetjp_1556_;
}
else
{
lean_inc(v_children_1555_);
lean_dec(v_val_1550_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1574_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1559_ = lean_unsigned_to_nat(0u);
v___x_1560_ = lean_array_get_size(v_children_1555_);
v___x_1561_ = lean_nat_dec_lt(v___x_1559_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1562_; 
lean_del_object(v___x_1557_);
lean_dec_ref(v_children_1555_);
lean_dec_ref(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1541_);
v___x_1562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1562_, 0, v___y_1547_);
return v___x_1562_;
}
else
{
lean_object* v___x_1563_; uint8_t v___x_1564_; 
v___x_1563_ = lean_nat_sub(v___x_1560_, v___y_1548_);
v___x_1564_ = lean_nat_dec_le(v___x_1559_, v___x_1563_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; 
lean_dec(v___x_1563_);
lean_del_object(v___x_1557_);
lean_dec_ref(v_children_1555_);
lean_dec_ref(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1541_);
v___x_1565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1565_, 0, v___y_1547_);
return v___x_1565_;
}
else
{
lean_object* v___x_1566_; lean_object* v___x_1568_; 
v___x_1566_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_1558_ == 0)
{
lean_ctor_set_tag(v___x_1557_, 0);
lean_ctor_set(v___x_1557_, 1, v___x_1566_);
lean_ctor_set(v___x_1557_, 0, v___y_1541_);
v___x_1568_ = v___x_1557_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v___y_1541_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v___x_1566_);
v___x_1568_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v___x_1569_; 
v___x_1569_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_1555_, v___x_1568_, v___x_1559_, v___x_1563_);
lean_dec_ref(v___x_1568_);
lean_dec_ref(v_children_1555_);
if (lean_obj_tag(v___x_1569_) == 0)
{
lean_object* v___x_1570_; 
lean_dec_ref(v___y_1545_);
lean_dec_ref(v___y_1544_);
v___x_1570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1570_, 0, v___y_1547_);
return v___x_1570_;
}
else
{
lean_object* v_val_1571_; lean_object* v_snd_1572_; 
v_val_1571_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_val_1571_);
lean_dec_ref_known(v___x_1569_, 1);
v_snd_1572_ = lean_ctor_get(v_val_1571_, 1);
lean_inc(v_snd_1572_);
lean_dec(v_val_1571_);
v___y_1530_ = v___y_1543_;
v___y_1531_ = v___y_1542_;
v___y_1532_ = v___y_1545_;
v___y_1533_ = v___y_1544_;
v___y_1534_ = v___y_1546_;
v___y_1535_ = v___y_1547_;
v___y_1536_ = v___y_1549_;
v_val_1537_ = v_snd_1572_;
goto v___jp_1529_;
}
}
}
}
}
}
}
v___jp_1576_:
{
lean_object* v___x_1586_; uint8_t v___x_1587_; 
v___x_1586_ = lean_box(0);
v___x_1587_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___y_1577_, v___x_1586_);
if (v___x_1587_ == 0)
{
switch(lean_obj_tag(v_c_1518_))
{
case 2:
{
lean_object* v___x_1588_; 
v___x_1588_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v___y_1541_ = v___y_1577_;
v___y_1542_ = v___y_1583_;
v___y_1543_ = v___y_1585_;
v___y_1544_ = v___y_1578_;
v___y_1545_ = v___y_1579_;
v___y_1546_ = v___y_1582_;
v___y_1547_ = v_result_1581_;
v___y_1548_ = v___y_1580_;
v___y_1549_ = v___y_1584_;
v_val_1550_ = v___x_1588_;
goto v___jp_1540_;
}
case 3:
{
lean_object* v___x_1589_; 
v___x_1589_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1518_);
v___y_1541_ = v___y_1577_;
v___y_1542_ = v___y_1583_;
v___y_1543_ = v___y_1585_;
v___y_1544_ = v___y_1578_;
v___y_1545_ = v___y_1579_;
v___y_1546_ = v___y_1582_;
v___y_1547_ = v_result_1581_;
v___y_1548_ = v___y_1580_;
v___y_1549_ = v___y_1584_;
v_val_1550_ = v___x_1589_;
goto v___jp_1540_;
}
default: 
{
v___y_1541_ = v___y_1577_;
v___y_1542_ = v___y_1583_;
v___y_1543_ = v___y_1585_;
v___y_1544_ = v___y_1578_;
v___y_1545_ = v___y_1579_;
v___y_1546_ = v___y_1582_;
v___y_1547_ = v_result_1581_;
v___y_1548_ = v___y_1580_;
v___y_1549_ = v___y_1584_;
v_val_1550_ = v_c_1518_;
goto v___jp_1540_;
}
}
}
else
{
lean_object* v___x_1590_; 
lean_dec_ref(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v_c_1518_);
v___x_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1590_, 0, v_result_1581_);
return v___x_1590_;
}
}
v___jp_1591_:
{
lean_object* v___x_1597_; 
lean_inc_ref(v___y_1594_);
v___x_1597_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v___y_1594_, v_val_1596_, v_result_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
if (lean_obj_tag(v___x_1597_) == 0)
{
lean_object* v_a_1598_; 
v_a_1598_ = lean_ctor_get(v___x_1597_, 0);
lean_inc(v_a_1598_);
lean_dec_ref_known(v___x_1597_, 1);
v___y_1577_ = v___y_1592_;
v___y_1578_ = v___y_1594_;
v___y_1579_ = v___y_1593_;
v___y_1580_ = v___y_1595_;
v_result_1581_ = v_a_1598_;
v___y_1582_ = v___y_1520_;
v___y_1583_ = v___y_1521_;
v___y_1584_ = v___y_1522_;
v___y_1585_ = v___y_1523_;
goto v___jp_1576_;
}
else
{
lean_dec_ref(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v_c_1518_);
return v___x_1597_;
}
}
v___jp_1599_:
{
if (lean_obj_tag(v_val_1604_) == 0)
{
lean_object* v_key_1605_; lean_object* v_child_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; 
v_key_1605_ = lean_ctor_get(v_val_1604_, 0);
lean_inc(v_key_1605_);
v_child_1606_ = lean_ctor_get(v_val_1604_, 1);
lean_inc_ref(v_child_1606_);
lean_dec_ref_known(v_val_1604_, 2);
v___x_1607_ = lean_box(0);
v___x_1608_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_1605_, v___x_1607_);
lean_dec(v_key_1605_);
if (v___x_1608_ == 0)
{
lean_dec_ref(v_child_1606_);
v___y_1577_ = v___y_1600_;
v___y_1578_ = v___y_1602_;
v___y_1579_ = v___y_1601_;
v___y_1580_ = v___y_1603_;
v_result_1581_ = v_result_1519_;
v___y_1582_ = v___y_1520_;
v___y_1583_ = v___y_1521_;
v___y_1584_ = v___y_1522_;
v___y_1585_ = v___y_1523_;
goto v___jp_1576_;
}
else
{
v___y_1592_ = v___y_1600_;
v___y_1593_ = v___y_1601_;
v___y_1594_ = v___y_1602_;
v___y_1595_ = v___y_1603_;
v_val_1596_ = v_child_1606_;
goto v___jp_1591_;
}
}
else
{
lean_object* v_children_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
v_children_1609_ = lean_ctor_get(v_val_1604_, 1);
lean_inc_ref(v_children_1609_);
lean_dec_ref_known(v_val_1604_, 2);
v___x_1610_ = lean_unsigned_to_nat(0u);
v___x_1611_ = lean_array_get_size(v_children_1609_);
v___x_1612_ = lean_nat_dec_lt(v___x_1610_, v___x_1611_);
if (v___x_1612_ == 0)
{
lean_dec_ref(v_children_1609_);
v___y_1577_ = v___y_1600_;
v___y_1578_ = v___y_1602_;
v___y_1579_ = v___y_1601_;
v___y_1580_ = v___y_1603_;
v_result_1581_ = v_result_1519_;
v___y_1582_ = v___y_1520_;
v___y_1583_ = v___y_1521_;
v___y_1584_ = v___y_1522_;
v___y_1585_ = v___y_1523_;
goto v___jp_1576_;
}
else
{
lean_object* v___x_1613_; lean_object* v_fst_1614_; lean_object* v_snd_1615_; lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1613_ = lean_array_fget(v_children_1609_, v___x_1610_);
lean_dec_ref(v_children_1609_);
v_fst_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_fst_1614_);
v_snd_1615_ = lean_ctor_get(v___x_1613_, 1);
lean_inc(v_snd_1615_);
lean_dec(v___x_1613_);
v___x_1616_ = lean_box(0);
v___x_1617_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_1614_, v___x_1616_);
lean_dec(v_fst_1614_);
if (v___x_1617_ == 0)
{
lean_dec(v_snd_1615_);
v___y_1577_ = v___y_1600_;
v___y_1578_ = v___y_1602_;
v___y_1579_ = v___y_1601_;
v___y_1580_ = v___y_1603_;
v_result_1581_ = v_result_1519_;
v___y_1582_ = v___y_1520_;
v___y_1583_ = v___y_1521_;
v___y_1584_ = v___y_1522_;
v___y_1585_ = v___y_1523_;
goto v___jp_1576_;
}
else
{
v___y_1592_ = v___y_1600_;
v___y_1593_ = v___y_1601_;
v___y_1594_ = v___y_1602_;
v___y_1595_ = v___y_1603_;
v_val_1596_ = v_snd_1615_;
goto v___jp_1591_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___boxed(lean_object* v_todo_1685_, lean_object* v_c_1686_, lean_object* v_result_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1685_, v_c_1686_, v_result_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
return v_res_1693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(lean_object* v_todo_1694_, lean_object* v_c_1695_, lean_object* v_result_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1694_, v_c_1695_, v_result_1696_, v_a_1697_, v_a_1698_, v_a_1699_, v_a_1700_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg___boxed(lean_object* v_todo_1703_, lean_object* v_c_1704_, lean_object* v_result_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___redArg(v_todo_1703_, v_c_1704_, v_result_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_);
lean_dec(v_a_1709_);
lean_dec_ref(v_a_1708_);
lean_dec(v_a_1707_);
lean_dec_ref(v_a_1706_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(lean_object* v_00_u03b1_1712_, lean_object* v_todo_1713_, lean_object* v_c_1714_, lean_object* v_result_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
lean_object* v___x_1721_; 
v___x_1721_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1713_, v_c_1714_, v_result_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
return v___x_1721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_1722_, lean_object* v_todo_1723_, lean_object* v_c_1724_, lean_object* v_result_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop(v_00_u03b1_1722_, v_todo_1723_, v_c_1724_, v_result_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
lean_dec(v_a_1729_);
lean_dec_ref(v_a_1728_);
lean_dec(v_a_1727_);
lean_dec_ref(v_a_1726_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(lean_object* v_00_u03b1_1732_, lean_object* v_todo_1733_, lean_object* v_c_1734_, lean_object* v_result_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_){
_start:
{
lean_object* v___x_1741_; 
v___x_1741_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_todo_1733_, v_c_1734_, v_result_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_);
return v___x_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___boxed(lean_object* v_00_u03b1_1742_, lean_object* v_todo_1743_, lean_object* v_c_1744_, lean_object* v_result_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0(v_00_u03b1_1742_, v_todo_1743_, v_c_1744_, v_result_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
lean_dec(v___y_1749_);
lean_dec_ref(v___y_1748_);
lean_dec(v___y_1747_);
lean_dec_ref(v___y_1746_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(lean_object* v_00_u03b1_1752_, lean_object* v_as_1753_, lean_object* v_k_1754_, lean_object* v_x_1755_, lean_object* v_x_1756_, lean_object* v_x_1757_){
_start:
{
lean_object* v___x_1758_; 
v___x_1758_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_as_1753_, v_k_1754_, v_x_1755_, v_x_1756_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1759_, lean_object* v_as_1760_, lean_object* v_k_1761_, lean_object* v_x_1762_, lean_object* v_x_1763_, lean_object* v_x_1764_){
_start:
{
lean_object* v_res_1765_; 
v_res_1765_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0(v_00_u03b1_1759_, v_as_1760_, v_k_1761_, v_x_1762_, v_x_1763_, v_x_1764_);
lean_dec_ref(v_k_1761_);
lean_dec_ref(v_as_1760_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(lean_object* v_d_1766_, lean_object* v_k_1767_, lean_object* v_args_1768_, lean_object* v_result_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_1766_, v_k_1767_);
if (lean_obj_tag(v___x_1775_) == 0)
{
lean_object* v___x_1776_; 
lean_dec_ref(v_args_1768_);
v___x_1776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1776_, 0, v_result_1769_);
return v___x_1776_;
}
else
{
lean_object* v_val_1777_; lean_object* v___x_1778_; 
v_val_1777_ = lean_ctor_get(v___x_1775_, 0);
lean_inc(v_val_1777_);
lean_dec_ref_known(v___x_1775_, 1);
v___x_1778_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg(v_args_1768_, v_val_1777_, v_result_1769_, v_a_1770_, v_a_1771_, v_a_1772_, v_a_1773_);
return v___x_1778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg___boxed(lean_object* v_d_1779_, lean_object* v_k_1780_, lean_object* v_args_1781_, lean_object* v_result_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v_res_1788_; 
v_res_1788_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1779_, v_k_1780_, v_args_1781_, v_result_1782_, v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_);
lean_dec(v_a_1786_);
lean_dec_ref(v_a_1785_);
lean_dec(v_a_1784_);
lean_dec_ref(v_a_1783_);
lean_dec(v_k_1780_);
lean_dec_ref(v_d_1779_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(lean_object* v_00_u03b1_1789_, lean_object* v_d_1790_, lean_object* v_k_1791_, lean_object* v_args_1792_, lean_object* v_result_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1790_, v_k_1791_, v_args_1792_, v_result_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___boxed(lean_object* v_00_u03b1_1800_, lean_object* v_d_1801_, lean_object* v_k_1802_, lean_object* v_args_1803_, lean_object* v_result_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot(v_00_u03b1_1800_, v_d_1801_, v_k_1802_, v_args_1803_, v_result_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_);
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_k_1802_);
lean_dec_ref(v_d_1801_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(lean_object* v_e_1811_, uint8_t v___x_1812_, lean_object* v_d_1813_, lean_object* v_result_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_1811_, v___x_1812_, v___x_1812_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
if (lean_obj_tag(v___x_1820_) == 0)
{
lean_object* v_a_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1860_; 
v_a_1821_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1860_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1860_ == 0)
{
v___x_1823_ = v___x_1820_;
v_isShared_1824_ = v_isSharedCheck_1860_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_a_1821_);
lean_dec(v___x_1820_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1860_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v_fst_1825_; lean_object* v_snd_1826_; lean_object* v___x_1828_; uint8_t v_isShared_1829_; uint8_t v_isSharedCheck_1859_; 
v_fst_1825_ = lean_ctor_get(v_a_1821_, 0);
v_snd_1826_ = lean_ctor_get(v_a_1821_, 1);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_a_1821_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1828_ = v_a_1821_;
v_isShared_1829_ = v_isSharedCheck_1859_;
goto v_resetjp_1827_;
}
else
{
lean_inc(v_snd_1826_);
lean_inc(v_fst_1825_);
lean_dec(v_a_1821_);
v___x_1828_ = lean_box(0);
v_isShared_1829_ = v_isSharedCheck_1859_;
goto v_resetjp_1827_;
}
v_resetjp_1827_:
{
lean_object* v___y_1831_; lean_object* v___y_1832_; lean_object* v___y_1833_; lean_object* v___y_1834_; 
if (lean_obj_tag(v_fst_1825_) == 0)
{
lean_object* v___x_1855_; lean_object* v___x_1857_; 
lean_del_object(v___x_1828_);
lean_dec(v_snd_1826_);
v___x_1855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1855_, 0, v_fst_1825_);
lean_ctor_set(v___x_1855_, 1, v_result_1814_);
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 0, v___x_1855_);
v___x_1857_ = v___x_1823_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___x_1855_);
v___x_1857_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
return v___x_1857_;
}
}
else
{
lean_del_object(v___x_1823_);
v___y_1831_ = v___y_1815_;
v___y_1832_ = v___y_1816_;
v___y_1833_ = v___y_1817_;
v___y_1834_ = v___y_1818_;
goto v___jp_1830_;
}
v___jp_1830_:
{
lean_object* v___x_1835_; 
v___x_1835_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchRoot___redArg(v_d_1813_, v_fst_1825_, v_snd_1826_, v_result_1814_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_);
if (lean_obj_tag(v___x_1835_) == 0)
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1846_; 
v_a_1836_ = lean_ctor_get(v___x_1835_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1838_ = v___x_1835_;
v_isShared_1839_ = v_isSharedCheck_1846_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1835_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1846_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1841_; 
if (v_isShared_1829_ == 0)
{
lean_ctor_set(v___x_1828_, 1, v_a_1836_);
v___x_1841_ = v___x_1828_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_fst_1825_);
lean_ctor_set(v_reuseFailAlloc_1845_, 1, v_a_1836_);
v___x_1841_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
lean_object* v___x_1843_; 
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 0, v___x_1841_);
v___x_1843_ = v___x_1838_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v___x_1841_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
return v___x_1843_;
}
}
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
lean_del_object(v___x_1828_);
lean_dec(v_fst_1825_);
v_a_1847_ = lean_ctor_get(v___x_1835_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1835_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1835_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1868_; 
lean_dec_ref(v_result_1814_);
v_a_1861_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1868_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1868_ == 0)
{
v___x_1863_ = v___x_1820_;
v_isShared_1864_ = v_isSharedCheck_1868_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_a_1861_);
lean_dec(v___x_1820_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1868_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v___x_1866_; 
if (v_isShared_1864_ == 0)
{
v___x_1866_ = v___x_1863_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v_a_1861_);
v___x_1866_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
return v___x_1866_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0___boxed(lean_object* v_e_1869_, lean_object* v___x_1870_, lean_object* v_d_1871_, lean_object* v_result_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
uint8_t v___x_852__boxed_1878_; lean_object* v_res_1879_; 
v___x_852__boxed_1878_ = lean_unbox(v___x_1870_);
v_res_1879_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1869_, v___x_852__boxed_1878_, v_d_1871_, v_result_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
lean_dec_ref(v_d_1871_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(lean_object* v_d_1880_, lean_object* v_e_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_){
_start:
{
lean_object* v___y_1888_; lean_object* v___x_1905_; uint8_t v_transparency_1906_; lean_object* v_result_1907_; uint8_t v___x_1908_; uint8_t v___x_1909_; uint8_t v___x_1910_; 
v___x_1905_ = l_Lean_Meta_Context_config(v_a_1882_);
v_transparency_1906_ = lean_ctor_get_uint8(v___x_1905_, 9);
lean_dec_ref(v___x_1905_);
v_result_1907_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_1880_);
v___x_1908_ = 1;
v___x_1909_ = 2;
v___x_1910_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1906_, v___x_1909_);
if (v___x_1910_ == 0)
{
lean_object* v_keyedConfig_1911_; uint8_t v_trackZetaDelta_1912_; lean_object* v_zetaDeltaSet_1913_; lean_object* v_lctx_1914_; lean_object* v_localInstances_1915_; lean_object* v_defEqCtx_x3f_1916_; lean_object* v_synthPendingDepth_1917_; lean_object* v_customCanUnfoldPredicate_x3f_1918_; uint8_t v_univApprox_1919_; uint8_t v_inTypeClassResolution_1920_; uint8_t v_cacheInferType_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; 
v_keyedConfig_1911_ = lean_ctor_get(v_a_1882_, 0);
v_trackZetaDelta_1912_ = lean_ctor_get_uint8(v_a_1882_, sizeof(void*)*7);
v_zetaDeltaSet_1913_ = lean_ctor_get(v_a_1882_, 1);
v_lctx_1914_ = lean_ctor_get(v_a_1882_, 2);
v_localInstances_1915_ = lean_ctor_get(v_a_1882_, 3);
v_defEqCtx_x3f_1916_ = lean_ctor_get(v_a_1882_, 4);
v_synthPendingDepth_1917_ = lean_ctor_get(v_a_1882_, 5);
v_customCanUnfoldPredicate_x3f_1918_ = lean_ctor_get(v_a_1882_, 6);
v_univApprox_1919_ = lean_ctor_get_uint8(v_a_1882_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1920_ = lean_ctor_get_uint8(v_a_1882_, sizeof(void*)*7 + 2);
v_cacheInferType_1921_ = lean_ctor_get_uint8(v_a_1882_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1911_);
v___x_1922_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1909_, v_keyedConfig_1911_);
lean_inc(v_customCanUnfoldPredicate_x3f_1918_);
lean_inc(v_synthPendingDepth_1917_);
lean_inc(v_defEqCtx_x3f_1916_);
lean_inc_ref(v_localInstances_1915_);
lean_inc_ref(v_lctx_1914_);
lean_inc(v_zetaDeltaSet_1913_);
v___x_1923_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
lean_ctor_set(v___x_1923_, 1, v_zetaDeltaSet_1913_);
lean_ctor_set(v___x_1923_, 2, v_lctx_1914_);
lean_ctor_set(v___x_1923_, 3, v_localInstances_1915_);
lean_ctor_set(v___x_1923_, 4, v_defEqCtx_x3f_1916_);
lean_ctor_set(v___x_1923_, 5, v_synthPendingDepth_1917_);
lean_ctor_set(v___x_1923_, 6, v_customCanUnfoldPredicate_x3f_1918_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7, v_trackZetaDelta_1912_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7 + 1, v_univApprox_1919_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1920_);
lean_ctor_set_uint8(v___x_1923_, sizeof(void*)*7 + 3, v_cacheInferType_1921_);
v___x_1924_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1881_, v___x_1908_, v_d_1880_, v_result_1907_, v___x_1923_, v_a_1883_, v_a_1884_, v_a_1885_);
lean_dec_ref_known(v___x_1923_, 7);
v___y_1888_ = v___x_1924_;
goto v___jp_1887_;
}
else
{
lean_object* v___x_1925_; 
v___x_1925_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___lam__0(v_e_1881_, v___x_1908_, v_d_1880_, v_result_1907_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
v___y_1888_ = v___x_1925_;
goto v___jp_1887_;
}
v___jp_1887_:
{
if (lean_obj_tag(v___y_1888_) == 0)
{
lean_object* v_a_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1896_; 
v_a_1889_ = lean_ctor_get(v___y_1888_, 0);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___y_1888_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1891_ = v___y_1888_;
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_a_1889_);
lean_dec(v___y_1888_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v___x_1894_; 
if (v_isShared_1892_ == 0)
{
v___x_1894_ = v___x_1891_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v_a_1889_);
v___x_1894_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
return v___x_1894_;
}
}
}
else
{
lean_object* v_a_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1904_; 
v_a_1897_ = lean_ctor_get(v___y_1888_, 0);
v_isSharedCheck_1904_ = !lean_is_exclusive(v___y_1888_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1899_ = v___y_1888_;
v_isShared_1900_ = v_isSharedCheck_1904_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_a_1897_);
lean_dec(v___y_1888_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1904_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v___x_1902_; 
if (v_isShared_1900_ == 0)
{
v___x_1902_ = v___x_1899_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v_a_1897_);
v___x_1902_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
return v___x_1902_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg___boxed(lean_object* v_d_1926_, lean_object* v_e_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_){
_start:
{
lean_object* v_res_1933_; 
v_res_1933_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1926_, v_e_1927_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_);
lean_dec(v_a_1931_);
lean_dec_ref(v_a_1930_);
lean_dec(v_a_1929_);
lean_dec_ref(v_a_1928_);
lean_dec_ref(v_d_1926_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(lean_object* v_00_u03b1_1934_, lean_object* v_d_1935_, lean_object* v_e_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v___x_1942_; 
v___x_1942_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1935_, v_e_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_);
return v___x_1942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_1943_, lean_object* v_d_1944_, lean_object* v_e_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore(v_00_u03b1_1943_, v_d_1944_, v_e_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_);
lean_dec(v_a_1949_);
lean_dec_ref(v_a_1948_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
lean_dec_ref(v_d_1944_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg(lean_object* v_d_1952_, lean_object* v_e_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_1952_, v_e_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
if (lean_obj_tag(v___x_1959_) == 0)
{
lean_object* v_a_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1968_; 
v_a_1960_ = lean_ctor_get(v___x_1959_, 0);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1959_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1962_ = v___x_1959_;
v_isShared_1963_ = v_isSharedCheck_1968_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_a_1960_);
lean_dec(v___x_1959_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1968_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v_snd_1964_; lean_object* v___x_1966_; 
v_snd_1964_ = lean_ctor_get(v_a_1960_, 1);
lean_inc(v_snd_1964_);
lean_dec(v_a_1960_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v_snd_1964_);
v___x_1966_ = v___x_1962_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_snd_1964_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
else
{
lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1976_; 
v_a_1969_ = lean_ctor_get(v___x_1959_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v___x_1959_);
if (v_isSharedCheck_1976_ == 0)
{
v___x_1971_ = v___x_1959_;
v_isShared_1972_ = v_isSharedCheck_1976_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_dec(v___x_1959_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1976_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1974_; 
if (v_isShared_1972_ == 0)
{
v___x_1974_ = v___x_1971_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v_a_1969_);
v___x_1974_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
return v___x_1974_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___redArg___boxed(lean_object* v_d_1977_, lean_object* v_e_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_1977_, v_e_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_);
lean_dec(v_a_1982_);
lean_dec_ref(v_a_1981_);
lean_dec(v_a_1980_);
lean_dec_ref(v_a_1979_);
lean_dec_ref(v_d_1977_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch(lean_object* v_00_u03b1_1985_, lean_object* v_d_1986_, lean_object* v_e_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_){
_start:
{
lean_object* v___x_1993_; 
v___x_1993_ = l_Lean_Meta_DiscrTree_getMatch___redArg(v_d_1986_, v_e_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_);
return v___x_1993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatch___boxed(lean_object* v_00_u03b1_1994_, lean_object* v_d_1995_, lean_object* v_e_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l_Lean_Meta_DiscrTree_getMatch(v_00_u03b1_1994_, v_d_1995_, v_e_1996_, v_a_1997_, v_a_1998_, v_a_1999_, v_a_2000_);
lean_dec(v_a_2000_);
lean_dec_ref(v_a_1999_);
lean_dec(v_a_1998_);
lean_dec_ref(v_a_1997_);
lean_dec_ref(v_d_1995_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(lean_object* v_d_2003_, lean_object* v_k_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v_k_2015_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; 
switch(lean_obj_tag(v_k_2004_))
{
case 3:
{
lean_object* v_a_2032_; lean_object* v_a_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2044_; 
v_a_2032_ = lean_ctor_get(v_k_2004_, 0);
v_a_2033_ = lean_ctor_get(v_k_2004_, 1);
v_isSharedCheck_2044_ = !lean_is_exclusive(v_k_2004_);
if (v_isSharedCheck_2044_ == 0)
{
v___x_2035_ = v_k_2004_;
v_isShared_2036_ = v_isSharedCheck_2044_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_a_2033_);
lean_inc(v_a_2032_);
lean_dec(v_k_2004_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2044_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v_zero_2037_; uint8_t v_isZero_2038_; 
v_zero_2037_ = lean_unsigned_to_nat(0u);
v_isZero_2038_ = lean_nat_dec_eq(v_a_2033_, v_zero_2037_);
if (v_isZero_2038_ == 1)
{
lean_del_object(v___x_2035_);
lean_dec(v_a_2033_);
lean_dec(v_a_2032_);
goto v___jp_2010_;
}
else
{
lean_object* v_one_2039_; lean_object* v_n_2040_; lean_object* v___x_2042_; 
v_one_2039_ = lean_unsigned_to_nat(1u);
v_n_2040_ = lean_nat_sub(v_a_2033_, v_one_2039_);
lean_dec(v_a_2033_);
if (v_isShared_2036_ == 0)
{
lean_ctor_set(v___x_2035_, 1, v_n_2040_);
v___x_2042_ = v___x_2035_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v_a_2032_);
lean_ctor_set(v_reuseFailAlloc_2043_, 1, v_n_2040_);
v___x_2042_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
v_k_2015_ = v___x_2042_;
v___y_2016_ = v_a_2005_;
v___y_2017_ = v_a_2006_;
v___y_2018_ = v_a_2007_;
v___y_2019_ = v_a_2008_;
goto v___jp_2014_;
}
}
}
}
case 4:
{
lean_object* v_a_2045_; lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2057_; 
v_a_2045_ = lean_ctor_get(v_k_2004_, 0);
v_a_2046_ = lean_ctor_get(v_k_2004_, 1);
v_isSharedCheck_2057_ = !lean_is_exclusive(v_k_2004_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2048_ = v_k_2004_;
v_isShared_2049_ = v_isSharedCheck_2057_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_inc(v_a_2045_);
lean_dec(v_k_2004_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2057_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v_zero_2050_; uint8_t v_isZero_2051_; 
v_zero_2050_ = lean_unsigned_to_nat(0u);
v_isZero_2051_ = lean_nat_dec_eq(v_a_2046_, v_zero_2050_);
if (v_isZero_2051_ == 1)
{
lean_del_object(v___x_2048_);
lean_dec(v_a_2046_);
lean_dec(v_a_2045_);
goto v___jp_2010_;
}
else
{
lean_object* v_one_2052_; lean_object* v_n_2053_; lean_object* v___x_2055_; 
v_one_2052_ = lean_unsigned_to_nat(1u);
v_n_2053_ = lean_nat_sub(v_a_2046_, v_one_2052_);
lean_dec(v_a_2046_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 1, v_n_2053_);
v___x_2055_ = v___x_2048_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_a_2045_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_n_2053_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
v_k_2015_ = v___x_2055_;
v___y_2016_ = v_a_2005_;
v___y_2017_ = v_a_2006_;
v___y_2018_ = v_a_2007_;
v___y_2019_ = v_a_2008_;
goto v___jp_2014_;
}
}
}
}
case 6:
{
lean_object* v_a_2058_; lean_object* v_a_2059_; lean_object* v_a_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2071_; 
v_a_2058_ = lean_ctor_get(v_k_2004_, 0);
v_a_2059_ = lean_ctor_get(v_k_2004_, 1);
v_a_2060_ = lean_ctor_get(v_k_2004_, 2);
v_isSharedCheck_2071_ = !lean_is_exclusive(v_k_2004_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2062_ = v_k_2004_;
v_isShared_2063_ = v_isSharedCheck_2071_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_a_2060_);
lean_inc(v_a_2059_);
lean_inc(v_a_2058_);
lean_dec(v_k_2004_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2071_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v_zero_2064_; uint8_t v_isZero_2065_; 
v_zero_2064_ = lean_unsigned_to_nat(0u);
v_isZero_2065_ = lean_nat_dec_eq(v_a_2060_, v_zero_2064_);
if (v_isZero_2065_ == 1)
{
lean_del_object(v___x_2062_);
lean_dec(v_a_2060_);
lean_dec(v_a_2059_);
lean_dec(v_a_2058_);
goto v___jp_2010_;
}
else
{
lean_object* v_one_2066_; lean_object* v_n_2067_; lean_object* v___x_2069_; 
v_one_2066_ = lean_unsigned_to_nat(1u);
v_n_2067_ = lean_nat_sub(v_a_2060_, v_one_2066_);
lean_dec(v_a_2060_);
if (v_isShared_2063_ == 0)
{
lean_ctor_set(v___x_2062_, 2, v_n_2067_);
v___x_2069_ = v___x_2062_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_a_2058_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v_a_2059_);
lean_ctor_set(v_reuseFailAlloc_2070_, 2, v_n_2067_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
v_k_2015_ = v___x_2069_;
v___y_2016_ = v_a_2005_;
v___y_2017_ = v_a_2006_;
v___y_2018_ = v_a_2007_;
v___y_2019_ = v_a_2008_;
goto v___jp_2014_;
}
}
}
}
default: 
{
lean_dec(v_k_2004_);
goto v___jp_2010_;
}
}
v___jp_2010_:
{
uint8_t v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v___x_2011_ = 0;
v___x_2012_ = lean_box(v___x_2011_);
v___x_2013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2012_);
return v___x_2013_;
}
v___jp_2014_:
{
lean_object* v___x_2020_; 
v___x_2020_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2003_, v_k_2015_);
if (lean_obj_tag(v___x_2020_) == 0)
{
v_k_2004_ = v_k_2015_;
v_a_2005_ = v___y_2016_;
v_a_2006_ = v___y_2017_;
v_a_2007_ = v___y_2018_;
v_a_2008_ = v___y_2019_;
goto _start;
}
else
{
lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2030_; 
lean_dec(v_k_2015_);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_2020_);
if (v_isSharedCheck_2030_ == 0)
{
lean_object* v_unused_2031_; 
v_unused_2031_ = lean_ctor_get(v___x_2020_, 0);
lean_dec(v_unused_2031_);
v___x_2023_ = v___x_2020_;
v_isShared_2024_ = v_isSharedCheck_2030_;
goto v_resetjp_2022_;
}
else
{
lean_dec(v___x_2020_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2030_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
uint8_t v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2028_; 
v___x_2025_ = 1;
v___x_2026_ = lean_box(v___x_2025_);
if (v_isShared_2024_ == 0)
{
lean_ctor_set_tag(v___x_2023_, 0);
lean_ctor_set(v___x_2023_, 0, v___x_2026_);
v___x_2028_ = v___x_2023_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_2026_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object* v_d_2072_, lean_object* v_k_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v_res_2079_; 
v_res_2079_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2072_, v_k_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_);
lean_dec(v_a_2077_);
lean_dec_ref(v_a_2076_);
lean_dec(v_a_2075_);
lean_dec_ref(v_a_2074_);
lean_dec_ref(v_d_2072_);
return v_res_2079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(lean_object* v_00_u03b1_2080_, lean_object* v_d_2081_, lean_object* v_k_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v___x_2088_; 
v___x_2088_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2081_, v_k_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_);
return v___x_2088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___boxed(lean_object* v_00_u03b1_2089_, lean_object* v_d_2090_, lean_object* v_k_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix(v_00_u03b1_2089_, v_d_2090_, v_k_2091_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
lean_dec(v_a_2095_);
lean_dec_ref(v_a_2094_);
lean_dec(v_a_2093_);
lean_dec_ref(v_a_2092_);
lean_dec_ref(v_d_2090_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(lean_object* v_numExtra_2098_, size_t v_sz_2099_, size_t v_i_2100_, lean_object* v_bs_2101_){
_start:
{
uint8_t v___x_2102_; 
v___x_2102_ = lean_usize_dec_lt(v_i_2100_, v_sz_2099_);
if (v___x_2102_ == 0)
{
lean_dec(v_numExtra_2098_);
return v_bs_2101_;
}
else
{
lean_object* v_v_2103_; lean_object* v___x_2104_; lean_object* v_bs_x27_2105_; lean_object* v___x_2106_; size_t v___x_2107_; size_t v___x_2108_; lean_object* v___x_2109_; 
v_v_2103_ = lean_array_uget(v_bs_2101_, v_i_2100_);
v___x_2104_ = lean_unsigned_to_nat(0u);
v_bs_x27_2105_ = lean_array_uset(v_bs_2101_, v_i_2100_, v___x_2104_);
lean_inc(v_numExtra_2098_);
v___x_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2106_, 0, v_v_2103_);
lean_ctor_set(v___x_2106_, 1, v_numExtra_2098_);
v___x_2107_ = ((size_t)1ULL);
v___x_2108_ = lean_usize_add(v_i_2100_, v___x_2107_);
v___x_2109_ = lean_array_uset(v_bs_x27_2105_, v_i_2100_, v___x_2106_);
v_i_2100_ = v___x_2108_;
v_bs_2101_ = v___x_2109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object* v_numExtra_2111_, lean_object* v_sz_2112_, lean_object* v_i_2113_, lean_object* v_bs_2114_){
_start:
{
size_t v_sz_boxed_2115_; size_t v_i_boxed_2116_; lean_object* v_res_2117_; 
v_sz_boxed_2115_ = lean_unbox_usize(v_sz_2112_);
lean_dec(v_sz_2112_);
v_i_boxed_2116_ = lean_unbox_usize(v_i_2113_);
lean_dec(v_i_2113_);
v_res_2117_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2111_, v_sz_boxed_2115_, v_i_boxed_2116_, v_bs_2114_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(lean_object* v_d_2118_, lean_object* v_e_2119_, lean_object* v_numExtra_2120_, lean_object* v_result_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_){
_start:
{
lean_object* v___x_2127_; 
lean_inc_ref(v_e_2119_);
v___x_2127_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2118_, v_e_2119_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_);
if (lean_obj_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2145_; 
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2130_ = v___x_2127_;
v_isShared_2131_ = v_isSharedCheck_2145_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2145_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v_snd_2132_; size_t v_sz_2133_; size_t v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; uint8_t v___x_2137_; 
v_snd_2132_ = lean_ctor_get(v_a_2128_, 1);
lean_inc(v_snd_2132_);
lean_dec(v_a_2128_);
v_sz_2133_ = lean_array_size(v_snd_2132_);
v___x_2134_ = ((size_t)0ULL);
lean_inc(v_numExtra_2120_);
v___x_2135_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2120_, v_sz_2133_, v___x_2134_, v_snd_2132_);
v___x_2136_ = l_Array_append___redArg(v_result_2121_, v___x_2135_);
lean_dec_ref(v___x_2135_);
v___x_2137_ = l_Lean_Expr_isApp(v_e_2119_);
if (v___x_2137_ == 0)
{
lean_object* v___x_2139_; 
lean_dec(v_numExtra_2120_);
lean_dec_ref(v_e_2119_);
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 0, v___x_2136_);
v___x_2139_ = v___x_2130_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v___x_2136_);
v___x_2139_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
return v___x_2139_;
}
}
else
{
lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
lean_del_object(v___x_2130_);
v___x_2141_ = l_Lean_Expr_appFn_x21(v_e_2119_);
lean_dec_ref(v_e_2119_);
v___x_2142_ = lean_unsigned_to_nat(1u);
v___x_2143_ = lean_nat_add(v_numExtra_2120_, v___x_2142_);
lean_dec(v_numExtra_2120_);
v_e_2119_ = v___x_2141_;
v_numExtra_2120_ = v___x_2143_;
v_result_2121_ = v___x_2136_;
goto _start;
}
}
}
else
{
lean_object* v_a_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2153_; 
lean_dec_ref(v_result_2121_);
lean_dec(v_numExtra_2120_);
lean_dec_ref(v_e_2119_);
v_a_2146_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2153_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2148_ = v___x_2127_;
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_a_2146_);
lean_dec(v___x_2127_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2151_; 
if (v_isShared_2149_ == 0)
{
v___x_2151_ = v___x_2148_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_a_2146_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg___boxed(lean_object* v_d_2154_, lean_object* v_e_2155_, lean_object* v_numExtra_2156_, lean_object* v_result_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2154_, v_e_2155_, v_numExtra_2156_, v_result_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_);
lean_dec(v_a_2161_);
lean_dec_ref(v_a_2160_);
lean_dec(v_a_2159_);
lean_dec_ref(v_a_2158_);
lean_dec_ref(v_d_2154_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(lean_object* v_00_u03b1_2164_, lean_object* v_d_2165_, lean_object* v_e_2166_, lean_object* v_numExtra_2167_, lean_object* v_result_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_){
_start:
{
lean_object* v___x_2174_; 
v___x_2174_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2165_, v_e_2166_, v_numExtra_2167_, v_result_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_);
return v___x_2174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___boxed(lean_object* v_00_u03b1_2175_, lean_object* v_d_2176_, lean_object* v_e_2177_, lean_object* v_numExtra_2178_, lean_object* v_result_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_){
_start:
{
lean_object* v_res_2185_; 
v_res_2185_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go(v_00_u03b1_2175_, v_d_2176_, v_e_2177_, v_numExtra_2178_, v_result_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
lean_dec(v_a_2183_);
lean_dec_ref(v_a_2182_);
lean_dec(v_a_2181_);
lean_dec_ref(v_a_2180_);
lean_dec_ref(v_d_2176_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(lean_object* v_00_u03b1_2186_, lean_object* v_numExtra_2187_, size_t v_sz_2188_, size_t v_i_2189_, lean_object* v_bs_2190_){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___redArg(v_numExtra_2187_, v_sz_2188_, v_i_2189_, v_bs_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0___boxed(lean_object* v_00_u03b1_2192_, lean_object* v_numExtra_2193_, lean_object* v_sz_2194_, lean_object* v_i_2195_, lean_object* v_bs_2196_){
_start:
{
size_t v_sz_boxed_2197_; size_t v_i_boxed_2198_; lean_object* v_res_2199_; 
v_sz_boxed_2197_ = lean_unbox_usize(v_sz_2194_);
lean_dec(v_sz_2194_);
v_i_boxed_2198_ = lean_unbox_usize(v_i_2195_);
lean_dec(v_i_2195_);
v_res_2199_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go_spec__0(v_00_u03b1_2192_, v_numExtra_2193_, v_sz_boxed_2197_, v_i_boxed_2198_, v_bs_2196_);
return v_res_2199_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(size_t v_sz_2200_, size_t v_i_2201_, lean_object* v_bs_2202_){
_start:
{
uint8_t v___x_2203_; 
v___x_2203_ = lean_usize_dec_lt(v_i_2201_, v_sz_2200_);
if (v___x_2203_ == 0)
{
return v_bs_2202_;
}
else
{
lean_object* v_v_2204_; lean_object* v___x_2205_; lean_object* v_bs_x27_2206_; lean_object* v___x_2207_; size_t v___x_2208_; size_t v___x_2209_; lean_object* v___x_2210_; 
v_v_2204_ = lean_array_uget(v_bs_2202_, v_i_2201_);
v___x_2205_ = lean_unsigned_to_nat(0u);
v_bs_x27_2206_ = lean_array_uset(v_bs_2202_, v_i_2201_, v___x_2205_);
v___x_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2207_, 0, v_v_2204_);
lean_ctor_set(v___x_2207_, 1, v___x_2205_);
v___x_2208_ = ((size_t)1ULL);
v___x_2209_ = lean_usize_add(v_i_2201_, v___x_2208_);
v___x_2210_ = lean_array_uset(v_bs_x27_2206_, v_i_2201_, v___x_2207_);
v_i_2201_ = v___x_2209_;
v_bs_2202_ = v___x_2210_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg___boxed(lean_object* v_sz_2212_, lean_object* v_i_2213_, lean_object* v_bs_2214_){
_start:
{
size_t v_sz_boxed_2215_; size_t v_i_boxed_2216_; lean_object* v_res_2217_; 
v_sz_boxed_2215_ = lean_unbox_usize(v_sz_2212_);
lean_dec(v_sz_2212_);
v_i_boxed_2216_ = lean_unbox_usize(v_i_2213_);
lean_dec(v_i_2213_);
v_res_2217_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(v_sz_boxed_2215_, v_i_boxed_2216_, v_bs_2214_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(lean_object* v_d_2218_, lean_object* v_e_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v___x_2225_; 
lean_inc_ref(v_e_2219_);
v___x_2225_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchCore___redArg(v_d_2218_, v_e_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_);
if (lean_obj_tag(v___x_2225_) == 0)
{
lean_object* v_a_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2260_; 
v_a_2226_ = lean_ctor_get(v___x_2225_, 0);
v_isSharedCheck_2260_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2260_ == 0)
{
v___x_2228_ = v___x_2225_;
v_isShared_2229_ = v_isSharedCheck_2260_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_a_2226_);
lean_dec(v___x_2225_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2260_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v_fst_2230_; lean_object* v_snd_2231_; size_t v_sz_2232_; size_t v___x_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; 
v_fst_2230_ = lean_ctor_get(v_a_2226_, 0);
lean_inc(v_fst_2230_);
v_snd_2231_ = lean_ctor_get(v_a_2226_, 1);
lean_inc(v_snd_2231_);
lean_dec(v_a_2226_);
v_sz_2232_ = lean_array_size(v_snd_2231_);
v___x_2233_ = ((size_t)0ULL);
v___x_2234_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(v_sz_2232_, v___x_2233_, v_snd_2231_);
v___x_2235_ = l_Lean_Expr_isApp(v_e_2219_);
if (v___x_2235_ == 0)
{
lean_object* v___x_2237_; 
lean_dec(v_fst_2230_);
lean_dec_ref(v_e_2219_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 0, v___x_2234_);
v___x_2237_ = v___x_2228_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___x_2234_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
else
{
lean_object* v___x_2239_; 
lean_del_object(v___x_2228_);
v___x_2239_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_mayMatchPrefix___redArg(v_d_2218_, v_fst_2230_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_);
if (lean_obj_tag(v___x_2239_) == 0)
{
lean_object* v_a_2240_; lean_object* v___x_2242_; uint8_t v_isShared_2243_; uint8_t v_isSharedCheck_2251_; 
v_a_2240_ = lean_ctor_get(v___x_2239_, 0);
v_isSharedCheck_2251_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2251_ == 0)
{
v___x_2242_ = v___x_2239_;
v_isShared_2243_ = v_isSharedCheck_2251_;
goto v_resetjp_2241_;
}
else
{
lean_inc(v_a_2240_);
lean_dec(v___x_2239_);
v___x_2242_ = lean_box(0);
v_isShared_2243_ = v_isSharedCheck_2251_;
goto v_resetjp_2241_;
}
v_resetjp_2241_:
{
uint8_t v___x_2244_; 
v___x_2244_ = lean_unbox(v_a_2240_);
lean_dec(v_a_2240_);
if (v___x_2244_ == 0)
{
lean_object* v___x_2246_; 
lean_dec_ref(v_e_2219_);
if (v_isShared_2243_ == 0)
{
lean_ctor_set(v___x_2242_, 0, v___x_2234_);
v___x_2246_ = v___x_2242_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v___x_2234_);
v___x_2246_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
return v___x_2246_;
}
}
else
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
lean_del_object(v___x_2242_);
v___x_2248_ = l_Lean_Expr_appFn_x21(v_e_2219_);
lean_dec_ref(v_e_2219_);
v___x_2249_ = lean_unsigned_to_nat(1u);
v___x_2250_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchWithExtra_go___redArg(v_d_2218_, v___x_2248_, v___x_2249_, v___x_2234_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_);
return v___x_2250_;
}
}
}
else
{
lean_object* v_a_2252_; lean_object* v___x_2254_; uint8_t v_isShared_2255_; uint8_t v_isSharedCheck_2259_; 
lean_dec_ref(v___x_2234_);
lean_dec_ref(v_e_2219_);
v_a_2252_ = lean_ctor_get(v___x_2239_, 0);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2259_ == 0)
{
v___x_2254_ = v___x_2239_;
v_isShared_2255_ = v_isSharedCheck_2259_;
goto v_resetjp_2253_;
}
else
{
lean_inc(v_a_2252_);
lean_dec(v___x_2239_);
v___x_2254_ = lean_box(0);
v_isShared_2255_ = v_isSharedCheck_2259_;
goto v_resetjp_2253_;
}
v_resetjp_2253_:
{
lean_object* v___x_2257_; 
if (v_isShared_2255_ == 0)
{
v___x_2257_ = v___x_2254_;
goto v_reusejp_2256_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v_a_2252_);
v___x_2257_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2256_;
}
v_reusejp_2256_:
{
return v___x_2257_;
}
}
}
}
}
}
else
{
lean_object* v_a_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2268_; 
lean_dec_ref(v_e_2219_);
v_a_2261_ = lean_ctor_get(v___x_2225_, 0);
v_isSharedCheck_2268_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2268_ == 0)
{
v___x_2263_ = v___x_2225_;
v_isShared_2264_ = v_isSharedCheck_2268_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_a_2261_);
lean_dec(v___x_2225_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2268_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v___x_2266_; 
if (v_isShared_2264_ == 0)
{
v___x_2266_ = v___x_2263_;
goto v_reusejp_2265_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v_a_2261_);
v___x_2266_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2265_;
}
v_reusejp_2265_:
{
return v___x_2266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg___boxed(lean_object* v_d_2269_, lean_object* v_e_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2269_, v_e_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_);
lean_dec(v_a_2274_);
lean_dec_ref(v_a_2273_);
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec_ref(v_d_2269_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra(lean_object* v_00_u03b1_2277_, lean_object* v_d_2278_, lean_object* v_e_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = l_Lean_Meta_DiscrTree_getMatchWithExtra___redArg(v_d_2278_, v_e_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchWithExtra___boxed(lean_object* v_00_u03b1_2286_, lean_object* v_d_2287_, lean_object* v_e_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l_Lean_Meta_DiscrTree_getMatchWithExtra(v_00_u03b1_2286_, v_d_2287_, v_e_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec(v_a_2290_);
lean_dec_ref(v_a_2289_);
lean_dec_ref(v_d_2287_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(lean_object* v_00_u03b1_2295_, size_t v_sz_2296_, size_t v_i_2297_, lean_object* v_bs_2298_){
_start:
{
lean_object* v___x_2299_; 
v___x_2299_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___redArg(v_sz_2296_, v_i_2297_, v_bs_2298_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0___boxed(lean_object* v_00_u03b1_2300_, lean_object* v_sz_2301_, lean_object* v_i_2302_, lean_object* v_bs_2303_){
_start:
{
size_t v_sz_boxed_2304_; size_t v_i_boxed_2305_; lean_object* v_res_2306_; 
v_sz_boxed_2304_ = lean_unbox_usize(v_sz_2301_);
lean_dec(v_sz_2301_);
v_i_boxed_2305_ = lean_unbox_usize(v_i_2302_);
lean_dec(v_i_2302_);
v_res_2306_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_DiscrTree_getMatchWithExtra_spec__0(v_00_u03b1_2300_, v_sz_boxed_2304_, v_i_boxed_2305_, v_bs_2303_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor(lean_object* v_e_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_){
_start:
{
uint8_t v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = 1;
v___x_2314_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_2307_, v___x_2313_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_);
if (lean_obj_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2338_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2338_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2317_ = v___x_2314_;
v_isShared_2318_ = v_isSharedCheck_2338_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_a_2315_);
lean_dec(v___x_2314_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2338_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v___x_2319_; lean_object* v___y_2321_; lean_object* v___x_2326_; 
v___x_2319_ = l_Lean_Expr_getAppNumArgs(v_a_2315_);
v___x_2326_ = l_Lean_Expr_getAppFn(v_a_2315_);
lean_dec(v_a_2315_);
switch(lean_obj_tag(v___x_2326_))
{
case 1:
{
lean_object* v_fvarId_2327_; lean_object* v___x_2328_; 
v_fvarId_2327_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_fvarId_2327_);
lean_dec_ref_known(v___x_2326_, 1);
lean_inc(v___x_2319_);
v___x_2328_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2328_, 0, v_fvarId_2327_);
lean_ctor_set(v___x_2328_, 1, v___x_2319_);
v___y_2321_ = v___x_2328_;
goto v___jp_2320_;
}
case 4:
{
lean_object* v_declName_2329_; lean_object* v___x_2330_; 
v_declName_2329_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_declName_2329_);
lean_dec_ref_known(v___x_2326_, 2);
lean_inc(v___x_2319_);
v___x_2330_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2330_, 0, v_declName_2329_);
lean_ctor_set(v___x_2330_, 1, v___x_2319_);
v___y_2321_ = v___x_2330_;
goto v___jp_2320_;
}
case 7:
{
lean_object* v___x_2331_; 
lean_dec_ref_known(v___x_2326_, 3);
v___x_2331_ = lean_box(5);
v___y_2321_ = v___x_2331_;
goto v___jp_2320_;
}
case 9:
{
lean_object* v_a_2332_; lean_object* v___x_2333_; 
v_a_2332_ = lean_ctor_get(v___x_2326_, 0);
lean_inc_ref(v_a_2332_);
lean_dec_ref_known(v___x_2326_, 1);
v___x_2333_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2333_, 0, v_a_2332_);
v___y_2321_ = v___x_2333_;
goto v___jp_2320_;
}
case 11:
{
lean_object* v_typeName_2334_; lean_object* v_idx_2335_; lean_object* v___x_2336_; 
v_typeName_2334_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_typeName_2334_);
v_idx_2335_ = lean_ctor_get(v___x_2326_, 1);
lean_inc(v_idx_2335_);
lean_dec_ref_known(v___x_2326_, 3);
lean_inc(v___x_2319_);
v___x_2336_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2336_, 0, v_typeName_2334_);
lean_ctor_set(v___x_2336_, 1, v_idx_2335_);
lean_ctor_set(v___x_2336_, 2, v___x_2319_);
v___y_2321_ = v___x_2336_;
goto v___jp_2320_;
}
default: 
{
lean_object* v___x_2337_; 
lean_dec_ref(v___x_2326_);
v___x_2337_ = lean_box(1);
v___y_2321_ = v___x_2337_;
goto v___jp_2320_;
}
}
v___jp_2320_:
{
lean_object* v___x_2322_; lean_object* v___x_2324_; 
v___x_2322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2322_, 0, v___y_2321_);
lean_ctor_set(v___x_2322_, 1, v___x_2319_);
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 0, v___x_2322_);
v___x_2324_ = v___x_2317_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2322_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
}
else
{
lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2346_; 
v_a_2339_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2346_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2346_ == 0)
{
v___x_2341_ = v___x_2314_;
v_isShared_2342_ = v_isSharedCheck_2346_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_dec(v___x_2314_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2346_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2344_; 
if (v_isShared_2342_ == 0)
{
v___x_2344_ = v___x_2341_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_a_2339_);
v___x_2344_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
return v___x_2344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchKeyRootFor___boxed(lean_object* v_e_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_){
_start:
{
lean_object* v_res_2353_; 
v_res_2353_ = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_);
lean_dec(v_a_2351_);
lean_dec_ref(v_a_2350_);
lean_dec(v_a_2349_);
lean_dec_ref(v_a_2348_);
return v_res_2353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(lean_object* v_trie_2354_, lean_object* v_result_2355_){
_start:
{
lean_object* v___y_2357_; lean_object* v_val_2358_; lean_object* v___y_2369_; lean_object* v_val_2374_; 
if (lean_obj_tag(v_trie_2354_) == 3)
{
lean_object* v_v_2377_; lean_object* v___x_2378_; 
v_v_2377_ = lean_ctor_get(v_trie_2354_, 2);
lean_inc(v_v_2377_);
lean_dec_ref_known(v_trie_2354_, 3);
v___x_2378_ = lean_array_push(v_result_2355_, v_v_2377_);
return v___x_2378_;
}
else
{
switch(lean_obj_tag(v_trie_2354_))
{
case 2:
{
lean_object* v___x_2379_; 
lean_inc_ref(v_trie_2354_);
v___x_2379_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2354_);
v_val_2374_ = v___x_2379_;
goto v___jp_2373_;
}
case 3:
{
lean_object* v___x_2380_; 
lean_inc_ref(v_trie_2354_);
v___x_2380_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2354_);
v_val_2374_ = v___x_2380_;
goto v___jp_2373_;
}
default: 
{
lean_inc_ref(v_trie_2354_);
v_val_2374_ = v_trie_2354_;
goto v___jp_2373_;
}
}
}
v___jp_2356_:
{
if (lean_obj_tag(v_val_2358_) == 0)
{
lean_object* v_child_2359_; 
v_child_2359_ = lean_ctor_get(v_val_2358_, 1);
lean_inc_ref(v_child_2359_);
lean_dec_ref_known(v_val_2358_, 2);
v_trie_2354_ = v_child_2359_;
v_result_2355_ = v___y_2357_;
goto _start;
}
else
{
lean_object* v_children_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; uint8_t v___x_2364_; 
v_children_2361_ = lean_ctor_get(v_val_2358_, 1);
lean_inc_ref(v_children_2361_);
lean_dec_ref_known(v_val_2358_, 2);
v___x_2362_ = lean_unsigned_to_nat(0u);
v___x_2363_ = lean_array_get_size(v_children_2361_);
v___x_2364_ = lean_nat_dec_lt(v___x_2362_, v___x_2363_);
if (v___x_2364_ == 0)
{
lean_dec_ref(v_children_2361_);
return v___y_2357_;
}
else
{
size_t v___x_2365_; size_t v___x_2366_; lean_object* v___x_2367_; 
v___x_2365_ = ((size_t)0ULL);
v___x_2366_ = lean_usize_of_nat(v___x_2363_);
v___x_2367_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_children_2361_, v___x_2365_, v___x_2366_, v___y_2357_);
lean_dec_ref(v_children_2361_);
return v___x_2367_;
}
}
}
v___jp_2368_:
{
lean_object* v___x_2370_; 
v___x_2370_ = l_Array_append___redArg(v_result_2355_, v___y_2369_);
lean_dec_ref(v___y_2369_);
switch(lean_obj_tag(v_trie_2354_))
{
case 2:
{
lean_object* v___x_2371_; 
v___x_2371_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2354_);
v___y_2357_ = v___x_2370_;
v_val_2358_ = v___x_2371_;
goto v___jp_2356_;
}
case 3:
{
lean_object* v___x_2372_; 
v___x_2372_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_trie_2354_);
v___y_2357_ = v___x_2370_;
v_val_2358_ = v___x_2372_;
goto v___jp_2356_;
}
default: 
{
v___y_2357_ = v___x_2370_;
v_val_2358_ = v_trie_2354_;
goto v___jp_2356_;
}
}
}
v___jp_2373_:
{
if (lean_obj_tag(v_val_2374_) == 0)
{
lean_object* v___x_2375_; 
lean_dec_ref_known(v_val_2374_, 2);
v___x_2375_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_2369_ = v___x_2375_;
goto v___jp_2368_;
}
else
{
lean_object* v_vs_2376_; 
v_vs_2376_ = lean_ctor_get(v_val_2374_, 0);
lean_inc_ref(v_vs_2376_);
lean_dec_ref_known(v_val_2374_, 2);
v___y_2369_ = v_vs_2376_;
goto v___jp_2368_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(lean_object* v_as_2381_, size_t v_i_2382_, size_t v_stop_2383_, lean_object* v_b_2384_){
_start:
{
uint8_t v___x_2385_; 
v___x_2385_ = lean_usize_dec_eq(v_i_2382_, v_stop_2383_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; lean_object* v_snd_2387_; lean_object* v___x_2388_; size_t v___x_2389_; size_t v___x_2390_; 
v___x_2386_ = lean_array_uget_borrowed(v_as_2381_, v_i_2382_);
v_snd_2387_ = lean_ctor_get(v___x_2386_, 1);
lean_inc(v_snd_2387_);
v___x_2388_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_snd_2387_, v_b_2384_);
v___x_2389_ = ((size_t)1ULL);
v___x_2390_ = lean_usize_add(v_i_2382_, v___x_2389_);
v_i_2382_ = v___x_2390_;
v_b_2384_ = v___x_2388_;
goto _start;
}
else
{
return v_b_2384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg___boxed(lean_object* v_as_2392_, lean_object* v_i_2393_, lean_object* v_stop_2394_, lean_object* v_b_2395_){
_start:
{
size_t v_i_boxed_2396_; size_t v_stop_boxed_2397_; lean_object* v_res_2398_; 
v_i_boxed_2396_ = lean_unbox_usize(v_i_2393_);
lean_dec(v_i_2393_);
v_stop_boxed_2397_ = lean_unbox_usize(v_stop_2394_);
lean_dec(v_stop_2394_);
v_res_2398_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2392_, v_i_boxed_2396_, v_stop_boxed_2397_, v_b_2395_);
lean_dec_ref(v_as_2392_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go(lean_object* v_00_u03b1_2399_, lean_object* v_trie_2400_, lean_object* v_result_2401_){
_start:
{
lean_object* v___x_2402_; 
v___x_2402_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_trie_2400_, v_result_2401_);
return v___x_2402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(lean_object* v_00_u03b1_2403_, lean_object* v_as_2404_, size_t v_i_2405_, size_t v_stop_2406_, lean_object* v_b_2407_){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___redArg(v_as_2404_, v_i_2405_, v_stop_2406_, v_b_2407_);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0___boxed(lean_object* v_00_u03b1_2409_, lean_object* v_as_2410_, lean_object* v_i_2411_, lean_object* v_stop_2412_, lean_object* v_b_2413_){
_start:
{
size_t v_i_boxed_2414_; size_t v_stop_boxed_2415_; lean_object* v_res_2416_; 
v_i_boxed_2414_ = lean_unbox_usize(v_i_2411_);
lean_dec(v_i_2411_);
v_stop_boxed_2415_ = lean_unbox_usize(v_stop_2412_);
lean_dec(v_stop_2412_);
v_res_2416_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go_spec__0(v_00_u03b1_2409_, v_as_2410_, v_i_boxed_2414_, v_stop_boxed_2415_, v_b_2413_);
lean_dec_ref(v_as_2410_);
return v_res_2416_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(lean_object* v_d_2417_, lean_object* v_k_2418_, lean_object* v_result_2419_){
_start:
{
lean_object* v___x_2420_; 
v___x_2420_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_2417_, v_k_2418_);
if (lean_obj_tag(v___x_2420_) == 0)
{
return v_result_2419_;
}
else
{
lean_object* v_val_2421_; lean_object* v___x_2422_; 
v_val_2421_ = lean_ctor_get(v___x_2420_, 0);
lean_inc(v_val_2421_);
lean_dec_ref_known(v___x_2420_, 1);
v___x_2422_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey_go___redArg(v_val_2421_, v_result_2419_);
return v___x_2422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg___boxed(lean_object* v_d_2423_, lean_object* v_k_2424_, lean_object* v_result_2425_){
_start:
{
lean_object* v_res_2426_; 
v_res_2426_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2423_, v_k_2424_, v_result_2425_);
lean_dec(v_k_2424_);
lean_dec_ref(v_d_2423_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(lean_object* v_00_u03b1_2427_, lean_object* v_d_2428_, lean_object* v_k_2429_, lean_object* v_result_2430_){
_start:
{
lean_object* v___x_2431_; 
v___x_2431_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2428_, v_k_2429_, v_result_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___boxed(lean_object* v_00_u03b1_2432_, lean_object* v_d_2433_, lean_object* v_k_2434_, lean_object* v_result_2435_){
_start:
{
lean_object* v_res_2436_; 
v_res_2436_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey(v_00_u03b1_2432_, v_d_2433_, v_k_2434_, v_result_2435_);
lean_dec(v_k_2434_);
lean_dec_ref(v_d_2433_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(lean_object* v_e_2437_, lean_object* v_d_2438_, lean_object* v_result_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_){
_start:
{
lean_object* v___x_2445_; 
v___x_2445_ = l_Lean_Meta_DiscrTree_getMatchKeyRootFor(v_e_2437_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_);
if (lean_obj_tag(v___x_2445_) == 0)
{
lean_object* v_a_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2464_; 
v_a_2446_ = lean_ctor_get(v___x_2445_, 0);
v_isSharedCheck_2464_ = !lean_is_exclusive(v___x_2445_);
if (v_isSharedCheck_2464_ == 0)
{
v___x_2448_ = v___x_2445_;
v_isShared_2449_ = v_isSharedCheck_2464_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_a_2446_);
lean_dec(v___x_2445_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2464_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v_fst_2450_; lean_object* v_snd_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2463_; 
v_fst_2450_ = lean_ctor_get(v_a_2446_, 0);
v_snd_2451_ = lean_ctor_get(v_a_2446_, 1);
v_isSharedCheck_2463_ = !lean_is_exclusive(v_a_2446_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2453_ = v_a_2446_;
v_isShared_2454_ = v_isSharedCheck_2463_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_snd_2451_);
lean_inc(v_fst_2450_);
lean_dec(v_a_2446_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2463_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
goto v___jp_2455_;
v___jp_2455_:
{
lean_object* v___x_2456_; lean_object* v___x_2458_; 
v___x_2456_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getAllValuesForKey___redArg(v_d_2438_, v_fst_2450_, v_result_2439_);
lean_dec(v_fst_2450_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 0, v___x_2456_);
v___x_2458_ = v___x_2453_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v___x_2456_);
lean_ctor_set(v_reuseFailAlloc_2462_, 1, v_snd_2451_);
v___x_2458_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
lean_object* v___x_2460_; 
if (v_isShared_2449_ == 0)
{
lean_ctor_set(v___x_2448_, 0, v___x_2458_);
v___x_2460_ = v___x_2448_;
goto v_reusejp_2459_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v___x_2458_);
v___x_2460_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2459_;
}
v_reusejp_2459_:
{
return v___x_2460_;
}
}
}
}
}
}
else
{
lean_object* v_a_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2472_; 
lean_dec_ref(v_result_2439_);
v_a_2465_ = lean_ctor_get(v___x_2445_, 0);
v_isSharedCheck_2472_ = !lean_is_exclusive(v___x_2445_);
if (v_isSharedCheck_2472_ == 0)
{
v___x_2467_ = v___x_2445_;
v_isShared_2468_ = v_isSharedCheck_2472_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_a_2465_);
lean_dec(v___x_2445_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2472_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v___x_2470_; 
if (v_isShared_2468_ == 0)
{
v___x_2470_ = v___x_2467_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v_a_2465_);
v___x_2470_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
return v___x_2470_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0___boxed(lean_object* v_e_2473_, lean_object* v_d_2474_, lean_object* v_result_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2473_, v_d_2474_, v_result_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
lean_dec_ref(v_d_2474_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(lean_object* v_d_2482_, lean_object* v_e_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_){
_start:
{
lean_object* v___y_2490_; lean_object* v___x_2507_; uint8_t v_transparency_2508_; lean_object* v_result_2509_; uint8_t v___x_2510_; uint8_t v___x_2511_; 
v___x_2507_ = l_Lean_Meta_Context_config(v_a_2484_);
v_transparency_2508_ = lean_ctor_get_uint8(v___x_2507_, 9);
lean_dec_ref(v___x_2507_);
v_result_2509_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_2482_);
v___x_2510_ = 2;
v___x_2511_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2508_, v___x_2510_);
if (v___x_2511_ == 0)
{
lean_object* v_keyedConfig_2512_; uint8_t v_trackZetaDelta_2513_; lean_object* v_zetaDeltaSet_2514_; lean_object* v_lctx_2515_; lean_object* v_localInstances_2516_; lean_object* v_defEqCtx_x3f_2517_; lean_object* v_synthPendingDepth_2518_; lean_object* v_customCanUnfoldPredicate_x3f_2519_; uint8_t v_univApprox_2520_; uint8_t v_inTypeClassResolution_2521_; uint8_t v_cacheInferType_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
v_keyedConfig_2512_ = lean_ctor_get(v_a_2484_, 0);
v_trackZetaDelta_2513_ = lean_ctor_get_uint8(v_a_2484_, sizeof(void*)*7);
v_zetaDeltaSet_2514_ = lean_ctor_get(v_a_2484_, 1);
v_lctx_2515_ = lean_ctor_get(v_a_2484_, 2);
v_localInstances_2516_ = lean_ctor_get(v_a_2484_, 3);
v_defEqCtx_x3f_2517_ = lean_ctor_get(v_a_2484_, 4);
v_synthPendingDepth_2518_ = lean_ctor_get(v_a_2484_, 5);
v_customCanUnfoldPredicate_x3f_2519_ = lean_ctor_get(v_a_2484_, 6);
v_univApprox_2520_ = lean_ctor_get_uint8(v_a_2484_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2521_ = lean_ctor_get_uint8(v_a_2484_, sizeof(void*)*7 + 2);
v_cacheInferType_2522_ = lean_ctor_get_uint8(v_a_2484_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2512_);
v___x_2523_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2510_, v_keyedConfig_2512_);
lean_inc(v_customCanUnfoldPredicate_x3f_2519_);
lean_inc(v_synthPendingDepth_2518_);
lean_inc(v_defEqCtx_x3f_2517_);
lean_inc_ref(v_localInstances_2516_);
lean_inc_ref(v_lctx_2515_);
lean_inc(v_zetaDeltaSet_2514_);
v___x_2524_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
lean_ctor_set(v___x_2524_, 1, v_zetaDeltaSet_2514_);
lean_ctor_set(v___x_2524_, 2, v_lctx_2515_);
lean_ctor_set(v___x_2524_, 3, v_localInstances_2516_);
lean_ctor_set(v___x_2524_, 4, v_defEqCtx_x3f_2517_);
lean_ctor_set(v___x_2524_, 5, v_synthPendingDepth_2518_);
lean_ctor_set(v___x_2524_, 6, v_customCanUnfoldPredicate_x3f_2519_);
lean_ctor_set_uint8(v___x_2524_, sizeof(void*)*7, v_trackZetaDelta_2513_);
lean_ctor_set_uint8(v___x_2524_, sizeof(void*)*7 + 1, v_univApprox_2520_);
lean_ctor_set_uint8(v___x_2524_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2521_);
lean_ctor_set_uint8(v___x_2524_, sizeof(void*)*7 + 3, v_cacheInferType_2522_);
v___x_2525_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2483_, v_d_2482_, v_result_2509_, v___x_2524_, v_a_2485_, v_a_2486_, v_a_2487_);
lean_dec_ref_known(v___x_2524_, 7);
v___y_2490_ = v___x_2525_;
goto v___jp_2489_;
}
else
{
lean_object* v___x_2526_; 
v___x_2526_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___lam__0(v_e_2483_, v_d_2482_, v_result_2509_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_);
v___y_2490_ = v___x_2526_;
goto v___jp_2489_;
}
v___jp_2489_:
{
if (lean_obj_tag(v___y_2490_) == 0)
{
lean_object* v_a_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2498_; 
v_a_2491_ = lean_ctor_get(v___y_2490_, 0);
v_isSharedCheck_2498_ = !lean_is_exclusive(v___y_2490_);
if (v_isSharedCheck_2498_ == 0)
{
v___x_2493_ = v___y_2490_;
v_isShared_2494_ = v_isSharedCheck_2498_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_a_2491_);
lean_dec(v___y_2490_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2498_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v___x_2496_; 
if (v_isShared_2494_ == 0)
{
v___x_2496_ = v___x_2493_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_a_2491_);
v___x_2496_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
return v___x_2496_;
}
}
}
else
{
lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2506_; 
v_a_2499_ = lean_ctor_get(v___y_2490_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___y_2490_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2501_ = v___y_2490_;
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_dec(v___y_2490_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2504_; 
if (v_isShared_2502_ == 0)
{
v___x_2504_ = v___x_2501_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_a_2499_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___redArg___boxed(lean_object* v_d_2527_, lean_object* v_e_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_2527_, v_e_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_);
lean_dec(v_a_2532_);
lean_dec_ref(v_a_2531_);
lean_dec(v_a_2530_);
lean_dec_ref(v_a_2529_);
lean_dec_ref(v_d_2527_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal(lean_object* v_00_u03b1_2535_, lean_object* v_d_2536_, lean_object* v_e_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_){
_start:
{
lean_object* v___x_2543_; 
v___x_2543_ = l_Lean_Meta_DiscrTree_getMatchLiberal___redArg(v_d_2536_, v_e_2537_, v_a_2538_, v_a_2539_, v_a_2540_, v_a_2541_);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getMatchLiberal___boxed(lean_object* v_00_u03b1_2544_, lean_object* v_d_2545_, lean_object* v_e_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Lean_Meta_DiscrTree_getMatchLiberal(v_00_u03b1_2544_, v_d_2545_, v_e_2546_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_);
lean_dec(v_a_2550_);
lean_dec_ref(v_a_2549_);
lean_dec(v_a_2548_);
lean_dec_ref(v_a_2547_);
lean_dec_ref(v_d_2545_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(lean_object* v_skip_2553_, lean_object* v_todo_2554_, lean_object* v_ks_2555_, lean_object* v_i_2556_, lean_object* v_v_2557_, lean_object* v_result_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_){
_start:
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = lean_array_get_size(v_ks_2555_);
v___x_2565_ = lean_nat_dec_lt(v_i_2556_, v___x_2564_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; uint8_t v___x_2567_; 
lean_dec(v_i_2556_);
v___x_2566_ = lean_unsigned_to_nat(0u);
v___x_2567_ = lean_nat_dec_eq(v_skip_2553_, v___x_2566_);
lean_dec(v_skip_2553_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; 
lean_dec(v_v_2557_);
lean_dec_ref(v_todo_2554_);
v___x_2568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2568_, 0, v_result_2558_);
return v___x_2568_;
}
else
{
lean_object* v___x_2569_; uint8_t v___x_2570_; 
v___x_2569_ = lean_array_get_size(v_todo_2554_);
lean_dec_ref(v_todo_2554_);
v___x_2570_ = lean_nat_dec_eq(v___x_2569_, v___x_2566_);
if (v___x_2570_ == 0)
{
lean_object* v___x_2571_; 
lean_dec(v_v_2557_);
v___x_2571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2571_, 0, v_result_2558_);
return v___x_2571_;
}
else
{
lean_object* v___x_2572_; lean_object* v___x_2573_; 
v___x_2572_ = lean_array_push(v_result_2558_, v_v_2557_);
v___x_2573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2573_, 0, v___x_2572_);
return v___x_2573_;
}
}
}
else
{
lean_object* v_key_2574_; lean_object* v_zero_2575_; uint8_t v_isZero_2576_; 
v_key_2574_ = lean_array_fget_borrowed(v_ks_2555_, v_i_2556_);
v_zero_2575_ = lean_unsigned_to_nat(0u);
v_isZero_2576_ = lean_nat_dec_eq(v_skip_2553_, v_zero_2575_);
if (v_isZero_2576_ == 1)
{
lean_object* v___x_2577_; uint8_t v___x_2578_; 
lean_dec(v_skip_2553_);
v___x_2577_ = lean_array_get_size(v_todo_2554_);
v___x_2578_ = lean_nat_dec_eq(v___x_2577_, v_zero_2575_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v_e_2582_; lean_object* v_todo_2583_; lean_object* v___x_2584_; 
v___x_2579_ = l_Lean_instInhabitedExpr;
v___x_2580_ = lean_unsigned_to_nat(1u);
v___x_2581_ = lean_nat_sub(v___x_2577_, v___x_2580_);
v_e_2582_ = lean_array_get(v___x_2579_, v_todo_2554_, v___x_2581_);
lean_dec(v___x_2581_);
v_todo_2583_ = lean_array_pop(v_todo_2554_);
v___x_2584_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_2582_, v___x_2578_, v___x_2578_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_);
if (lean_obj_tag(v___x_2584_) == 0)
{
lean_object* v_a_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2617_; 
v_a_2585_ = lean_ctor_get(v___x_2584_, 0);
v_isSharedCheck_2617_ = !lean_is_exclusive(v___x_2584_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2587_ = v___x_2584_;
v_isShared_2588_ = v_isSharedCheck_2617_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_a_2585_);
lean_dec(v___x_2584_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2617_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v_fst_2589_; lean_object* v_snd_2590_; lean_object* v_result_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2605_; lean_object* v___y_2606_; lean_object* v___y_2607_; lean_object* v___y_2608_; 
v_fst_2589_ = lean_ctor_get(v_a_2585_, 0);
lean_inc(v_fst_2589_);
v_snd_2590_ = lean_ctor_get(v_a_2585_, 1);
lean_inc(v_snd_2590_);
lean_dec(v_a_2585_);
if (lean_obj_tag(v_fst_2589_) == 0)
{
lean_object* v___x_2614_; lean_object* v___x_2615_; 
lean_dec(v_snd_2590_);
lean_del_object(v___x_2587_);
v___x_2614_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2574_);
v___x_2615_ = lean_nat_add(v_i_2556_, v___x_2580_);
lean_dec(v_i_2556_);
v_skip_2553_ = v___x_2614_;
v_todo_2554_ = v_todo_2583_;
v_i_2556_ = v___x_2615_;
goto _start;
}
else
{
v___y_2605_ = v_a_2559_;
v___y_2606_ = v_a_2560_;
v___y_2607_ = v_a_2561_;
v___y_2608_ = v_a_2562_;
goto v___jp_2604_;
}
v___jp_2591_:
{
uint8_t v___x_2597_; 
v___x_2597_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2574_, v_fst_2589_);
lean_dec(v_fst_2589_);
if (v___x_2597_ == 0)
{
lean_object* v___x_2599_; 
lean_dec(v_snd_2590_);
lean_dec_ref(v_todo_2583_);
lean_dec(v_v_2557_);
lean_dec(v_i_2556_);
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 0, v_result_2592_);
v___x_2599_ = v___x_2587_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2600_; 
v_reuseFailAlloc_2600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2600_, 0, v_result_2592_);
v___x_2599_ = v_reuseFailAlloc_2600_;
goto v_reusejp_2598_;
}
v_reusejp_2598_:
{
return v___x_2599_;
}
}
else
{
lean_object* v___x_2601_; lean_object* v___x_2602_; 
lean_del_object(v___x_2587_);
v___x_2601_ = l_Array_append___redArg(v_todo_2583_, v_snd_2590_);
lean_dec(v_snd_2590_);
v___x_2602_ = lean_nat_add(v_i_2556_, v___x_2580_);
lean_dec(v_i_2556_);
v_skip_2553_ = v_zero_2575_;
v_todo_2554_ = v___x_2601_;
v_i_2556_ = v___x_2602_;
v_result_2558_ = v_result_2592_;
v_a_2559_ = v___y_2593_;
v_a_2560_ = v___y_2594_;
v_a_2561_ = v___y_2595_;
v_a_2562_ = v___y_2596_;
goto _start;
}
}
v___jp_2604_:
{
lean_object* v___x_2609_; uint8_t v___x_2610_; 
v___x_2609_ = lean_box(0);
v___x_2610_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2574_, v___x_2609_);
if (v___x_2610_ == 0)
{
v_result_2592_ = v_result_2558_;
v___y_2593_ = v___y_2605_;
v___y_2594_ = v___y_2606_;
v___y_2595_ = v___y_2607_;
v___y_2596_ = v___y_2608_;
goto v___jp_2591_;
}
else
{
lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2611_ = lean_nat_add(v_i_2556_, v___x_2580_);
lean_inc(v_v_2557_);
lean_inc_ref(v_todo_2583_);
v___x_2612_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_zero_2575_, v_todo_2583_, v_ks_2555_, v___x_2611_, v_v_2557_, v_result_2558_, v___y_2605_, v___y_2606_, v___y_2607_, v___y_2608_);
if (lean_obj_tag(v___x_2612_) == 0)
{
lean_object* v_a_2613_; 
v_a_2613_ = lean_ctor_get(v___x_2612_, 0);
lean_inc(v_a_2613_);
lean_dec_ref_known(v___x_2612_, 1);
v_result_2592_ = v_a_2613_;
v___y_2593_ = v___y_2605_;
v___y_2594_ = v___y_2606_;
v___y_2595_ = v___y_2607_;
v___y_2596_ = v___y_2608_;
goto v___jp_2591_;
}
else
{
lean_dec(v_snd_2590_);
lean_dec(v_fst_2589_);
lean_del_object(v___x_2587_);
lean_dec_ref(v_todo_2583_);
lean_dec(v_v_2557_);
lean_dec(v_i_2556_);
return v___x_2612_;
}
}
}
}
}
else
{
lean_object* v_a_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2625_; 
lean_dec_ref(v_todo_2583_);
lean_dec_ref(v_result_2558_);
lean_dec(v_v_2557_);
lean_dec(v_i_2556_);
v_a_2618_ = lean_ctor_get(v___x_2584_, 0);
v_isSharedCheck_2625_ = !lean_is_exclusive(v___x_2584_);
if (v_isSharedCheck_2625_ == 0)
{
v___x_2620_ = v___x_2584_;
v_isShared_2621_ = v_isSharedCheck_2625_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_a_2618_);
lean_dec(v___x_2584_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2625_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___x_2623_; 
if (v_isShared_2621_ == 0)
{
v___x_2623_ = v___x_2620_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v_a_2618_);
v___x_2623_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
return v___x_2623_;
}
}
}
}
else
{
lean_object* v___x_2626_; 
lean_dec(v_v_2557_);
lean_dec(v_i_2556_);
lean_dec_ref(v_todo_2554_);
v___x_2626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2626_, 0, v_result_2558_);
return v___x_2626_;
}
}
else
{
lean_object* v_one_2627_; lean_object* v_n_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; 
v_one_2627_ = lean_unsigned_to_nat(1u);
v_n_2628_ = lean_nat_sub(v_skip_2553_, v_one_2627_);
lean_dec(v_skip_2553_);
v___x_2629_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2574_);
v___x_2630_ = lean_nat_add(v_n_2628_, v___x_2629_);
lean_dec(v___x_2629_);
lean_dec(v_n_2628_);
v___x_2631_ = lean_nat_add(v_i_2556_, v_one_2627_);
lean_dec(v_i_2556_);
v_skip_2553_ = v___x_2630_;
v_i_2556_ = v___x_2631_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg___boxed(lean_object* v_skip_2633_, lean_object* v_todo_2634_, lean_object* v_ks_2635_, lean_object* v_i_2636_, lean_object* v_v_2637_, lean_object* v_result_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2633_, v_todo_2634_, v_ks_2635_, v_i_2636_, v_v_2637_, v_result_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec(v_a_2640_);
lean_dec_ref(v_a_2639_);
lean_dec_ref(v_ks_2635_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(lean_object* v_00_u03b1_2645_, lean_object* v_skip_2646_, lean_object* v_todo_2647_, lean_object* v_ks_2648_, lean_object* v_i_2649_, lean_object* v_v_2650_, lean_object* v_result_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_){
_start:
{
lean_object* v___x_2657_; 
v___x_2657_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2646_, v_todo_2647_, v_ks_2648_, v_i_2649_, v_v_2650_, v_result_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_);
return v___x_2657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___boxed(lean_object* v_00_u03b1_2658_, lean_object* v_skip_2659_, lean_object* v_todo_2660_, lean_object* v_ks_2661_, lean_object* v_i_2662_, lean_object* v_v_2663_, lean_object* v_result_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_){
_start:
{
lean_object* v_res_2670_; 
v_res_2670_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix(v_00_u03b1_2658_, v_skip_2659_, v_todo_2660_, v_ks_2661_, v_i_2662_, v_v_2663_, v_result_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec(v_a_2666_);
lean_dec_ref(v_a_2665_);
lean_dec_ref(v_ks_2661_);
return v_res_2670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(lean_object* v_todo_2671_, lean_object* v_as_2672_, size_t v_i_2673_, size_t v_stop_2674_, lean_object* v_b_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
uint8_t v___x_2681_; 
v___x_2681_ = lean_usize_dec_eq(v_i_2673_, v_stop_2674_);
if (v___x_2681_ == 0)
{
lean_object* v___x_2682_; lean_object* v_fst_2683_; lean_object* v_snd_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2682_ = lean_array_uget_borrowed(v_as_2672_, v_i_2673_);
v_fst_2683_ = lean_ctor_get(v___x_2682_, 0);
v_snd_2684_ = lean_ctor_get(v___x_2682_, 1);
v___x_2685_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2683_);
lean_inc(v_snd_2684_);
lean_inc_ref(v_todo_2671_);
v___x_2686_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2685_, v_todo_2671_, v_snd_2684_, v_b_2675_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
if (lean_obj_tag(v___x_2686_) == 0)
{
lean_object* v_a_2687_; size_t v___x_2688_; size_t v___x_2689_; lean_object* v___x_2690_; 
v_a_2687_ = lean_ctor_get(v___x_2686_, 0);
lean_inc(v_a_2687_);
lean_dec_ref_known(v___x_2686_, 1);
v___x_2688_ = ((size_t)1ULL);
v___x_2689_ = lean_usize_add(v_i_2673_, v___x_2688_);
v___x_2690_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_2671_, v_as_2672_, v___x_2689_, v_stop_2674_, v_a_2687_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
return v___x_2690_;
}
else
{
lean_dec_ref(v_todo_2671_);
return v___x_2686_;
}
}
else
{
lean_object* v___x_2691_; 
lean_dec_ref(v_todo_2671_);
v___x_2691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2691_, 0, v_b_2675_);
return v___x_2691_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(lean_object* v_n_2692_, lean_object* v_todo_2693_, lean_object* v_as_2694_, size_t v_i_2695_, size_t v_stop_2696_, lean_object* v_b_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_){
_start:
{
uint8_t v___x_2703_; 
v___x_2703_ = lean_usize_dec_eq(v_i_2695_, v_stop_2696_);
if (v___x_2703_ == 0)
{
lean_object* v___x_2704_; lean_object* v_fst_2705_; lean_object* v_snd_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; 
v___x_2704_ = lean_array_uget_borrowed(v_as_2694_, v_i_2695_);
v_fst_2705_ = lean_ctor_get(v___x_2704_, 0);
v_snd_2706_ = lean_ctor_get(v___x_2704_, 1);
v___x_2707_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2705_);
v___x_2708_ = lean_nat_add(v_n_2692_, v___x_2707_);
lean_dec(v___x_2707_);
lean_inc(v_snd_2706_);
lean_inc_ref(v_todo_2693_);
v___x_2709_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2708_, v_todo_2693_, v_snd_2706_, v_b_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_);
if (lean_obj_tag(v___x_2709_) == 0)
{
lean_object* v_a_2710_; size_t v___x_2711_; size_t v___x_2712_; 
v_a_2710_ = lean_ctor_get(v___x_2709_, 0);
lean_inc(v_a_2710_);
lean_dec_ref_known(v___x_2709_, 1);
v___x_2711_ = ((size_t)1ULL);
v___x_2712_ = lean_usize_add(v_i_2695_, v___x_2711_);
v_i_2695_ = v___x_2712_;
v_b_2697_ = v_a_2710_;
goto _start;
}
else
{
lean_dec_ref(v_todo_2693_);
return v___x_2709_;
}
}
else
{
lean_object* v___x_2714_; 
lean_dec_ref(v_todo_2693_);
v___x_2714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2714_, 0, v_b_2697_);
return v___x_2714_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(lean_object* v_n_2715_, lean_object* v_todo_2716_, lean_object* v_as_2717_, size_t v_i_2718_, size_t v_stop_2719_, lean_object* v_b_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
uint8_t v___x_2726_; 
v___x_2726_ = lean_usize_dec_eq(v_i_2718_, v_stop_2719_);
if (v___x_2726_ == 0)
{
lean_object* v___x_2727_; lean_object* v_fst_2728_; lean_object* v_snd_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v___x_2727_ = lean_array_uget_borrowed(v_as_2717_, v_i_2718_);
v_fst_2728_ = lean_ctor_get(v___x_2727_, 0);
v_snd_2729_ = lean_ctor_get(v___x_2727_, 1);
v___x_2730_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2728_);
v___x_2731_ = lean_nat_add(v_n_2715_, v___x_2730_);
lean_dec(v___x_2730_);
lean_inc(v_snd_2729_);
lean_inc_ref(v_todo_2716_);
v___x_2732_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2731_, v_todo_2716_, v_snd_2729_, v_b_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
if (lean_obj_tag(v___x_2732_) == 0)
{
lean_object* v_a_2733_; size_t v___x_2734_; size_t v___x_2735_; lean_object* v___x_2736_; 
v_a_2733_ = lean_ctor_get(v___x_2732_, 0);
lean_inc(v_a_2733_);
lean_dec_ref_known(v___x_2732_, 1);
v___x_2734_ = ((size_t)1ULL);
v___x_2735_ = lean_usize_add(v_i_2718_, v___x_2734_);
v___x_2736_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_n_2715_, v_todo_2716_, v_as_2717_, v___x_2735_, v_stop_2719_, v_a_2733_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
return v___x_2736_;
}
else
{
lean_dec_ref(v_todo_2716_);
return v___x_2732_;
}
}
else
{
lean_object* v___x_2737_; 
lean_dec_ref(v_todo_2716_);
v___x_2737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2737_, 0, v_b_2720_);
return v___x_2737_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(lean_object* v_skip_2738_, lean_object* v_todo_2739_, lean_object* v_c_2740_, lean_object* v_result_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v___y_2748_; lean_object* v_val_2752_; 
if (lean_obj_tag(v_c_2740_) == 3)
{
lean_object* v_keys_2755_; lean_object* v_i_2756_; lean_object* v_v_2757_; lean_object* v___x_2758_; 
v_keys_2755_ = lean_ctor_get(v_c_2740_, 0);
lean_inc_ref(v_keys_2755_);
v_i_2756_ = lean_ctor_get(v_c_2740_, 1);
lean_inc(v_i_2756_);
v_v_2757_ = lean_ctor_get(v_c_2740_, 2);
lean_inc(v_v_2757_);
lean_dec_ref_known(v_c_2740_, 3);
v___x_2758_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_processSuffix___redArg(v_skip_2738_, v_todo_2739_, v_keys_2755_, v_i_2756_, v_v_2757_, v_result_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
lean_dec_ref(v_keys_2755_);
return v___x_2758_;
}
else
{
lean_object* v_zero_2759_; uint8_t v_isZero_2760_; 
v_zero_2759_ = lean_unsigned_to_nat(0u);
v_isZero_2760_ = lean_nat_dec_eq(v_skip_2738_, v_zero_2759_);
if (v_isZero_2760_ == 1)
{
lean_object* v___x_2761_; lean_object* v___y_2763_; lean_object* v_val_2764_; lean_object* v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v_val_2784_; lean_object* v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v_val_2797_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; lean_object* v_result_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v_val_2843_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v_val_2855_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; uint8_t v___x_2879_; 
lean_dec(v_skip_2738_);
v___x_2761_ = lean_array_get_size(v_todo_2739_);
v___x_2879_ = lean_nat_dec_eq(v___x_2761_, v_zero_2759_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; lean_object* v_val_2901_; 
v___x_2880_ = l_Lean_instInhabitedExpr;
switch(lean_obj_tag(v_c_2740_))
{
case 2:
{
lean_object* v___x_2906_; 
lean_inc_ref(v_c_2740_);
v___x_2906_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v_val_2901_ = v___x_2906_;
goto v___jp_2900_;
}
case 3:
{
lean_object* v___x_2907_; 
lean_inc_ref(v_c_2740_);
v___x_2907_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v_val_2901_ = v___x_2907_;
goto v___jp_2900_;
}
default: 
{
lean_inc_ref(v_c_2740_);
v_val_2901_ = v_c_2740_;
goto v___jp_2900_;
}
}
v___jp_2881_:
{
lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v_e_2884_; lean_object* v_todo_2885_; lean_object* v___x_2886_; 
v___x_2882_ = lean_unsigned_to_nat(1u);
v___x_2883_ = lean_nat_sub(v___x_2761_, v___x_2882_);
v_e_2884_ = lean_array_get(v___x_2880_, v_todo_2739_, v___x_2883_);
lean_dec(v___x_2883_);
v_todo_2885_ = lean_array_pop(v_todo_2739_);
v___x_2886_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_2884_, v___x_2879_, v___x_2879_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
if (lean_obj_tag(v___x_2886_) == 0)
{
lean_object* v_a_2887_; lean_object* v_fst_2888_; 
v_a_2887_ = lean_ctor_get(v___x_2886_, 0);
lean_inc(v_a_2887_);
lean_dec_ref_known(v___x_2886_, 1);
v_fst_2888_ = lean_ctor_get(v_a_2887_, 0);
lean_inc(v_fst_2888_);
if (lean_obj_tag(v_fst_2888_) == 0)
{
lean_dec(v_a_2887_);
switch(lean_obj_tag(v_c_2740_))
{
case 2:
{
lean_object* v___x_2889_; 
v___x_2889_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v___y_2763_ = v_todo_2885_;
v_val_2764_ = v___x_2889_;
goto v___jp_2762_;
}
case 3:
{
lean_object* v___x_2890_; 
v___x_2890_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v___y_2763_ = v_todo_2885_;
v_val_2764_ = v___x_2890_;
goto v___jp_2762_;
}
default: 
{
v___y_2763_ = v_todo_2885_;
v_val_2764_ = v_c_2740_;
goto v___jp_2762_;
}
}
}
else
{
lean_object* v_snd_2891_; 
v_snd_2891_ = lean_ctor_get(v_a_2887_, 1);
lean_inc(v_snd_2891_);
lean_dec(v_a_2887_);
v___y_2869_ = v_todo_2885_;
v___y_2870_ = v_fst_2888_;
v___y_2871_ = v___x_2882_;
v___y_2872_ = v_snd_2891_;
v___y_2873_ = v_a_2742_;
v___y_2874_ = v_a_2743_;
v___y_2875_ = v_a_2744_;
v___y_2876_ = v_a_2745_;
goto v___jp_2868_;
}
}
else
{
lean_object* v_a_2892_; lean_object* v___x_2894_; uint8_t v_isShared_2895_; uint8_t v_isSharedCheck_2899_; 
lean_dec_ref(v_todo_2885_);
lean_dec_ref(v_result_2741_);
lean_dec_ref(v_c_2740_);
v_a_2892_ = lean_ctor_get(v___x_2886_, 0);
v_isSharedCheck_2899_ = !lean_is_exclusive(v___x_2886_);
if (v_isSharedCheck_2899_ == 0)
{
v___x_2894_ = v___x_2886_;
v_isShared_2895_ = v_isSharedCheck_2899_;
goto v_resetjp_2893_;
}
else
{
lean_inc(v_a_2892_);
lean_dec(v___x_2886_);
v___x_2894_ = lean_box(0);
v_isShared_2895_ = v_isSharedCheck_2899_;
goto v_resetjp_2893_;
}
v_resetjp_2893_:
{
lean_object* v___x_2897_; 
if (v_isShared_2895_ == 0)
{
v___x_2897_ = v___x_2894_;
goto v_reusejp_2896_;
}
else
{
lean_object* v_reuseFailAlloc_2898_; 
v_reuseFailAlloc_2898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2898_, 0, v_a_2892_);
v___x_2897_ = v_reuseFailAlloc_2898_;
goto v_reusejp_2896_;
}
v_reusejp_2896_:
{
return v___x_2897_;
}
}
}
}
v___jp_2900_:
{
if (lean_obj_tag(v_val_2901_) == 0)
{
lean_dec_ref_known(v_val_2901_, 2);
goto v___jp_2881_;
}
else
{
lean_object* v_children_2902_; lean_object* v___x_2903_; uint8_t v___x_2904_; 
v_children_2902_ = lean_ctor_get(v_val_2901_, 1);
lean_inc_ref(v_children_2902_);
lean_dec_ref_known(v_val_2901_, 2);
v___x_2903_ = lean_array_get_size(v_children_2902_);
lean_dec_ref(v_children_2902_);
v___x_2904_ = lean_nat_dec_eq(v___x_2903_, v_zero_2759_);
if (v___x_2904_ == 0)
{
goto v___jp_2881_;
}
else
{
lean_object* v___x_2905_; 
lean_dec_ref(v_c_2740_);
lean_dec_ref(v_todo_2739_);
v___x_2905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2905_, 0, v_result_2741_);
return v___x_2905_;
}
}
}
}
else
{
lean_dec_ref(v_todo_2739_);
switch(lean_obj_tag(v_c_2740_))
{
case 2:
{
lean_object* v___x_2908_; 
v___x_2908_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v_val_2752_ = v___x_2908_;
goto v___jp_2751_;
}
case 3:
{
lean_object* v___x_2909_; 
v___x_2909_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v_val_2752_ = v___x_2909_;
goto v___jp_2751_;
}
default: 
{
v_val_2752_ = v_c_2740_;
goto v___jp_2751_;
}
}
}
v___jp_2762_:
{
if (lean_obj_tag(v_val_2764_) == 0)
{
lean_object* v_key_2765_; lean_object* v_child_2766_; lean_object* v___x_2767_; 
v_key_2765_ = lean_ctor_get(v_val_2764_, 0);
lean_inc(v_key_2765_);
v_child_2766_ = lean_ctor_get(v_val_2764_, 1);
lean_inc_ref(v_child_2766_);
lean_dec_ref_known(v_val_2764_, 2);
v___x_2767_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2765_);
lean_dec(v_key_2765_);
v_skip_2738_ = v___x_2767_;
v_todo_2739_ = v___y_2763_;
v_c_2740_ = v_child_2766_;
goto _start;
}
else
{
lean_object* v_children_2769_; lean_object* v___x_2770_; uint8_t v___x_2771_; 
v_children_2769_ = lean_ctor_get(v_val_2764_, 1);
lean_inc_ref(v_children_2769_);
lean_dec_ref_known(v_val_2764_, 2);
v___x_2770_ = lean_array_get_size(v_children_2769_);
v___x_2771_ = lean_nat_dec_lt(v_zero_2759_, v___x_2770_);
if (v___x_2771_ == 0)
{
lean_object* v___x_2772_; 
lean_dec_ref(v_children_2769_);
lean_dec_ref(v___y_2763_);
v___x_2772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2772_, 0, v_result_2741_);
return v___x_2772_;
}
else
{
size_t v___x_2773_; size_t v___x_2774_; lean_object* v___x_2775_; 
v___x_2773_ = ((size_t)0ULL);
v___x_2774_ = lean_usize_of_nat(v___x_2770_);
v___x_2775_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v___y_2763_, v_children_2769_, v___x_2773_, v___x_2774_, v_result_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
lean_dec_ref(v_children_2769_);
return v___x_2775_;
}
}
}
v___jp_2776_:
{
lean_object* v___x_2785_; 
v___x_2785_ = l_Array_append___redArg(v___y_2780_, v___y_2783_);
lean_dec_ref(v___y_2783_);
v_skip_2738_ = v_zero_2759_;
v_todo_2739_ = v___x_2785_;
v_c_2740_ = v_val_2784_;
v_result_2741_ = v___y_2777_;
v_a_2742_ = v___y_2782_;
v_a_2743_ = v___y_2781_;
v_a_2744_ = v___y_2778_;
v_a_2745_ = v___y_2779_;
goto _start;
}
v___jp_2787_:
{
if (lean_obj_tag(v_val_2797_) == 0)
{
lean_object* v_key_2798_; lean_object* v_child_2799_; uint8_t v___x_2800_; 
v_key_2798_ = lean_ctor_get(v_val_2797_, 0);
lean_inc(v_key_2798_);
v_child_2799_ = lean_ctor_get(v_val_2797_, 1);
lean_inc_ref(v_child_2799_);
lean_dec_ref_known(v_val_2797_, 2);
v___x_2800_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2798_, v___y_2793_);
lean_dec(v___y_2793_);
lean_dec(v_key_2798_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2801_; 
lean_dec_ref(v_child_2799_);
lean_dec_ref(v___y_2795_);
lean_dec_ref(v___y_2790_);
v___x_2801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2801_, 0, v___y_2788_);
return v___x_2801_;
}
else
{
v___y_2777_ = v___y_2788_;
v___y_2778_ = v___y_2789_;
v___y_2779_ = v___y_2791_;
v___y_2780_ = v___y_2790_;
v___y_2781_ = v___y_2794_;
v___y_2782_ = v___y_2796_;
v___y_2783_ = v___y_2795_;
v_val_2784_ = v_child_2799_;
goto v___jp_2776_;
}
}
else
{
lean_object* v_children_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2820_; 
v_children_2802_ = lean_ctor_get(v_val_2797_, 1);
v_isSharedCheck_2820_ = !lean_is_exclusive(v_val_2797_);
if (v_isSharedCheck_2820_ == 0)
{
lean_object* v_unused_2821_; 
v_unused_2821_ = lean_ctor_get(v_val_2797_, 0);
lean_dec(v_unused_2821_);
v___x_2804_ = v_val_2797_;
v_isShared_2805_ = v_isSharedCheck_2820_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_children_2802_);
lean_dec(v_val_2797_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2820_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2806_ = lean_array_get_size(v_children_2802_);
v___x_2807_ = lean_nat_dec_lt(v_zero_2759_, v___x_2806_);
if (v___x_2807_ == 0)
{
lean_object* v___x_2808_; 
lean_del_object(v___x_2804_);
lean_dec_ref(v_children_2802_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2790_);
v___x_2808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2808_, 0, v___y_2788_);
return v___x_2808_;
}
else
{
lean_object* v___x_2809_; uint8_t v___x_2810_; 
v___x_2809_ = lean_nat_sub(v___x_2806_, v___y_2792_);
v___x_2810_ = lean_nat_dec_le(v_zero_2759_, v___x_2809_);
if (v___x_2810_ == 0)
{
lean_object* v___x_2811_; 
lean_dec(v___x_2809_);
lean_del_object(v___x_2804_);
lean_dec_ref(v_children_2802_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2790_);
v___x_2811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2811_, 0, v___y_2788_);
return v___x_2811_;
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2814_; 
v___x_2812_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0___redArg___closed__0));
if (v_isShared_2805_ == 0)
{
lean_ctor_set_tag(v___x_2804_, 0);
lean_ctor_set(v___x_2804_, 1, v___x_2812_);
lean_ctor_set(v___x_2804_, 0, v___y_2793_);
v___x_2814_ = v___x_2804_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___y_2793_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v___x_2812_);
v___x_2814_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
lean_object* v___x_2815_; 
v___x_2815_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getMatchLoop_spec__0_spec__0___redArg(v_children_2802_, v___x_2814_, v_zero_2759_, v___x_2809_);
lean_dec_ref(v___x_2814_);
lean_dec_ref(v_children_2802_);
if (lean_obj_tag(v___x_2815_) == 0)
{
lean_object* v___x_2816_; 
lean_dec_ref(v___y_2795_);
lean_dec_ref(v___y_2790_);
v___x_2816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2816_, 0, v___y_2788_);
return v___x_2816_;
}
else
{
lean_object* v_val_2817_; lean_object* v_snd_2818_; 
v_val_2817_ = lean_ctor_get(v___x_2815_, 0);
lean_inc(v_val_2817_);
lean_dec_ref_known(v___x_2815_, 1);
v_snd_2818_ = lean_ctor_get(v_val_2817_, 1);
lean_inc(v_snd_2818_);
lean_dec(v_val_2817_);
v___y_2777_ = v___y_2788_;
v___y_2778_ = v___y_2789_;
v___y_2779_ = v___y_2791_;
v___y_2780_ = v___y_2790_;
v___y_2781_ = v___y_2794_;
v___y_2782_ = v___y_2796_;
v___y_2783_ = v___y_2795_;
v_val_2784_ = v_snd_2818_;
goto v___jp_2776_;
}
}
}
}
}
}
}
v___jp_2822_:
{
switch(lean_obj_tag(v_c_2740_))
{
case 2:
{
lean_object* v___x_2832_; 
v___x_2832_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v___y_2788_ = v_result_2827_;
v___y_2789_ = v___y_2830_;
v___y_2790_ = v___y_2823_;
v___y_2791_ = v___y_2831_;
v___y_2792_ = v___y_2825_;
v___y_2793_ = v___y_2824_;
v___y_2794_ = v___y_2829_;
v___y_2795_ = v___y_2826_;
v___y_2796_ = v___y_2828_;
v_val_2797_ = v___x_2832_;
goto v___jp_2787_;
}
case 3:
{
lean_object* v___x_2833_; 
v___x_2833_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v___y_2788_ = v_result_2827_;
v___y_2789_ = v___y_2830_;
v___y_2790_ = v___y_2823_;
v___y_2791_ = v___y_2831_;
v___y_2792_ = v___y_2825_;
v___y_2793_ = v___y_2824_;
v___y_2794_ = v___y_2829_;
v___y_2795_ = v___y_2826_;
v___y_2796_ = v___y_2828_;
v_val_2797_ = v___x_2833_;
goto v___jp_2787_;
}
default: 
{
v___y_2788_ = v_result_2827_;
v___y_2789_ = v___y_2830_;
v___y_2790_ = v___y_2823_;
v___y_2791_ = v___y_2831_;
v___y_2792_ = v___y_2825_;
v___y_2793_ = v___y_2824_;
v___y_2794_ = v___y_2829_;
v___y_2795_ = v___y_2826_;
v___y_2796_ = v___y_2828_;
v_val_2797_ = v_c_2740_;
goto v___jp_2787_;
}
}
}
v___jp_2834_:
{
lean_object* v___x_2844_; 
lean_inc_ref(v___y_2837_);
v___x_2844_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_zero_2759_, v___y_2837_, v_val_2843_, v_result_2741_, v___y_2835_, v___y_2836_, v___y_2842_, v___y_2840_);
if (lean_obj_tag(v___x_2844_) == 0)
{
lean_object* v_a_2845_; 
v_a_2845_ = lean_ctor_get(v___x_2844_, 0);
lean_inc(v_a_2845_);
lean_dec_ref_known(v___x_2844_, 1);
v___y_2823_ = v___y_2837_;
v___y_2824_ = v___y_2839_;
v___y_2825_ = v___y_2838_;
v___y_2826_ = v___y_2841_;
v_result_2827_ = v_a_2845_;
v___y_2828_ = v___y_2835_;
v___y_2829_ = v___y_2836_;
v___y_2830_ = v___y_2842_;
v___y_2831_ = v___y_2840_;
goto v___jp_2822_;
}
else
{
lean_dec_ref(v___y_2841_);
lean_dec(v___y_2839_);
lean_dec_ref(v___y_2837_);
lean_dec_ref(v_c_2740_);
return v___x_2844_;
}
}
v___jp_2846_:
{
if (lean_obj_tag(v_val_2855_) == 0)
{
lean_object* v_key_2856_; lean_object* v_child_2857_; lean_object* v___x_2858_; uint8_t v___x_2859_; 
v_key_2856_ = lean_ctor_get(v_val_2855_, 0);
lean_inc(v_key_2856_);
v_child_2857_ = lean_ctor_get(v_val_2855_, 1);
lean_inc_ref(v_child_2857_);
lean_dec_ref_known(v_val_2855_, 2);
v___x_2858_ = lean_box(0);
v___x_2859_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2856_, v___x_2858_);
lean_dec(v_key_2856_);
if (v___x_2859_ == 0)
{
lean_dec_ref(v_child_2857_);
v___y_2823_ = v___y_2849_;
v___y_2824_ = v___y_2851_;
v___y_2825_ = v___y_2850_;
v___y_2826_ = v___y_2853_;
v_result_2827_ = v_result_2741_;
v___y_2828_ = v___y_2847_;
v___y_2829_ = v___y_2848_;
v___y_2830_ = v___y_2854_;
v___y_2831_ = v___y_2852_;
goto v___jp_2822_;
}
else
{
v___y_2835_ = v___y_2847_;
v___y_2836_ = v___y_2848_;
v___y_2837_ = v___y_2849_;
v___y_2838_ = v___y_2850_;
v___y_2839_ = v___y_2851_;
v___y_2840_ = v___y_2852_;
v___y_2841_ = v___y_2853_;
v___y_2842_ = v___y_2854_;
v_val_2843_ = v_child_2857_;
goto v___jp_2834_;
}
}
else
{
lean_object* v_children_2860_; lean_object* v___x_2861_; uint8_t v___x_2862_; 
v_children_2860_ = lean_ctor_get(v_val_2855_, 1);
lean_inc_ref(v_children_2860_);
lean_dec_ref_known(v_val_2855_, 2);
v___x_2861_ = lean_array_get_size(v_children_2860_);
v___x_2862_ = lean_nat_dec_lt(v_zero_2759_, v___x_2861_);
if (v___x_2862_ == 0)
{
lean_dec_ref(v_children_2860_);
v___y_2823_ = v___y_2849_;
v___y_2824_ = v___y_2851_;
v___y_2825_ = v___y_2850_;
v___y_2826_ = v___y_2853_;
v_result_2827_ = v_result_2741_;
v___y_2828_ = v___y_2847_;
v___y_2829_ = v___y_2848_;
v___y_2830_ = v___y_2854_;
v___y_2831_ = v___y_2852_;
goto v___jp_2822_;
}
else
{
lean_object* v___x_2863_; lean_object* v_fst_2864_; lean_object* v_snd_2865_; lean_object* v___x_2866_; uint8_t v___x_2867_; 
v___x_2863_ = lean_array_fget(v_children_2860_, v_zero_2759_);
lean_dec_ref(v_children_2860_);
v_fst_2864_ = lean_ctor_get(v___x_2863_, 0);
lean_inc(v_fst_2864_);
v_snd_2865_ = lean_ctor_get(v___x_2863_, 1);
lean_inc(v_snd_2865_);
lean_dec(v___x_2863_);
v___x_2866_ = lean_box(0);
v___x_2867_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_2864_, v___x_2866_);
lean_dec(v_fst_2864_);
if (v___x_2867_ == 0)
{
lean_dec(v_snd_2865_);
v___y_2823_ = v___y_2849_;
v___y_2824_ = v___y_2851_;
v___y_2825_ = v___y_2850_;
v___y_2826_ = v___y_2853_;
v_result_2827_ = v_result_2741_;
v___y_2828_ = v___y_2847_;
v___y_2829_ = v___y_2848_;
v___y_2830_ = v___y_2854_;
v___y_2831_ = v___y_2852_;
goto v___jp_2822_;
}
else
{
v___y_2835_ = v___y_2847_;
v___y_2836_ = v___y_2848_;
v___y_2837_ = v___y_2849_;
v___y_2838_ = v___y_2850_;
v___y_2839_ = v___y_2851_;
v___y_2840_ = v___y_2852_;
v___y_2841_ = v___y_2853_;
v___y_2842_ = v___y_2854_;
v_val_2843_ = v_snd_2865_;
goto v___jp_2834_;
}
}
}
}
v___jp_2868_:
{
switch(lean_obj_tag(v_c_2740_))
{
case 2:
{
lean_object* v___x_2877_; 
lean_inc_ref(v_c_2740_);
v___x_2877_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v___y_2847_ = v___y_2873_;
v___y_2848_ = v___y_2874_;
v___y_2849_ = v___y_2869_;
v___y_2850_ = v___y_2871_;
v___y_2851_ = v___y_2870_;
v___y_2852_ = v___y_2876_;
v___y_2853_ = v___y_2872_;
v___y_2854_ = v___y_2875_;
v_val_2855_ = v___x_2877_;
goto v___jp_2846_;
}
case 3:
{
lean_object* v___x_2878_; 
lean_inc_ref(v_c_2740_);
v___x_2878_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v___y_2847_ = v___y_2873_;
v___y_2848_ = v___y_2874_;
v___y_2849_ = v___y_2869_;
v___y_2850_ = v___y_2871_;
v___y_2851_ = v___y_2870_;
v___y_2852_ = v___y_2876_;
v___y_2853_ = v___y_2872_;
v___y_2854_ = v___y_2875_;
v_val_2855_ = v___x_2878_;
goto v___jp_2846_;
}
default: 
{
lean_inc_ref(v_c_2740_);
v___y_2847_ = v___y_2873_;
v___y_2848_ = v___y_2874_;
v___y_2849_ = v___y_2869_;
v___y_2850_ = v___y_2871_;
v___y_2851_ = v___y_2870_;
v___y_2852_ = v___y_2876_;
v___y_2853_ = v___y_2872_;
v___y_2854_ = v___y_2875_;
v_val_2855_ = v_c_2740_;
goto v___jp_2846_;
}
}
}
}
else
{
lean_object* v_one_2910_; lean_object* v_n_2911_; lean_object* v_val_2913_; 
v_one_2910_ = lean_unsigned_to_nat(1u);
v_n_2911_ = lean_nat_sub(v_skip_2738_, v_one_2910_);
lean_dec(v_skip_2738_);
switch(lean_obj_tag(v_c_2740_))
{
case 2:
{
lean_object* v___x_2926_; 
v___x_2926_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v_val_2913_ = v___x_2926_;
goto v___jp_2912_;
}
case 3:
{
lean_object* v___x_2927_; 
v___x_2927_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_2740_);
v_val_2913_ = v___x_2927_;
goto v___jp_2912_;
}
default: 
{
v_val_2913_ = v_c_2740_;
goto v___jp_2912_;
}
}
v___jp_2912_:
{
if (lean_obj_tag(v_val_2913_) == 0)
{
lean_object* v_key_2914_; lean_object* v_child_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v_key_2914_ = lean_ctor_get(v_val_2913_, 0);
lean_inc(v_key_2914_);
v_child_2915_ = lean_ctor_get(v_val_2913_, 1);
lean_inc_ref(v_child_2915_);
lean_dec_ref_known(v_val_2913_, 2);
v___x_2916_ = l_Lean_Meta_DiscrTree_Key_arity(v_key_2914_);
lean_dec(v_key_2914_);
v___x_2917_ = lean_nat_add(v_n_2911_, v___x_2916_);
lean_dec(v___x_2916_);
lean_dec(v_n_2911_);
v_skip_2738_ = v___x_2917_;
v_c_2740_ = v_child_2915_;
goto _start;
}
else
{
lean_object* v_children_2919_; lean_object* v___x_2920_; uint8_t v___x_2921_; 
v_children_2919_ = lean_ctor_get(v_val_2913_, 1);
lean_inc_ref(v_children_2919_);
lean_dec_ref_known(v_val_2913_, 2);
v___x_2920_ = lean_array_get_size(v_children_2919_);
v___x_2921_ = lean_nat_dec_lt(v_zero_2759_, v___x_2920_);
if (v___x_2921_ == 0)
{
lean_object* v___x_2922_; 
lean_dec_ref(v_children_2919_);
lean_dec(v_n_2911_);
lean_dec_ref(v_todo_2739_);
v___x_2922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2922_, 0, v_result_2741_);
return v___x_2922_;
}
else
{
size_t v___x_2923_; size_t v___x_2924_; lean_object* v___x_2925_; 
v___x_2923_ = ((size_t)0ULL);
v___x_2924_ = lean_usize_of_nat(v___x_2920_);
v___x_2925_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_n_2911_, v_todo_2739_, v_children_2919_, v___x_2923_, v___x_2924_, v_result_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
lean_dec_ref(v_children_2919_);
lean_dec(v_n_2911_);
return v___x_2925_;
}
}
}
}
}
v___jp_2747_:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2749_ = l_Array_append___redArg(v_result_2741_, v___y_2748_);
lean_dec_ref(v___y_2748_);
v___x_2750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2750_, 0, v___x_2749_);
return v___x_2750_;
}
v___jp_2751_:
{
if (lean_obj_tag(v_val_2752_) == 0)
{
lean_object* v___x_2753_; 
lean_dec_ref_known(v_val_2752_, 2);
v___x_2753_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___y_2748_ = v___x_2753_;
goto v___jp_2747_;
}
else
{
lean_object* v_vs_2754_; 
v_vs_2754_ = lean_ctor_get(v_val_2752_, 0);
lean_inc_ref(v_vs_2754_);
lean_dec_ref_known(v_val_2752_, 2);
v___y_2748_ = v_vs_2754_;
goto v___jp_2747_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(lean_object* v_todo_2928_, lean_object* v_as_2929_, size_t v_i_2930_, size_t v_stop_2931_, lean_object* v_b_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
uint8_t v___x_2938_; 
v___x_2938_ = lean_usize_dec_eq(v_i_2930_, v_stop_2931_);
if (v___x_2938_ == 0)
{
lean_object* v___x_2939_; lean_object* v_fst_2940_; lean_object* v_snd_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2939_ = lean_array_uget_borrowed(v_as_2929_, v_i_2930_);
v_fst_2940_ = lean_ctor_get(v___x_2939_, 0);
v_snd_2941_ = lean_ctor_get(v___x_2939_, 1);
v___x_2942_ = l_Lean_Meta_DiscrTree_Key_arity(v_fst_2940_);
lean_inc(v_snd_2941_);
lean_inc_ref(v_todo_2928_);
v___x_2943_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_2942_, v_todo_2928_, v_snd_2941_, v_b_2932_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_);
if (lean_obj_tag(v___x_2943_) == 0)
{
lean_object* v_a_2944_; size_t v___x_2945_; size_t v___x_2946_; 
v_a_2944_ = lean_ctor_get(v___x_2943_, 0);
lean_inc(v_a_2944_);
lean_dec_ref_known(v___x_2943_, 1);
v___x_2945_ = ((size_t)1ULL);
v___x_2946_ = lean_usize_add(v_i_2930_, v___x_2945_);
v_i_2930_ = v___x_2946_;
v_b_2932_ = v_a_2944_;
goto _start;
}
else
{
lean_dec_ref(v_todo_2928_);
return v___x_2943_;
}
}
else
{
lean_object* v___x_2948_; 
lean_dec_ref(v_todo_2928_);
v___x_2948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2948_, 0, v_b_2932_);
return v___x_2948_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg___boxed(lean_object* v_todo_2949_, lean_object* v_as_2950_, lean_object* v_i_2951_, lean_object* v_stop_2952_, lean_object* v_b_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_){
_start:
{
size_t v_i_boxed_2959_; size_t v_stop_boxed_2960_; lean_object* v_res_2961_; 
v_i_boxed_2959_ = lean_unbox_usize(v_i_2951_);
lean_dec(v_i_2951_);
v_stop_boxed_2960_ = lean_unbox_usize(v_stop_2952_);
lean_dec(v_stop_2952_);
v_res_2961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_2949_, v_as_2950_, v_i_boxed_2959_, v_stop_boxed_2960_, v_b_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_);
lean_dec(v___y_2957_);
lean_dec_ref(v___y_2956_);
lean_dec(v___y_2955_);
lean_dec_ref(v___y_2954_);
lean_dec_ref(v_as_2950_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg___boxed(lean_object* v_todo_2962_, lean_object* v_as_2963_, lean_object* v_i_2964_, lean_object* v_stop_2965_, lean_object* v_b_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_){
_start:
{
size_t v_i_boxed_2972_; size_t v_stop_boxed_2973_; lean_object* v_res_2974_; 
v_i_boxed_2972_ = lean_unbox_usize(v_i_2964_);
lean_dec(v_i_2964_);
v_stop_boxed_2973_ = lean_unbox_usize(v_stop_2965_);
lean_dec(v_stop_2965_);
v_res_2974_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_2962_, v_as_2963_, v_i_boxed_2972_, v_stop_boxed_2973_, v_b_2966_, v___y_2967_, v___y_2968_, v___y_2969_, v___y_2970_);
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec(v___y_2968_);
lean_dec_ref(v___y_2967_);
lean_dec_ref(v_as_2963_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg___boxed(lean_object* v_n_2975_, lean_object* v_todo_2976_, lean_object* v_as_2977_, lean_object* v_i_2978_, lean_object* v_stop_2979_, lean_object* v_b_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_){
_start:
{
size_t v_i_boxed_2986_; size_t v_stop_boxed_2987_; lean_object* v_res_2988_; 
v_i_boxed_2986_ = lean_unbox_usize(v_i_2978_);
lean_dec(v_i_2978_);
v_stop_boxed_2987_ = lean_unbox_usize(v_stop_2979_);
lean_dec(v_stop_2979_);
v_res_2988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_n_2975_, v_todo_2976_, v_as_2977_, v_i_boxed_2986_, v_stop_boxed_2987_, v_b_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_);
lean_dec(v___y_2984_);
lean_dec_ref(v___y_2983_);
lean_dec(v___y_2982_);
lean_dec_ref(v___y_2981_);
lean_dec_ref(v_as_2977_);
lean_dec(v_n_2975_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg___boxed(lean_object* v_n_2989_, lean_object* v_todo_2990_, lean_object* v_as_2991_, lean_object* v_i_2992_, lean_object* v_stop_2993_, lean_object* v_b_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_){
_start:
{
size_t v_i_boxed_3000_; size_t v_stop_boxed_3001_; lean_object* v_res_3002_; 
v_i_boxed_3000_ = lean_unbox_usize(v_i_2992_);
lean_dec(v_i_2992_);
v_stop_boxed_3001_ = lean_unbox_usize(v_stop_2993_);
lean_dec(v_stop_2993_);
v_res_3002_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_n_2989_, v_todo_2990_, v_as_2991_, v_i_boxed_3000_, v_stop_boxed_3001_, v_b_2994_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_);
lean_dec(v___y_2998_);
lean_dec_ref(v___y_2997_);
lean_dec(v___y_2996_);
lean_dec_ref(v___y_2995_);
lean_dec_ref(v_as_2991_);
lean_dec(v_n_2989_);
return v_res_3002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg___boxed(lean_object* v_skip_3003_, lean_object* v_todo_3004_, lean_object* v_c_3005_, lean_object* v_result_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_){
_start:
{
lean_object* v_res_3012_; 
v_res_3012_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_3003_, v_todo_3004_, v_c_3005_, v_result_3006_, v_a_3007_, v_a_3008_, v_a_3009_, v_a_3010_);
lean_dec(v_a_3010_);
lean_dec_ref(v_a_3009_);
lean_dec(v_a_3008_);
lean_dec_ref(v_a_3007_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(lean_object* v_00_u03b1_3013_, lean_object* v_skip_3014_, lean_object* v_todo_3015_, lean_object* v_c_3016_, lean_object* v_result_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_){
_start:
{
lean_object* v___x_3023_; 
v___x_3023_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v_skip_3014_, v_todo_3015_, v_c_3016_, v_result_3017_, v_a_3018_, v_a_3019_, v_a_3020_, v_a_3021_);
return v___x_3023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___boxed(lean_object* v_00_u03b1_3024_, lean_object* v_skip_3025_, lean_object* v_todo_3026_, lean_object* v_c_3027_, lean_object* v_result_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_){
_start:
{
lean_object* v_res_3034_; 
v_res_3034_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process(v_00_u03b1_3024_, v_skip_3025_, v_todo_3026_, v_c_3027_, v_result_3028_, v_a_3029_, v_a_3030_, v_a_3031_, v_a_3032_);
lean_dec(v_a_3032_);
lean_dec_ref(v_a_3031_);
lean_dec(v_a_3030_);
lean_dec_ref(v_a_3029_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(lean_object* v_00_u03b1_3035_, lean_object* v_todo_3036_, lean_object* v_as_3037_, size_t v_i_3038_, size_t v_stop_3039_, lean_object* v_b_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
lean_object* v___x_3046_; 
v___x_3046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___redArg(v_todo_3036_, v_as_3037_, v_i_3038_, v_stop_3039_, v_b_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_);
return v___x_3046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0___boxed(lean_object* v_00_u03b1_3047_, lean_object* v_todo_3048_, lean_object* v_as_3049_, lean_object* v_i_3050_, lean_object* v_stop_3051_, lean_object* v_b_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_){
_start:
{
size_t v_i_boxed_3058_; size_t v_stop_boxed_3059_; lean_object* v_res_3060_; 
v_i_boxed_3058_ = lean_unbox_usize(v_i_3050_);
lean_dec(v_i_3050_);
v_stop_boxed_3059_ = lean_unbox_usize(v_stop_3051_);
lean_dec(v_stop_3051_);
v_res_3060_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0(v_00_u03b1_3047_, v_todo_3048_, v_as_3049_, v_i_boxed_3058_, v_stop_boxed_3059_, v_b_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
lean_dec(v___y_3056_);
lean_dec_ref(v___y_3055_);
lean_dec(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec_ref(v_as_3049_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(lean_object* v_00_u03b1_3061_, lean_object* v_n_3062_, lean_object* v_todo_3063_, lean_object* v_as_3064_, size_t v_i_3065_, size_t v_stop_3066_, lean_object* v_b_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_){
_start:
{
lean_object* v___x_3073_; 
v___x_3073_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___redArg(v_n_3062_, v_todo_3063_, v_as_3064_, v_i_3065_, v_stop_3066_, v_b_3067_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_);
return v___x_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1___boxed(lean_object* v_00_u03b1_3074_, lean_object* v_n_3075_, lean_object* v_todo_3076_, lean_object* v_as_3077_, lean_object* v_i_3078_, lean_object* v_stop_3079_, lean_object* v_b_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_){
_start:
{
size_t v_i_boxed_3086_; size_t v_stop_boxed_3087_; lean_object* v_res_3088_; 
v_i_boxed_3086_ = lean_unbox_usize(v_i_3078_);
lean_dec(v_i_3078_);
v_stop_boxed_3087_ = lean_unbox_usize(v_stop_3079_);
lean_dec(v_stop_3079_);
v_res_3088_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1(v_00_u03b1_3074_, v_n_3075_, v_todo_3076_, v_as_3077_, v_i_boxed_3086_, v_stop_boxed_3087_, v_b_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_);
lean_dec(v___y_3084_);
lean_dec_ref(v___y_3083_);
lean_dec(v___y_3082_);
lean_dec_ref(v___y_3081_);
lean_dec_ref(v_as_3077_);
lean_dec(v_n_3075_);
return v_res_3088_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(lean_object* v_00_u03b1_3089_, lean_object* v_todo_3090_, lean_object* v_as_3091_, size_t v_i_3092_, size_t v_stop_3093_, lean_object* v_b_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___redArg(v_todo_3090_, v_as_3091_, v_i_3092_, v_stop_3093_, v_b_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3101_, lean_object* v_todo_3102_, lean_object* v_as_3103_, lean_object* v_i_3104_, lean_object* v_stop_3105_, lean_object* v_b_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_){
_start:
{
size_t v_i_boxed_3112_; size_t v_stop_boxed_3113_; lean_object* v_res_3114_; 
v_i_boxed_3112_ = lean_unbox_usize(v_i_3104_);
lean_dec(v_i_3104_);
v_stop_boxed_3113_ = lean_unbox_usize(v_stop_3105_);
lean_dec(v_stop_3105_);
v_res_3114_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__0_spec__0(v_00_u03b1_3101_, v_todo_3102_, v_as_3103_, v_i_boxed_3112_, v_stop_boxed_3113_, v_b_3106_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
lean_dec(v___y_3110_);
lean_dec_ref(v___y_3109_);
lean_dec(v___y_3108_);
lean_dec_ref(v___y_3107_);
lean_dec_ref(v_as_3103_);
return v_res_3114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(lean_object* v_00_u03b1_3115_, lean_object* v_n_3116_, lean_object* v_todo_3117_, lean_object* v_as_3118_, size_t v_i_3119_, size_t v_stop_3120_, lean_object* v_b_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_){
_start:
{
lean_object* v___x_3127_; 
v___x_3127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___redArg(v_n_3116_, v_todo_3117_, v_as_3118_, v_i_3119_, v_stop_3120_, v_b_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3128_, lean_object* v_n_3129_, lean_object* v_todo_3130_, lean_object* v_as_3131_, lean_object* v_i_3132_, lean_object* v_stop_3133_, lean_object* v_b_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_){
_start:
{
size_t v_i_boxed_3140_; size_t v_stop_boxed_3141_; lean_object* v_res_3142_; 
v_i_boxed_3140_ = lean_unbox_usize(v_i_3132_);
lean_dec(v_i_3132_);
v_stop_boxed_3141_ = lean_unbox_usize(v_stop_3133_);
lean_dec(v_stop_3133_);
v_res_3142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process_spec__1_spec__2(v_00_u03b1_3128_, v_n_3129_, v_todo_3130_, v_as_3131_, v_i_boxed_3140_, v_stop_boxed_3141_, v_b_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
lean_dec_ref(v_as_3131_);
lean_dec(v_n_3129_);
return v_res_3142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(lean_object* v_result_3143_, lean_object* v_k_3144_, lean_object* v_c_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_){
_start:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
v___x_3151_ = l_Lean_Meta_DiscrTree_Key_arity(v_k_3144_);
v___x_3152_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs___closed__0));
v___x_3153_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3151_, v___x_3152_, v_c_3145_, v_result_3143_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_);
return v___x_3153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0___boxed(lean_object* v_result_3154_, lean_object* v_k_3155_, lean_object* v_c_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__0(v_result_3154_, v_k_3155_, v_c_3156_, v___y_3157_, v___y_3158_, v___y_3159_, v___y_3160_);
lean_dec(v___y_3160_);
lean_dec_ref(v___y_3159_);
lean_dec(v___y_3158_);
lean_dec_ref(v___y_3157_);
lean_dec(v_k_3155_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3163_, lean_object* v_keys_3164_, lean_object* v_vals_3165_, lean_object* v_i_3166_, lean_object* v_acc_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_){
_start:
{
lean_object* v___x_3173_; uint8_t v___x_3174_; 
v___x_3173_ = lean_array_get_size(v_keys_3164_);
v___x_3174_ = lean_nat_dec_lt(v_i_3166_, v___x_3173_);
if (v___x_3174_ == 0)
{
lean_object* v___x_3175_; 
lean_dec(v_i_3166_);
lean_dec_ref(v_f_3163_);
v___x_3175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3175_, 0, v_acc_3167_);
return v___x_3175_;
}
else
{
lean_object* v_k_3176_; lean_object* v_v_3177_; lean_object* v___x_3178_; 
v_k_3176_ = lean_array_fget_borrowed(v_keys_3164_, v_i_3166_);
v_v_3177_ = lean_array_fget_borrowed(v_vals_3165_, v_i_3166_);
lean_inc_ref(v_f_3163_);
lean_inc(v___y_3171_);
lean_inc_ref(v___y_3170_);
lean_inc(v___y_3169_);
lean_inc_ref(v___y_3168_);
lean_inc(v_v_3177_);
lean_inc(v_k_3176_);
v___x_3178_ = lean_apply_8(v_f_3163_, v_acc_3167_, v_k_3176_, v_v_3177_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, lean_box(0));
if (lean_obj_tag(v___x_3178_) == 0)
{
lean_object* v_a_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v_a_3179_ = lean_ctor_get(v___x_3178_, 0);
lean_inc(v_a_3179_);
lean_dec_ref_known(v___x_3178_, 1);
v___x_3180_ = lean_unsigned_to_nat(1u);
v___x_3181_ = lean_nat_add(v_i_3166_, v___x_3180_);
lean_dec(v_i_3166_);
v_i_3166_ = v___x_3181_;
v_acc_3167_ = v_a_3179_;
goto _start;
}
else
{
lean_dec(v_i_3166_);
lean_dec_ref(v_f_3163_);
return v___x_3178_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3183_, lean_object* v_keys_3184_, lean_object* v_vals_3185_, lean_object* v_i_3186_, lean_object* v_acc_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_){
_start:
{
lean_object* v_res_3193_; 
v_res_3193_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_3183_, v_keys_3184_, v_vals_3185_, v_i_3186_, v_acc_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
lean_dec(v___y_3191_);
lean_dec_ref(v___y_3190_);
lean_dec(v___y_3189_);
lean_dec_ref(v___y_3188_);
lean_dec_ref(v_vals_3185_);
lean_dec_ref(v_keys_3184_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(lean_object* v_f_3194_, lean_object* v_as_3195_, size_t v_i_3196_, size_t v_stop_3197_, lean_object* v_b_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_){
_start:
{
lean_object* v_a_3205_; lean_object* v___y_3210_; uint8_t v___x_3212_; 
v___x_3212_ = lean_usize_dec_eq(v_i_3196_, v_stop_3197_);
if (v___x_3212_ == 0)
{
lean_object* v___x_3213_; 
v___x_3213_ = lean_array_uget_borrowed(v_as_3195_, v_i_3196_);
switch(lean_obj_tag(v___x_3213_))
{
case 0:
{
lean_object* v_key_3214_; lean_object* v_val_3215_; lean_object* v___x_3216_; 
v_key_3214_ = lean_ctor_get(v___x_3213_, 0);
v_val_3215_ = lean_ctor_get(v___x_3213_, 1);
lean_inc_ref(v_f_3194_);
lean_inc(v___y_3202_);
lean_inc_ref(v___y_3201_);
lean_inc(v___y_3200_);
lean_inc_ref(v___y_3199_);
lean_inc(v_val_3215_);
lean_inc(v_key_3214_);
v___x_3216_ = lean_apply_8(v_f_3194_, v_b_3198_, v_key_3214_, v_val_3215_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_, lean_box(0));
v___y_3210_ = v___x_3216_;
goto v___jp_3209_;
}
case 1:
{
lean_object* v_node_3217_; lean_object* v___x_3218_; 
v_node_3217_ = lean_ctor_get(v___x_3213_, 0);
lean_inc(v_node_3217_);
lean_inc_ref(v_f_3194_);
v___x_3218_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3194_, v_node_3217_, v_b_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_);
v___y_3210_ = v___x_3218_;
goto v___jp_3209_;
}
default: 
{
v_a_3205_ = v_b_3198_;
goto v___jp_3204_;
}
}
}
else
{
lean_object* v___x_3219_; 
lean_dec_ref(v_f_3194_);
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v_b_3198_);
return v___x_3219_;
}
v___jp_3204_:
{
size_t v___x_3206_; size_t v___x_3207_; 
v___x_3206_ = ((size_t)1ULL);
v___x_3207_ = lean_usize_add(v_i_3196_, v___x_3206_);
v_i_3196_ = v___x_3207_;
v_b_3198_ = v_a_3205_;
goto _start;
}
v___jp_3209_:
{
if (lean_obj_tag(v___y_3210_) == 0)
{
lean_object* v_a_3211_; 
v_a_3211_ = lean_ctor_get(v___y_3210_, 0);
lean_inc(v_a_3211_);
lean_dec_ref_known(v___y_3210_, 1);
v_a_3205_ = v_a_3211_;
goto v___jp_3204_;
}
else
{
lean_dec_ref(v_f_3194_);
return v___y_3210_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(lean_object* v_f_3220_, lean_object* v_x_3221_, lean_object* v_x_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_){
_start:
{
if (lean_obj_tag(v_x_3221_) == 0)
{
lean_object* v_es_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3241_; 
v_es_3228_ = lean_ctor_get(v_x_3221_, 0);
v_isSharedCheck_3241_ = !lean_is_exclusive(v_x_3221_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3230_ = v_x_3221_;
v_isShared_3231_ = v_isSharedCheck_3241_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_es_3228_);
lean_dec(v_x_3221_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3241_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; uint8_t v___x_3234_; 
v___x_3232_ = lean_unsigned_to_nat(0u);
v___x_3233_ = lean_array_get_size(v_es_3228_);
v___x_3234_ = lean_nat_dec_lt(v___x_3232_, v___x_3233_);
if (v___x_3234_ == 0)
{
lean_object* v___x_3236_; 
lean_dec_ref(v_es_3228_);
lean_dec_ref(v_f_3220_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set(v___x_3230_, 0, v_x_3222_);
v___x_3236_ = v___x_3230_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3237_; 
v_reuseFailAlloc_3237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3237_, 0, v_x_3222_);
v___x_3236_ = v_reuseFailAlloc_3237_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
return v___x_3236_;
}
}
else
{
size_t v___x_3238_; size_t v___x_3239_; lean_object* v___x_3240_; 
lean_del_object(v___x_3230_);
v___x_3238_ = ((size_t)0ULL);
v___x_3239_ = lean_usize_of_nat(v___x_3233_);
v___x_3240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_3220_, v_es_3228_, v___x_3238_, v___x_3239_, v_x_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
lean_dec_ref(v_es_3228_);
return v___x_3240_;
}
}
}
else
{
lean_object* v_ks_3242_; lean_object* v_vs_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; 
v_ks_3242_ = lean_ctor_get(v_x_3221_, 0);
lean_inc_ref(v_ks_3242_);
v_vs_3243_ = lean_ctor_get(v_x_3221_, 1);
lean_inc_ref(v_vs_3243_);
lean_dec_ref_known(v_x_3221_, 2);
v___x_3244_ = lean_unsigned_to_nat(0u);
v___x_3245_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_3220_, v_ks_3242_, v_vs_3243_, v___x_3244_, v_x_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
lean_dec_ref(v_vs_3243_);
lean_dec_ref(v_ks_3242_);
return v___x_3245_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg___boxed(lean_object* v_f_3246_, lean_object* v_x_3247_, lean_object* v_x_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_){
_start:
{
lean_object* v_res_3254_; 
v_res_3254_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3246_, v_x_3247_, v_x_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_);
lean_dec(v___y_3252_);
lean_dec_ref(v___y_3251_);
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_3255_, lean_object* v_as_3256_, lean_object* v_i_3257_, lean_object* v_stop_3258_, lean_object* v_b_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
size_t v_i_boxed_3265_; size_t v_stop_boxed_3266_; lean_object* v_res_3267_; 
v_i_boxed_3265_ = lean_unbox_usize(v_i_3257_);
lean_dec(v_i_3257_);
v_stop_boxed_3266_ = lean_unbox_usize(v_stop_3258_);
lean_dec(v_stop_3258_);
v_res_3267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_3255_, v_as_3256_, v_i_boxed_3265_, v_stop_boxed_3266_, v_b_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_);
lean_dec(v___y_3263_);
lean_dec_ref(v___y_3262_);
lean_dec(v___y_3261_);
lean_dec_ref(v___y_3260_);
lean_dec_ref(v_as_3256_);
return v_res_3267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(lean_object* v_e_3268_, uint8_t v___x_3269_, lean_object* v_d_3270_, lean_object* v___f_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
uint8_t v___x_3277_; lean_object* v___x_3278_; 
v___x_3277_ = 0;
v___x_3278_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getKeyArgs(v_e_3268_, v___x_3277_, v___x_3269_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_);
if (lean_obj_tag(v___x_3278_) == 0)
{
lean_object* v_a_3279_; lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3300_; 
v_a_3279_ = lean_ctor_get(v___x_3278_, 0);
v_isSharedCheck_3300_ = !lean_is_exclusive(v___x_3278_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3281_ = v___x_3278_;
v_isShared_3282_ = v_isSharedCheck_3300_;
goto v_resetjp_3280_;
}
else
{
lean_inc(v_a_3279_);
lean_dec(v___x_3278_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3300_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v_fst_3283_; lean_object* v_snd_3284_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; 
v_fst_3283_ = lean_ctor_get(v_a_3279_, 0);
lean_inc(v_fst_3283_);
v_snd_3284_ = lean_ctor_get(v_a_3279_, 1);
lean_inc(v_snd_3284_);
lean_dec(v_a_3279_);
if (lean_obj_tag(v_fst_3283_) == 0)
{
lean_object* v___x_3298_; lean_object* v___x_3299_; 
lean_dec(v_snd_3284_);
lean_del_object(v___x_3281_);
v___x_3298_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg___closed__0));
v___x_3299_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v___f_3271_, v_d_3270_, v___x_3298_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_);
return v___x_3299_;
}
else
{
lean_dec_ref(v___f_3271_);
v___y_3286_ = v___y_3272_;
v___y_3287_ = v___y_3273_;
v___y_3288_ = v___y_3274_;
v___y_3289_ = v___y_3275_;
goto v___jp_3285_;
}
v___jp_3285_:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3290_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult___redArg(v_d_3270_);
v___x_3291_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getStarResult_spec__0___redArg(v_d_3270_, v_fst_3283_);
lean_dec(v_fst_3283_);
lean_dec_ref(v_d_3270_);
if (lean_obj_tag(v___x_3291_) == 0)
{
lean_object* v___x_3293_; 
lean_dec(v_snd_3284_);
if (v_isShared_3282_ == 0)
{
lean_ctor_set(v___x_3281_, 0, v___x_3290_);
v___x_3293_ = v___x_3281_;
goto v_reusejp_3292_;
}
else
{
lean_object* v_reuseFailAlloc_3294_; 
v_reuseFailAlloc_3294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3294_, 0, v___x_3290_);
v___x_3293_ = v_reuseFailAlloc_3294_;
goto v_reusejp_3292_;
}
v_reusejp_3292_:
{
return v___x_3293_;
}
}
else
{
lean_object* v_val_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; 
lean_del_object(v___x_3281_);
v_val_3295_ = lean_ctor_get(v___x_3291_, 0);
lean_inc(v_val_3295_);
lean_dec_ref_known(v___x_3291_, 1);
v___x_3296_ = lean_unsigned_to_nat(0u);
v___x_3297_ = l___private_Lean_Meta_DiscrTree_Main_0__Lean_Meta_DiscrTree_getUnify_process___redArg(v___x_3296_, v_snd_3284_, v_val_3295_, v___x_3290_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_);
return v___x_3297_;
}
}
}
}
else
{
lean_object* v_a_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3308_; 
lean_dec_ref(v___f_3271_);
lean_dec_ref(v_d_3270_);
v_a_3301_ = lean_ctor_get(v___x_3278_, 0);
v_isSharedCheck_3308_ = !lean_is_exclusive(v___x_3278_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3303_ = v___x_3278_;
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_a_3301_);
lean_dec(v___x_3278_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1___boxed(lean_object* v_e_3309_, lean_object* v___x_3310_, lean_object* v_d_3311_, lean_object* v___f_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_){
_start:
{
uint8_t v___x_1561__boxed_3318_; lean_object* v_res_3319_; 
v___x_1561__boxed_3318_ = lean_unbox(v___x_3310_);
v_res_3319_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_3309_, v___x_1561__boxed_3318_, v_d_3311_, v___f_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_);
lean_dec(v___y_3316_);
lean_dec_ref(v___y_3315_);
lean_dec(v___y_3314_);
lean_dec_ref(v___y_3313_);
return v_res_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg(lean_object* v_d_3321_, lean_object* v_e_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_){
_start:
{
lean_object* v___y_3329_; lean_object* v___x_3346_; uint8_t v_transparency_3347_; lean_object* v___f_3348_; uint8_t v___x_3349_; uint8_t v___x_3350_; uint8_t v___x_3351_; 
v___x_3346_ = l_Lean_Meta_Context_config(v_a_3323_);
v_transparency_3347_ = lean_ctor_get_uint8(v___x_3346_, 9);
lean_dec_ref(v___x_3346_);
v___f_3348_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getUnify___redArg___closed__0));
v___x_3349_ = 1;
v___x_3350_ = 2;
v___x_3351_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3347_, v___x_3350_);
if (v___x_3351_ == 0)
{
lean_object* v_keyedConfig_3352_; uint8_t v_trackZetaDelta_3353_; lean_object* v_zetaDeltaSet_3354_; lean_object* v_lctx_3355_; lean_object* v_localInstances_3356_; lean_object* v_defEqCtx_x3f_3357_; lean_object* v_synthPendingDepth_3358_; lean_object* v_customCanUnfoldPredicate_x3f_3359_; uint8_t v_univApprox_3360_; uint8_t v_inTypeClassResolution_3361_; uint8_t v_cacheInferType_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v_keyedConfig_3352_ = lean_ctor_get(v_a_3323_, 0);
v_trackZetaDelta_3353_ = lean_ctor_get_uint8(v_a_3323_, sizeof(void*)*7);
v_zetaDeltaSet_3354_ = lean_ctor_get(v_a_3323_, 1);
v_lctx_3355_ = lean_ctor_get(v_a_3323_, 2);
v_localInstances_3356_ = lean_ctor_get(v_a_3323_, 3);
v_defEqCtx_x3f_3357_ = lean_ctor_get(v_a_3323_, 4);
v_synthPendingDepth_3358_ = lean_ctor_get(v_a_3323_, 5);
v_customCanUnfoldPredicate_x3f_3359_ = lean_ctor_get(v_a_3323_, 6);
v_univApprox_3360_ = lean_ctor_get_uint8(v_a_3323_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3361_ = lean_ctor_get_uint8(v_a_3323_, sizeof(void*)*7 + 2);
v_cacheInferType_3362_ = lean_ctor_get_uint8(v_a_3323_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3352_);
v___x_3363_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3350_, v_keyedConfig_3352_);
lean_inc(v_customCanUnfoldPredicate_x3f_3359_);
lean_inc(v_synthPendingDepth_3358_);
lean_inc(v_defEqCtx_x3f_3357_);
lean_inc_ref(v_localInstances_3356_);
lean_inc_ref(v_lctx_3355_);
lean_inc(v_zetaDeltaSet_3354_);
v___x_3364_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3364_, 0, v___x_3363_);
lean_ctor_set(v___x_3364_, 1, v_zetaDeltaSet_3354_);
lean_ctor_set(v___x_3364_, 2, v_lctx_3355_);
lean_ctor_set(v___x_3364_, 3, v_localInstances_3356_);
lean_ctor_set(v___x_3364_, 4, v_defEqCtx_x3f_3357_);
lean_ctor_set(v___x_3364_, 5, v_synthPendingDepth_3358_);
lean_ctor_set(v___x_3364_, 6, v_customCanUnfoldPredicate_x3f_3359_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7, v_trackZetaDelta_3353_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7 + 1, v_univApprox_3360_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3361_);
lean_ctor_set_uint8(v___x_3364_, sizeof(void*)*7 + 3, v_cacheInferType_3362_);
v___x_3365_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_3322_, v___x_3349_, v_d_3321_, v___f_3348_, v___x_3364_, v_a_3324_, v_a_3325_, v_a_3326_);
lean_dec_ref_known(v___x_3364_, 7);
v___y_3329_ = v___x_3365_;
goto v___jp_3328_;
}
else
{
lean_object* v___x_3366_; 
v___x_3366_ = l_Lean_Meta_DiscrTree_getUnify___redArg___lam__1(v_e_3322_, v___x_3349_, v_d_3321_, v___f_3348_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_);
v___y_3329_ = v___x_3366_;
goto v___jp_3328_;
}
v___jp_3328_:
{
if (lean_obj_tag(v___y_3329_) == 0)
{
lean_object* v_a_3330_; lean_object* v___x_3332_; uint8_t v_isShared_3333_; uint8_t v_isSharedCheck_3337_; 
v_a_3330_ = lean_ctor_get(v___y_3329_, 0);
v_isSharedCheck_3337_ = !lean_is_exclusive(v___y_3329_);
if (v_isSharedCheck_3337_ == 0)
{
v___x_3332_ = v___y_3329_;
v_isShared_3333_ = v_isSharedCheck_3337_;
goto v_resetjp_3331_;
}
else
{
lean_inc(v_a_3330_);
lean_dec(v___y_3329_);
v___x_3332_ = lean_box(0);
v_isShared_3333_ = v_isSharedCheck_3337_;
goto v_resetjp_3331_;
}
v_resetjp_3331_:
{
lean_object* v___x_3335_; 
if (v_isShared_3333_ == 0)
{
v___x_3335_ = v___x_3332_;
goto v_reusejp_3334_;
}
else
{
lean_object* v_reuseFailAlloc_3336_; 
v_reuseFailAlloc_3336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3336_, 0, v_a_3330_);
v___x_3335_ = v_reuseFailAlloc_3336_;
goto v_reusejp_3334_;
}
v_reusejp_3334_:
{
return v___x_3335_;
}
}
}
else
{
lean_object* v_a_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3345_; 
v_a_3338_ = lean_ctor_get(v___y_3329_, 0);
v_isSharedCheck_3345_ = !lean_is_exclusive(v___y_3329_);
if (v_isSharedCheck_3345_ == 0)
{
v___x_3340_ = v___y_3329_;
v_isShared_3341_ = v_isSharedCheck_3345_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_a_3338_);
lean_dec(v___y_3329_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3345_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v___x_3343_; 
if (v_isShared_3341_ == 0)
{
v___x_3343_ = v___x_3340_;
goto v_reusejp_3342_;
}
else
{
lean_object* v_reuseFailAlloc_3344_; 
v_reuseFailAlloc_3344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3344_, 0, v_a_3338_);
v___x_3343_ = v_reuseFailAlloc_3344_;
goto v_reusejp_3342_;
}
v_reusejp_3342_:
{
return v___x_3343_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___redArg___boxed(lean_object* v_d_3367_, lean_object* v_e_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_3367_, v_e_3368_, v_a_3369_, v_a_3370_, v_a_3371_, v_a_3372_);
lean_dec(v_a_3372_);
lean_dec_ref(v_a_3371_);
lean_dec(v_a_3370_);
lean_dec_ref(v_a_3369_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify(lean_object* v_00_u03b1_3375_, lean_object* v_d_3376_, lean_object* v_e_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_){
_start:
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Lean_Meta_DiscrTree_getUnify___redArg(v_d_3376_, v_e_3377_, v_a_3378_, v_a_3379_, v_a_3380_, v_a_3381_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getUnify___boxed(lean_object* v_00_u03b1_3384_, lean_object* v_d_3385_, lean_object* v_e_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_){
_start:
{
lean_object* v_res_3392_; 
v_res_3392_ = l_Lean_Meta_DiscrTree_getUnify(v_00_u03b1_3384_, v_d_3385_, v_e_3386_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_);
lean_dec(v_a_3390_);
lean_dec_ref(v_a_3389_);
lean_dec(v_a_3388_);
lean_dec_ref(v_a_3387_);
return v_res_3392_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(lean_object* v_map_3393_, lean_object* v_f_3394_, lean_object* v_init_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_){
_start:
{
lean_object* v___x_3401_; 
v___x_3401_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3394_, v_map_3393_, v_init_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_);
return v___x_3401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg___boxed(lean_object* v_map_3402_, lean_object* v_f_3403_, lean_object* v_init_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_){
_start:
{
lean_object* v_res_3410_; 
v_res_3410_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___redArg(v_map_3402_, v_f_3403_, v_init_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
lean_dec(v___y_3408_);
lean_dec_ref(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec_ref(v___y_3405_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(lean_object* v_00_u03c3_3411_, lean_object* v_00_u03b2_3412_, lean_object* v_map_3413_, lean_object* v_f_3414_, lean_object* v_init_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_){
_start:
{
lean_object* v___x_3421_; 
v___x_3421_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3414_, v_map_3413_, v_init_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
return v___x_3421_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0___boxed(lean_object* v_00_u03c3_3422_, lean_object* v_00_u03b2_3423_, lean_object* v_map_3424_, lean_object* v_f_3425_, lean_object* v_init_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_){
_start:
{
lean_object* v_res_3432_; 
v_res_3432_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0(v_00_u03c3_3422_, v_00_u03b2_3423_, v_map_3424_, v_f_3425_, v_init_3426_, v___y_3427_, v___y_3428_, v___y_3429_, v___y_3430_);
lean_dec(v___y_3430_);
lean_dec_ref(v___y_3429_);
lean_dec(v___y_3428_);
lean_dec_ref(v___y_3427_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(lean_object* v_00_u03c3_3433_, lean_object* v_00_u03b1_3434_, lean_object* v_00_u03b2_3435_, lean_object* v_f_3436_, lean_object* v_x_3437_, lean_object* v_x_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_){
_start:
{
lean_object* v___x_3444_; 
v___x_3444_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___redArg(v_f_3436_, v_x_3437_, v_x_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_);
return v___x_3444_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0___boxed(lean_object* v_00_u03c3_3445_, lean_object* v_00_u03b1_3446_, lean_object* v_00_u03b2_3447_, lean_object* v_f_3448_, lean_object* v_x_3449_, lean_object* v_x_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_){
_start:
{
lean_object* v_res_3456_; 
v_res_3456_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0(v_00_u03c3_3445_, v_00_u03b1_3446_, v_00_u03b2_3447_, v_f_3448_, v_x_3449_, v_x_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_);
lean_dec(v___y_3454_);
lean_dec_ref(v___y_3453_);
lean_dec(v___y_3452_);
lean_dec_ref(v___y_3451_);
return v_res_3456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3457_, lean_object* v_00_u03b2_3458_, lean_object* v_00_u03c3_3459_, lean_object* v_f_3460_, lean_object* v_as_3461_, size_t v_i_3462_, size_t v_stop_3463_, lean_object* v_b_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_){
_start:
{
lean_object* v___x_3470_; 
v___x_3470_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___redArg(v_f_3460_, v_as_3461_, v_i_3462_, v_stop_3463_, v_b_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_);
return v___x_3470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3471_, lean_object* v_00_u03b2_3472_, lean_object* v_00_u03c3_3473_, lean_object* v_f_3474_, lean_object* v_as_3475_, lean_object* v_i_3476_, lean_object* v_stop_3477_, lean_object* v_b_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
size_t v_i_boxed_3484_; size_t v_stop_boxed_3485_; lean_object* v_res_3486_; 
v_i_boxed_3484_ = lean_unbox_usize(v_i_3476_);
lean_dec(v_i_3476_);
v_stop_boxed_3485_ = lean_unbox_usize(v_stop_3477_);
lean_dec(v_stop_3477_);
v_res_3486_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__1(v_00_u03b1_3471_, v_00_u03b2_3472_, v_00_u03c3_3473_, v_f_3474_, v_as_3475_, v_i_boxed_3484_, v_stop_boxed_3485_, v_b_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
lean_dec_ref(v_as_3475_);
return v_res_3486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(lean_object* v_00_u03c3_3487_, lean_object* v_00_u03b1_3488_, lean_object* v_00_u03b2_3489_, lean_object* v_f_3490_, lean_object* v_keys_3491_, lean_object* v_vals_3492_, lean_object* v_heq_3493_, lean_object* v_i_3494_, lean_object* v_acc_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_){
_start:
{
lean_object* v___x_3501_; 
v___x_3501_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___redArg(v_f_3490_, v_keys_3491_, v_vals_3492_, v_i_3494_, v_acc_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_);
return v___x_3501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03c3_3502_, lean_object* v_00_u03b1_3503_, lean_object* v_00_u03b2_3504_, lean_object* v_f_3505_, lean_object* v_keys_3506_, lean_object* v_vals_3507_, lean_object* v_heq_3508_, lean_object* v_i_3509_, lean_object* v_acc_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_){
_start:
{
lean_object* v_res_3516_; 
v_res_3516_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_Meta_DiscrTree_getUnify_spec__0_spec__0_spec__2(v_00_u03c3_3502_, v_00_u03b1_3503_, v_00_u03b2_3504_, v_f_3505_, v_keys_3506_, v_vals_3507_, v_heq_3508_, v_i_3509_, v_acc_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_);
lean_dec(v___y_3514_);
lean_dec_ref(v___y_3513_);
lean_dec(v___y_3512_);
lean_dec_ref(v___y_3511_);
lean_dec_ref(v_vals_3507_);
lean_dec_ref(v_keys_3506_);
return v_res_3516_;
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
