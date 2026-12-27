// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.EPR.Basic
// Imports: public import Lean.Meta.Sym.SymM public import Lean.Meta.Tactic.BVDecide.Normalize.Hyp import Std.Tactic.BVDecide.EPR.BitVec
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint64_t l_Lean_Expr_hash(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedHyp_default;
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getForallBodyMaxDepth(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "idx"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__7;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__9;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__10;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_card(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_card___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_cardExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_cardExpr___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding_default;
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding;
LEAN_EXPORT uint64_t l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqPredEncoding(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqPredEncoding___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo_default = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedFunInfo_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "<SymM default value>"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default;
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_Segment_liftMem(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_appToBv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_appToSort(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ult"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__3_value),LEAN_SCALAR_PTR_LITERAL(111, 62, 117, 244, 108, 14, 8, 240)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__6_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__11 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__11_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__11_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__14_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkInImage(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Membership"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mem"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 217, 109, 94, 255, 55, 82, 109)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__3_value),LEAN_SCALAR_PTR_LITERAL(224, 90, 126, 237, 128, 148, 153, 69)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instMembership"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__5_value),LEAN_SCALAR_PTR_LITERAL(5, 141, 99, 164, 234, 222, 133, 145)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "EPR"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ult_of_inImage"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__3_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value_aux_4),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__4_value),LEAN_SCALAR_PTR_LITERAL(122, 239, 10, 121, 195, 166, 237, 146)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Tactic.BVDecide.EPR.Basic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Lean.Meta.Tactic.BVDecide.EPR.BvSortInfo.mkMemProof"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = " is not in a segment of the EPR sort "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "inImage_toBvAux"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__3_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value_aux_4),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 172, 251, 157, 167, 211, 91, 98)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "toSortAux_toBvAux_eq_of_mem"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__3_value),LEAN_SCALAR_PTR_LITERAL(194, 239, 89, 128, 83, 215, 9, 208)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 219, 99, 232, 185, 85, 134, 115)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value_aux_4),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 184, 17, 111, 120, 167, 108, 15)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "Lean.Meta.Tactic.BVDecide.EPR.BvQuantifiedFact.instantiateBody"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "assertion violation: !body.hasLooseBVars\n  "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem;
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId_default(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_unsigned_to_nat(0u);
return v___x_1_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_unsigned_to_nat(0u);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr_spec__0(lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_nat_to_int(v_a_3_);
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_unsigned_to_nat(7u);
v___x_19_ = lean_nat_to_int(v___x_18_);
return v___x_19_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__0));
v___x_22_ = lean_string_length(v___x_21_);
return v___x_22_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_23_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__9, &l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__9);
v___x_24_ = lean_nat_to_int(v___x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg(lean_object* v_x_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_30_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__6));
v___x_31_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__7, &l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__7);
v___x_32_ = l_Nat_reprFast(v_x_29_);
v___x_33_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
v___x_34_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_34_, 0, v___x_31_);
lean_ctor_set(v___x_34_, 1, v___x_33_);
v___x_35_ = 0;
v___x_36_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_36_, 0, v___x_34_);
lean_ctor_set_uint8(v___x_36_, sizeof(void*)*1, v___x_35_);
v___x_37_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_37_, 0, v___x_30_);
lean_ctor_set(v___x_37_, 1, v___x_36_);
v___x_38_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__10);
v___x_39_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__11));
v___x_40_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_40_, 0, v___x_39_);
lean_ctor_set(v___x_40_, 1, v___x_37_);
v___x_41_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___closed__12));
v___x_42_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_40_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
v___x_43_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_38_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
v___x_44_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_44_, 0, v___x_43_);
lean_ctor_set_uint8(v___x_44_, sizeof(void*)*1, v___x_35_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg___boxed(lean_object* v_x_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg(v_x_45_);
lean_dec(v_x_45_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr(lean_object* v_x_47_, lean_object* v_prec_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___redArg(v_x_47_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr___boxed(lean_object* v_x_50_, lean_object* v_prec_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Lean_Meta_Tactic_BVDecide_EPR_instReprSortId_repr(v_x_50_, v_prec_51_);
lean_dec(v_prec_51_);
lean_dec(v_x_50_);
return v_res_52_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(lean_object* v_t_55_){
_start:
{
uint64_t v___x_56_; 
v___x_56_ = lean_uint64_of_nat(v_t_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash___boxed(lean_object* v_t_57_){
_start:
{
uint64_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = l_Lean_Meta_Tactic_BVDecide_EPR_instHashableSortId_hash(v_t_57_);
lean_dec(v_t_57_);
v_r_59_ = lean_box_uint64(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId_decEq(lean_object* v_x_62_, lean_object* v_x_63_){
_start:
{
uint8_t v___x_64_; 
v___x_64_ = lean_nat_dec_eq(v_x_62_, v_x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId_decEq___boxed(lean_object* v_x_65_, lean_object* v_x_66_){
_start:
{
uint8_t v_res_67_; lean_object* v_r_68_; 
v_res_67_ = l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId_decEq(v_x_65_, v_x_66_);
lean_dec(v_x_66_);
lean_dec(v_x_65_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId(lean_object* v_x_69_, lean_object* v_x_70_){
_start:
{
uint8_t v___x_71_; 
v___x_71_ = lean_nat_dec_eq(v_x_69_, v_x_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId___boxed(lean_object* v_x_72_, lean_object* v_x_73_){
_start:
{
uint8_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqSortId(v_x_72_, v_x_73_);
lean_dec(v_x_73_);
lean_dec(v_x_72_);
v_r_75_ = lean_box(v_res_74_);
return v_r_75_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2(void){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_79_ = lean_box(0);
v___x_80_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__1));
v___x_81_ = l_Lean_Expr_const___override(v___x_80_, v___x_79_);
return v___x_81_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__4(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_84_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__3));
v___x_85_ = lean_box(0);
v___x_86_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_87_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_87_, 0, v___x_86_);
lean_ctor_set(v___x_87_, 1, v___x_85_);
lean_ctor_set(v___x_87_, 2, v___x_84_);
return v___x_87_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default(void){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__4, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__4);
return v___x_88_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo(void){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default;
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_card(lean_object* v_info_90_){
_start:
{
lean_object* v_elements_91_; lean_object* v___x_92_; 
v_elements_91_ = lean_ctor_get(v_info_90_, 2);
v___x_92_ = lean_array_get_size(v_elements_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_card___boxed(lean_object* v_info_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_card(v_info_93_);
lean_dec_ref(v_info_93_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_cardExpr(lean_object* v_info_95_){
_start:
{
lean_object* v_elements_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_elements_96_ = lean_ctor_get(v_info_95_, 2);
v___x_97_ = lean_array_get_size(v_elements_96_);
v___x_98_ = l_Lean_mkNatLit(v___x_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_cardExpr___boxed(lean_object* v_info_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_cardExpr(v_info_99_);
lean_dec_ref(v_info_99_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_default(lean_object* v_info_101_){
_start:
{
lean_object* v_elements_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_elements_102_ = lean_ctor_get(v_info_101_, 2);
v___x_103_ = l_Lean_instInhabitedExpr;
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = lean_array_get_borrowed(v___x_103_, v_elements_102_, v___x_104_);
lean_inc(v___x_105_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_default___boxed(lean_object* v_info_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_Meta_Tactic_BVDecide_EPR_SortInfo_default(v_info_106_);
lean_dec_ref(v_info_106_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorIdx___impl(uint8_t v_x_108_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_box(v_x_108_);
v___x_110_ = lean_obj_tag_nat(v___x_109_);
lean_dec(v___x_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorIdx___impl___boxed(lean_object* v_x_111_){
_start:
{
uint8_t v_x_4__boxed_112_; lean_object* v_res_113_; 
v_x_4__boxed_112_ = lean_unbox(v_x_111_);
v_res_113_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorIdx___impl(v_x_4__boxed_112_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___redArg(lean_object* v_k_114_){
_start:
{
lean_inc(v_k_114_);
return v_k_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___redArg___boxed(lean_object* v_k_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___redArg(v_k_115_);
lean_dec(v_k_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim(lean_object* v_motive_117_, lean_object* v_ctorIdx_118_, uint8_t v_t_119_, lean_object* v_h_120_, lean_object* v_k_121_){
_start:
{
lean_inc(v_k_121_);
return v_k_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim___boxed(lean_object* v_motive_122_, lean_object* v_ctorIdx_123_, lean_object* v_t_124_, lean_object* v_h_125_, lean_object* v_k_126_){
_start:
{
uint8_t v_t_boxed_127_; lean_object* v_res_128_; 
v_t_boxed_127_ = lean_unbox(v_t_124_);
v_res_128_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ctorElim(v_motive_122_, v_ctorIdx_123_, v_t_boxed_127_, v_h_125_, v_k_126_);
lean_dec(v_k_126_);
lean_dec(v_ctorIdx_123_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___redArg(lean_object* v_prop_129_){
_start:
{
lean_inc(v_prop_129_);
return v_prop_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___redArg___boxed(lean_object* v_prop_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___redArg(v_prop_130_);
lean_dec(v_prop_130_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim(lean_object* v_motive_132_, uint8_t v_t_133_, lean_object* v_h_134_, lean_object* v_prop_135_){
_start:
{
lean_inc(v_prop_135_);
return v_prop_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim___boxed(lean_object* v_motive_136_, lean_object* v_t_137_, lean_object* v_h_138_, lean_object* v_prop_139_){
_start:
{
uint8_t v_t_boxed_140_; lean_object* v_res_141_; 
v_t_boxed_140_ = lean_unbox(v_t_137_);
v_res_141_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_prop_elim(v_motive_136_, v_t_boxed_140_, v_h_138_, v_prop_139_);
lean_dec(v_prop_139_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___redArg(lean_object* v_bool_142_){
_start:
{
lean_inc(v_bool_142_);
return v_bool_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___redArg___boxed(lean_object* v_bool_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___redArg(v_bool_143_);
lean_dec(v_bool_143_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim(lean_object* v_motive_145_, uint8_t v_t_146_, lean_object* v_h_147_, lean_object* v_bool_148_){
_start:
{
lean_inc(v_bool_148_);
return v_bool_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim___boxed(lean_object* v_motive_149_, lean_object* v_t_150_, lean_object* v_h_151_, lean_object* v_bool_152_){
_start:
{
uint8_t v_t_boxed_153_; lean_object* v_res_154_; 
v_t_boxed_153_ = lean_unbox(v_t_150_);
v_res_154_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_bool_elim(v_motive_149_, v_t_boxed_153_, v_h_151_, v_bool_152_);
lean_dec(v_bool_152_);
return v_res_154_;
}
}
static uint8_t _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding_default(void){
_start:
{
uint8_t v___x_155_; 
v___x_155_ = 0;
return v___x_155_;
}
}
static uint8_t _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding(void){
_start:
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash(uint8_t v_t_157_){
_start:
{
if (v_t_157_ == 0)
{
uint64_t v___x_158_; 
v___x_158_ = 0ULL;
return v___x_158_;
}
else
{
uint64_t v___x_159_; 
v___x_159_ = 1ULL;
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash___boxed(lean_object* v_t_160_){
_start:
{
uint8_t v_t_boxed_161_; uint64_t v_res_162_; lean_object* v_r_163_; 
v_t_boxed_161_ = lean_unbox(v_t_160_);
v_res_162_ = l_Lean_Meta_Tactic_BVDecide_EPR_instHashablePredEncoding_hash(v_t_boxed_161_);
v_r_163_ = lean_box_uint64(v_res_162_);
return v_r_163_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ofNat(lean_object* v_n_166_){
_start:
{
lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = lean_nat_dec_le(v_n_166_, v___x_167_);
if (v___x_168_ == 0)
{
uint8_t v___x_169_; 
v___x_169_ = 1;
return v___x_169_;
}
else
{
uint8_t v___x_170_; 
v___x_170_ = 0;
return v___x_170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ofNat___boxed(lean_object* v_n_171_){
_start:
{
uint8_t v_res_172_; lean_object* v_r_173_; 
v_res_172_ = l_Lean_Meta_Tactic_BVDecide_EPR_PredEncoding_ofNat(v_n_171_);
lean_dec(v_n_171_);
v_r_173_ = lean_box(v_res_172_);
return v_r_173_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqPredEncoding(uint8_t v_x_174_, uint8_t v_y_175_){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_176_ = lean_box(v_x_174_);
v___x_177_ = lean_obj_tag_nat(v___x_176_);
lean_dec(v___x_176_);
v___x_178_ = lean_box(v_y_175_);
v___x_179_ = lean_obj_tag_nat(v___x_178_);
lean_dec(v___x_178_);
v___x_180_ = lean_nat_dec_eq(v___x_177_, v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqPredEncoding___boxed(lean_object* v_x_181_, lean_object* v_y_182_){
_start:
{
uint8_t v_x_23__boxed_183_; uint8_t v_y_24__boxed_184_; uint8_t v_res_185_; lean_object* v_r_186_; 
v_x_23__boxed_183_ = lean_unbox(v_x_181_);
v_y_24__boxed_184_ = lean_unbox(v_y_182_);
v_res_185_ = l_Lean_Meta_Tactic_BVDecide_EPR_instDecidableEqPredEncoding(v_x_23__boxed_183_, v_y_24__boxed_184_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default___closed__0(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_199_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default___closed__0));
v___x_200_ = l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedHyp_default;
v___x_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v___x_199_);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default(void){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default___closed__0);
return v___x_202_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact(void){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default;
return v___x_203_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__0(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = lean_box(0);
v___x_205_ = lean_unsigned_to_nat(16u);
v___x_206_ = lean_mk_array(v___x_205_, v___x_204_);
return v___x_206_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__0);
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
lean_ctor_set(v___x_209_, 1, v___x_207_);
return v___x_209_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__3(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_212_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__2));
v___x_213_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1);
v___x_214_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
lean_ctor_set(v___x_214_, 2, v___x_213_);
lean_ctor_set(v___x_214_, 3, v___x_213_);
lean_ctor_set(v___x_214_, 4, v___x_212_);
lean_ctor_set(v___x_214_, 5, v___x_212_);
return v___x_214_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default(void){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__3, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__3);
return v___x_215_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem(void){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default;
return v___x_216_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_217_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_218_ = lean_unsigned_to_nat(0u);
v___x_219_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
lean_ctor_set(v___x_219_, 1, v___x_217_);
lean_ctor_set(v___x_219_, 2, v___x_217_);
lean_ctor_set(v___x_219_, 3, v___x_217_);
return v___x_219_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default(void){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default___closed__0);
return v___x_220_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm(void){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default;
return v___x_221_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default___closed__0(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_222_ = lean_unsigned_to_nat(0u);
v___x_223_ = lean_box(0);
v___x_224_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_225_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___x_223_);
lean_ctor_set(v___x_225_, 2, v___x_224_);
lean_ctor_set(v___x_225_, 3, v___x_222_);
lean_ctor_set(v___x_225_, 4, v___x_224_);
lean_ctor_set(v___x_225_, 5, v___x_224_);
lean_ctor_set(v___x_225_, 6, v___x_222_);
lean_ctor_set(v___x_225_, 7, v___x_224_);
lean_ctor_set(v___x_225_, 8, v___x_224_);
lean_ctor_set(v___x_225_, 9, v___x_224_);
lean_ctor_set(v___x_225_, 10, v___x_224_);
return v___x_225_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default(void){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default___closed__0);
return v___x_226_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse(void){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default;
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__0(lean_object* v_x_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__0___boxed(lean_object* v_x_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__0(v_x_230_);
lean_dec_ref(v_x_230_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__1(lean_object* v_x_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = lean_box(0);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__1___boxed(lean_object* v_x_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__1(v_x_234_);
lean_dec_ref(v_x_234_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(lean_object* v_msgData_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
lean_object* v___x_242_; lean_object* v_env_243_; uint8_t v___x_244_; lean_object* v_env_245_; lean_object* v___x_246_; lean_object* v_toCold_247_; lean_object* v_mctx_248_; lean_object* v_lctx_249_; lean_object* v_options_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_242_ = lean_st_ref_get(v___y_240_);
v_env_243_ = lean_ctor_get(v___x_242_, 0);
lean_inc_ref(v_env_243_);
lean_dec(v___x_242_);
v___x_244_ = 0;
v_env_245_ = l_Lean_Environment_setRecordingDeps(v_env_243_, v___x_244_);
v___x_246_ = lean_st_ref_get(v___y_238_);
v_toCold_247_ = lean_ctor_get(v___y_239_, 0);
v_mctx_248_ = lean_ctor_get(v___x_246_, 0);
lean_inc_ref(v_mctx_248_);
lean_dec(v___x_246_);
v_lctx_249_ = lean_ctor_get(v___y_237_, 2);
v_options_250_ = lean_ctor_get(v_toCold_247_, 2);
lean_inc_ref(v_options_250_);
lean_inc_ref(v_lctx_249_);
v___x_251_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_251_, 0, v_env_245_);
lean_ctor_set(v___x_251_, 1, v_mctx_248_);
lean_ctor_set(v___x_251_, 2, v_lctx_249_);
lean_ctor_set(v___x_251_, 3, v_options_250_);
v___x_252_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v_msgData_236_);
v___x_253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0___boxed(lean_object* v_msgData_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(v_msgData_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(lean_object* v_msg_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_ref_267_; lean_object* v___x_268_; lean_object* v_a_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_277_; 
v_ref_267_ = lean_ctor_get(v___y_264_, 2);
v___x_268_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(v_msg_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v_a_269_ = lean_ctor_get(v___x_268_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v___x_268_);
if (v_isSharedCheck_277_ == 0)
{
v___x_271_ = v___x_268_;
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_a_269_);
lean_dec(v___x_268_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_273_; lean_object* v___x_275_; 
lean_inc(v_ref_267_);
v___x_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_273_, 0, v_ref_267_);
lean_ctor_set(v___x_273_, 1, v_a_269_);
if (v_isShared_272_ == 0)
{
lean_ctor_set_tag(v___x_271_, 1);
lean_ctor_set(v___x_271_, 0, v___x_273_);
v___x_275_ = v___x_271_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_273_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg___boxed(lean_object* v_msg_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(v_msg_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
return v_res_284_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0));
v___x_287_ = l_Lean_stringToMessageData(v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2(lean_object* v_x_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1);
v___x_298_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(v___x_297_, v___y_292_, v___y_293_, v___y_294_, v___y_295_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___boxed(lean_object* v_x_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2(v_x_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec_ref(v_x_299_);
return v_res_308_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3(void){
_start:
{
lean_object* v___f_312_; lean_object* v___f_313_; lean_object* v___f_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___f_312_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__2));
v___f_313_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__1));
v___f_314_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__0));
v___x_315_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__3));
v___x_316_ = lean_unsigned_to_nat(0u);
v___x_317_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_318_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
lean_ctor_set(v___x_318_, 1, v___x_316_);
lean_ctor_set(v___x_318_, 2, v___x_317_);
lean_ctor_set(v___x_318_, 3, v___x_315_);
lean_ctor_set(v___x_318_, 4, v___f_314_);
lean_ctor_set(v___x_318_, 5, v___f_313_);
lean_ctor_set(v___x_318_, 6, v___f_312_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default(void){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0(lean_object* v_00_u03b1_320_, lean_object* v_msg_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(v_msg_321_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___boxed(lean_object* v_00_u03b1_330_, lean_object* v_msg_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0(v_00_u03b1_330_, v_msg_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
return v_res_339_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr(void){
_start:
{
lean_object* v___x_340_; 
v___x_340_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default;
return v___x_340_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0(void){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_341_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_342_ = lean_unsigned_to_nat(0u);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
lean_ctor_set(v___x_343_, 1, v___x_341_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0(lean_object* v_x_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___boxed(lean_object* v_x_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0(v_x_348_, v___y_349_, v___y_350_);
lean_dec_ref(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v_x_348_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1(lean_object* v_x_352_, lean_object* v___y_353_){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = lean_box(0);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1___boxed(lean_object* v_x_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1(v_x_355_, v___y_356_);
lean_dec_ref(v___y_356_);
lean_dec_ref(v_x_355_);
return v_res_357_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2(void){
_start:
{
lean_object* v___f_360_; lean_object* v___f_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___f_360_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__1));
v___f_361_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__0));
v___x_362_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_363_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default;
v___x_364_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
lean_ctor_set(v___x_364_, 1, v___x_362_);
lean_ctor_set(v___x_364_, 2, v___f_361_);
lean_ctor_set(v___x_364_, 3, v___f_360_);
return v___x_364_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default(void){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2);
return v___x_365_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment(void){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default;
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_Segment_liftMem(lean_object* v_segment_367_, lean_object* v_x_368_, lean_object* v_mem_369_){
_start:
{
lean_object* v_liftMemProof_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v_liftMemProof_370_ = lean_ctor_get(v_segment_367_, 1);
lean_inc_ref(v_liftMemProof_370_);
lean_dec_ref(v_segment_367_);
v___x_371_ = lean_unsigned_to_nat(2u);
v___x_372_ = lean_mk_empty_array_with_capacity(v___x_371_);
v___x_373_ = lean_array_push(v___x_372_, v_x_368_);
v___x_374_ = lean_array_push(v___x_373_, v_mem_369_);
v___x_375_ = l_Lean_Expr_beta(v_liftMemProof_370_, v___x_374_);
return v___x_375_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_378_ = lean_box(0);
v___x_379_ = lean_unsigned_to_nat(16u);
v___x_380_ = lean_mk_array(v___x_379_, v___x_378_);
return v___x_380_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_381_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1);
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
return v___x_383_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3(void){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_384_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2);
v___x_385_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__0));
v___x_386_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default;
v___x_387_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
lean_ctor_set(v___x_387_, 1, v___x_385_);
lean_ctor_set(v___x_387_, 2, v___x_384_);
return v___x_387_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default(void){
_start:
{
lean_object* v___x_388_; 
v___x_388_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3);
return v___x_388_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo(void){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
return v___x_389_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_393_ = lean_box(0);
v___x_394_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__1));
v___x_395_ = l_Lean_mkConst(v___x_394_, v___x_393_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType(lean_object* v_info_396_){
_start:
{
lean_object* v_width_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v_width_397_ = lean_ctor_get(v_info_396_, 3);
lean_inc(v_width_397_);
lean_dec_ref(v_info_396_);
v___x_398_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2);
v___x_399_ = l_Lean_mkNatLit(v_width_397_);
v___x_400_ = l_Lean_Expr_app___override(v___x_398_, v___x_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_appToBv(lean_object* v_info_401_, lean_object* v_e_402_){
_start:
{
lean_object* v_toBv_403_; lean_object* v___x_404_; 
v_toBv_403_ = lean_ctor_get(v_info_401_, 4);
lean_inc_ref(v_toBv_403_);
lean_dec_ref(v_info_401_);
v___x_404_ = l_Lean_Expr_app___override(v_toBv_403_, v_e_402_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_appToSort(lean_object* v_info_405_, lean_object* v_bv_406_){
_start:
{
lean_object* v_toSort_407_; lean_object* v___x_408_; 
v_toSort_407_ = lean_ctor_get(v_info_405_, 5);
lean_inc_ref(v_toSort_407_);
lean_dec_ref(v_info_405_);
v___x_408_ = l_Lean_Expr_app___override(v_toSort_407_, v_bv_406_);
return v___x_408_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_413_ = lean_box(0);
v___x_414_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1));
v___x_415_ = l_Lean_Expr_const___override(v___x_414_, v___x_413_);
return v___x_415_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_420_ = lean_box(0);
v___x_421_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4));
v___x_422_ = l_Lean_mkConst(v___x_421_, v___x_420_);
return v___x_422_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8(void){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = lean_unsigned_to_nat(1u);
v___x_427_ = l_Lean_Level_ofNat(v___x_426_);
return v___x_427_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_box(0);
v___x_429_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8);
v___x_430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
return v___x_430_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9);
v___x_432_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__7));
v___x_433_ = l_Lean_mkConst(v___x_432_, v___x_431_);
return v___x_433_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_437_ = lean_box(0);
v___x_438_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__12));
v___x_439_ = l_Lean_mkConst(v___x_438_, v___x_437_);
return v___x_439_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16(void){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_444_ = lean_box(0);
v___x_445_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15));
v___x_446_ = l_Lean_mkConst(v___x_445_, v___x_444_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard(lean_object* v_info_447_, lean_object* v_bv_448_){
_start:
{
lean_object* v_width_449_; lean_object* v_size_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v_size_455_; lean_object* v___x_456_; lean_object* v_ult_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v_width_449_ = lean_ctor_get(v_info_447_, 3);
lean_inc(v_width_449_);
v_size_450_ = lean_ctor_get(v_info_447_, 6);
lean_inc(v_size_450_);
lean_dec_ref(v_info_447_);
v___x_451_ = l_BitVec_ofNat(v_width_449_, v_size_450_);
lean_dec(v_size_450_);
v___x_452_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2);
v___x_453_ = l_Lean_mkNatLit(v_width_449_);
v___x_454_ = l_Lean_mkNatLit(v___x_451_);
lean_inc_ref(v___x_453_);
v_size_455_ = l_Lean_mkAppB(v___x_452_, v___x_453_, v___x_454_);
v___x_456_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5);
v_ult_457_ = l_Lean_mkApp3(v___x_456_, v___x_453_, v_bv_448_, v_size_455_);
v___x_458_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10);
v___x_459_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13);
v___x_460_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16);
v___x_461_ = l_Lean_mkApp3(v___x_458_, v___x_459_, v_ult_457_, v___x_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkInImage(lean_object* v_info_462_, lean_object* v_bv_463_){
_start:
{
lean_object* v_inImage_464_; lean_object* v___x_465_; 
v_inImage_464_ = lean_ctor_get(v_info_462_, 9);
lean_inc_ref(v_inImage_464_);
lean_dec_ref(v_info_462_);
v___x_465_ = l_Lean_Expr_app___override(v_inImage_464_, v_bv_463_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem(lean_object* v_level_478_, lean_object* v_type_479_, lean_object* v_list_480_, lean_object* v_e_481_){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v_listType_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_482_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__1));
v___x_483_ = lean_box(0);
lean_inc(v_level_478_);
v___x_484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_484_, 0, v_level_478_);
lean_ctor_set(v___x_484_, 1, v___x_483_);
lean_inc_ref_n(v___x_484_, 2);
v___x_485_ = l_Lean_mkConst(v___x_482_, v___x_484_);
lean_inc_ref_n(v_type_479_, 2);
v_listType_486_ = l_Lean_Expr_app___override(v___x_485_, v_type_479_);
v___x_487_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4));
v___x_488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_488_, 0, v_level_478_);
lean_ctor_set(v___x_488_, 1, v___x_484_);
v___x_489_ = l_Lean_mkConst(v___x_487_, v___x_488_);
v___x_490_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6));
v___x_491_ = l_Lean_mkConst(v___x_490_, v___x_484_);
v___x_492_ = l_Lean_Expr_app___override(v___x_491_, v_type_479_);
v___x_493_ = l_Lean_mkApp5(v___x_489_, v_type_479_, v_listType_486_, v___x_492_, v_list_480_, v_e_481_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof(lean_object* v_info_506_, lean_object* v_bv_507_, lean_object* v_imageProof_508_){
_start:
{
lean_object* v_type_509_; lean_object* v_level_510_; lean_object* v_width_511_; lean_object* v_size_512_; lean_object* v_elemList_513_; lean_object* v_elemListLt_514_; lean_object* v_elemListLength_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v_type_509_ = lean_ctor_get(v_info_506_, 0);
lean_inc_ref(v_type_509_);
v_level_510_ = lean_ctor_get(v_info_506_, 1);
lean_inc(v_level_510_);
v_width_511_ = lean_ctor_get(v_info_506_, 3);
lean_inc(v_width_511_);
v_size_512_ = lean_ctor_get(v_info_506_, 6);
lean_inc(v_size_512_);
v_elemList_513_ = lean_ctor_get(v_info_506_, 7);
lean_inc_ref(v_elemList_513_);
v_elemListLt_514_ = lean_ctor_get(v_info_506_, 8);
lean_inc_ref(v_elemListLt_514_);
v_elemListLength_515_ = lean_ctor_get(v_info_506_, 10);
lean_inc_ref(v_elemListLength_515_);
lean_dec_ref(v_info_506_);
v___x_516_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5));
v___x_517_ = lean_box(0);
v___x_518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_518_, 0, v_level_510_);
lean_ctor_set(v___x_518_, 1, v___x_517_);
v___x_519_ = l_Lean_mkConst(v___x_516_, v___x_518_);
v___x_520_ = l_Lean_mkNatLit(v_width_511_);
v___x_521_ = l_Lean_mkNatLit(v_size_512_);
v___x_522_ = l_Lean_mkApp8(v___x_519_, v_type_509_, v___x_520_, v_elemList_513_, v_elemListLt_514_, v___x_521_, v_elemListLength_515_, v_bv_507_, v_imageProof_508_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(lean_object* v_a_523_, lean_object* v_x_524_){
_start:
{
if (!lean_is_scalar(v_x_524_))
{
lean_object* v_key_526_; lean_object* v_value_527_; lean_object* v_tail_528_; uint8_t v___x_529_; 
v_key_526_ = lean_ctor_get(v_x_524_, 0);
v_value_527_ = lean_ctor_get(v_x_524_, 1);
v_tail_528_ = lean_ctor_get(v_x_524_, 2);
v___x_529_ = lean_expr_eqv(v_key_526_, v_a_523_);
if (v___x_529_ == 0)
{
v_x_524_ = v_tail_528_;
goto _start;
}
else
{
lean_object* v___x_531_; 
lean_inc(v_value_527_);
v___x_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_531_, 0, v_value_527_);
return v___x_531_;
}
}
else
{
lean_object* v___x_525_; 
v___x_525_ = lean_box(0);
return v___x_525_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_532_, lean_object* v_x_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(v_a_532_, v_x_533_);
lean_dec(v_x_533_);
lean_dec_ref(v_a_532_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(lean_object* v_m_535_, lean_object* v_a_536_){
_start:
{
lean_object* v_buckets_537_; lean_object* v___x_538_; uint64_t v___x_539_; uint64_t v___x_540_; uint64_t v___x_541_; uint64_t v_fold_542_; uint64_t v___x_543_; uint64_t v___x_544_; uint64_t v___x_545_; size_t v___x_546_; size_t v___x_547_; size_t v___x_548_; size_t v___x_549_; size_t v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
v_buckets_537_ = lean_ctor_get(v_m_535_, 1);
v___x_538_ = lean_array_get_size(v_buckets_537_);
v___x_539_ = l_Lean_Expr_hash(v_a_536_);
v___x_540_ = 32ULL;
v___x_541_ = lean_uint64_shift_right(v___x_539_, v___x_540_);
v_fold_542_ = lean_uint64_xor(v___x_539_, v___x_541_);
v___x_543_ = 16ULL;
v___x_544_ = lean_uint64_shift_right(v_fold_542_, v___x_543_);
v___x_545_ = lean_uint64_xor(v_fold_542_, v___x_544_);
v___x_546_ = lean_uint64_to_usize(v___x_545_);
v___x_547_ = lean_usize_of_nat(v___x_538_);
v___x_548_ = ((size_t)1ULL);
v___x_549_ = lean_usize_sub(v___x_547_, v___x_548_);
v___x_550_ = lean_usize_land(v___x_546_, v___x_549_);
v___x_551_ = lean_array_uget_borrowed(v_buckets_537_, v___x_550_);
v___x_552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(v_a_536_, v___x_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg___boxed(lean_object* v_m_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_m_553_, v_a_554_);
lean_dec_ref(v_a_554_);
lean_dec_ref(v_m_553_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(lean_object* v_info_556_, lean_object* v_e_557_){
_start:
{
lean_object* v_segments_558_; lean_object* v_segmentIdx_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_segments_558_ = lean_ctor_get(v_info_556_, 1);
v_segmentIdx_559_ = lean_ctor_get(v_info_556_, 2);
v___x_560_ = l_Lean_Expr_getAppFn(v_e_557_);
v___x_561_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_segmentIdx_559_, v___x_560_);
lean_dec_ref(v___x_560_);
if (!lean_is_scalar(v___x_561_))
{
lean_object* v_val_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_574_; 
v_val_563_ = lean_ctor_get(v___x_561_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_561_);
if (v_isSharedCheck_574_ == 0)
{
v___x_565_ = v___x_561_;
v_isShared_566_ = v_isSharedCheck_574_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_val_563_);
lean_dec(v___x_561_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_574_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_567_ = lean_array_get_size(v_segments_558_);
v___x_568_ = lean_nat_dec_lt(v_val_563_, v___x_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; 
lean_del_object(v___x_565_);
lean_dec(v_val_563_);
v___x_569_ = lean_box(0);
return v___x_569_;
}
else
{
lean_object* v___x_570_; lean_object* v___x_572_; 
v___x_570_ = lean_array_fget_borrowed(v_segments_558_, v_val_563_);
lean_dec(v_val_563_);
lean_inc(v___x_570_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 0, v___x_570_);
v___x_572_ = v___x_565_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_570_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
else
{
lean_object* v___x_562_; 
v___x_562_ = lean_box(0);
return v___x_562_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f___boxed(lean_object* v_info_575_, lean_object* v_e_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_575_, v_e_576_);
lean_dec_ref(v_e_576_);
lean_dec_ref(v_info_575_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0(lean_object* v_00_u03b2_578_, lean_object* v_m_579_, lean_object* v_a_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_m_579_, v_a_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___boxed(lean_object* v_00_u03b2_582_, lean_object* v_m_583_, lean_object* v_a_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0(v_00_u03b2_582_, v_m_583_, v_a_584_);
lean_dec_ref(v_a_584_);
lean_dec_ref(v_m_583_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0(lean_object* v_00_u03b2_586_, lean_object* v_a_587_, lean_object* v_x_588_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(v_a_587_, v_x_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_590_, lean_object* v_a_591_, lean_object* v_x_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0(v_00_u03b2_590_, v_a_591_, v_x_592_);
lean_dec(v_x_592_);
lean_dec_ref(v_a_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(lean_object* v_msg_594_){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = l_Lean_instInhabitedExpr;
v___x_596_ = lean_panic_fn_borrowed(v___x_595_, v_msg_594_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof(lean_object* v_info_600_, lean_object* v_e_601_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_600_, v_e_601_);
if (!lean_is_scalar(v___x_602_))
{
lean_object* v_val_616_; lean_object* v_toSegmentDescr_617_; lean_object* v_mkMem_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v_val_616_ = lean_ctor_get(v___x_602_, 0);
lean_inc(v_val_616_);
lean_dec_ref_known(v___x_602_, 1);
v_toSegmentDescr_617_ = lean_ctor_get(v_val_616_, 0);
v_mkMem_618_ = lean_ctor_get(v_toSegmentDescr_617_, 4);
lean_inc_ref(v_mkMem_618_);
lean_inc_ref(v_e_601_);
v___x_619_ = lean_apply_1(v_mkMem_618_, v_e_601_);
v___x_620_ = l_Lean_Meta_Tactic_BVDecide_EPR_Segment_liftMem(v_val_616_, v_e_601_, v___x_619_);
return v___x_620_;
}
else
{
lean_object* v_toBvUniverse_603_; lean_object* v_type_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v_toBvUniverse_603_ = lean_ctor_get(v_info_600_, 0);
v_type_604_ = lean_ctor_get(v_toBvUniverse_603_, 0);
v___x_605_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0));
v___x_606_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__1));
v___x_607_ = lean_unsigned_to_nat(363u);
v___x_608_ = lean_unsigned_to_nat(12u);
v___x_609_ = lean_expr_dbg_to_string(v_e_601_);
lean_dec_ref(v_e_601_);
v___x_610_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__2));
v___x_611_ = lean_string_append(v___x_609_, v___x_610_);
v___x_612_ = lean_expr_dbg_to_string(v_type_604_);
v___x_613_ = lean_string_append(v___x_611_, v___x_612_);
lean_dec_ref(v___x_612_);
v___x_614_ = l_mkPanicMessageWithDecl(v___x_605_, v___x_606_, v___x_607_, v___x_608_, v___x_613_);
lean_dec_ref(v___x_613_);
v___x_615_ = l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(v___x_614_);
return v___x_615_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___boxed(lean_object* v_info_621_, lean_object* v_e_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof(v_info_621_, v_e_622_);
lean_dec_ref(v_info_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f(lean_object* v_info_624_, lean_object* v_e_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_624_, v_e_625_);
if (!lean_is_scalar(v___x_626_))
{
lean_object* v_val_628_; lean_object* v_toSegmentDescr_629_; lean_object* v_liftIdxProof_630_; lean_object* v_mkIdx_x3f_631_; lean_object* v___x_632_; 
v_val_628_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v___x_626_, 1);
v_toSegmentDescr_629_ = lean_ctor_get(v_val_628_, 0);
lean_inc_ref(v_toSegmentDescr_629_);
v_liftIdxProof_630_ = lean_ctor_get(v_val_628_, 2);
lean_inc_ref(v_liftIdxProof_630_);
lean_dec(v_val_628_);
v_mkIdx_x3f_631_ = lean_ctor_get(v_toSegmentDescr_629_, 5);
lean_inc_ref(v_mkIdx_x3f_631_);
lean_dec_ref(v_toSegmentDescr_629_);
lean_inc_ref(v_e_625_);
v___x_632_ = lean_apply_1(v_mkIdx_x3f_631_, v_e_625_);
if (!lean_is_scalar(v___x_632_))
{
lean_object* v_val_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_643_; 
v_val_633_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_643_ == 0)
{
v___x_635_ = v___x_632_;
v_isShared_636_ = v_isSharedCheck_643_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_val_633_);
lean_dec(v___x_632_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_643_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v_fst_637_; lean_object* v_snd_638_; lean_object* v___x_639_; lean_object* v___x_641_; 
v_fst_637_ = lean_ctor_get(v_val_633_, 0);
lean_inc(v_fst_637_);
v_snd_638_ = lean_ctor_get(v_val_633_, 1);
lean_inc(v_snd_638_);
lean_dec(v_val_633_);
v___x_639_ = lean_apply_3(v_liftIdxProof_630_, v_fst_637_, v_e_625_, v_snd_638_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_639_);
v___x_641_ = v___x_635_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v___x_639_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
}
else
{
lean_dec_ref(v_liftIdxProof_630_);
lean_dec_ref(v_e_625_);
return v___x_632_;
}
}
else
{
lean_object* v___x_627_; 
lean_dec_ref(v_e_625_);
v___x_627_ = lean_box(0);
return v___x_627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f___boxed(lean_object* v_info_644_, lean_object* v_e_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f(v_info_644_, v_e_645_);
lean_dec_ref(v_info_644_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f(lean_object* v_info_647_, lean_object* v_encodeArg_648_, lean_object* v_e_649_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_647_, v_e_649_);
if (!lean_is_scalar(v___x_650_))
{
lean_object* v_val_652_; lean_object* v_encode_653_; lean_object* v___x_654_; 
v_val_652_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_val_652_);
lean_dec_ref_known(v___x_650_, 1);
v_encode_653_ = lean_ctor_get(v_val_652_, 3);
lean_inc_ref(v_encode_653_);
lean_dec(v_val_652_);
v___x_654_ = lean_apply_2(v_encode_653_, v_encodeArg_648_, v_e_649_);
return v___x_654_;
}
else
{
lean_object* v___x_651_; 
lean_dec_ref(v_e_649_);
lean_dec_ref(v_encodeArg_648_);
v___x_651_ = lean_box(0);
return v___x_651_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f___boxed(lean_object* v_info_655_, lean_object* v_encodeArg_656_, lean_object* v_e_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f(v_info_655_, v_encodeArg_656_, v_e_657_);
lean_dec_ref(v_info_655_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof(lean_object* v_info_667_, lean_object* v_e_668_, lean_object* v_memProof_669_){
_start:
{
lean_object* v_type_670_; lean_object* v_level_671_; lean_object* v_width_672_; lean_object* v_elemList_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v_type_670_ = lean_ctor_get(v_info_667_, 0);
lean_inc_ref(v_type_670_);
v_level_671_ = lean_ctor_get(v_info_667_, 1);
lean_inc(v_level_671_);
v_width_672_ = lean_ctor_get(v_info_667_, 3);
lean_inc(v_width_672_);
v_elemList_673_ = lean_ctor_get(v_info_667_, 7);
lean_inc_ref(v_elemList_673_);
lean_dec_ref(v_info_667_);
v___x_674_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1));
v___x_675_ = lean_box(0);
v___x_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_676_, 0, v_level_671_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
v___x_677_ = l_Lean_mkConst(v___x_674_, v___x_676_);
v___x_678_ = l_Lean_mkNatLit(v_width_672_);
v___x_679_ = l_Lean_mkApp5(v___x_677_, v_type_670_, v___x_678_, v_elemList_673_, v_e_668_, v_memProof_669_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof(lean_object* v_info_688_, lean_object* v_e_689_, lean_object* v_memProof_690_){
_start:
{
lean_object* v_type_691_; lean_object* v_level_692_; lean_object* v_default_693_; lean_object* v_width_694_; lean_object* v_elemList_695_; lean_object* v_elemListLt_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v_type_691_ = lean_ctor_get(v_info_688_, 0);
lean_inc_ref(v_type_691_);
v_level_692_ = lean_ctor_get(v_info_688_, 1);
lean_inc(v_level_692_);
v_default_693_ = lean_ctor_get(v_info_688_, 2);
lean_inc_ref(v_default_693_);
v_width_694_ = lean_ctor_get(v_info_688_, 3);
lean_inc(v_width_694_);
v_elemList_695_ = lean_ctor_get(v_info_688_, 7);
lean_inc_ref(v_elemList_695_);
v_elemListLt_696_ = lean_ctor_get(v_info_688_, 8);
lean_inc_ref(v_elemListLt_696_);
lean_dec_ref(v_info_688_);
v___x_697_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1));
v___x_698_ = lean_box(0);
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v_level_692_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
v___x_700_ = l_Lean_mkConst(v___x_697_, v___x_699_);
v___x_701_ = l_Lean_mkNatLit(v_width_694_);
v___x_702_ = l_Lean_mkApp7(v___x_700_, v_type_691_, v___x_701_, v_elemList_695_, v_elemListLt_696_, v_default_693_, v_e_689_, v_memProof_690_);
return v___x_702_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0(void){
_start:
{
lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_703_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_704_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
lean_ctor_set(v___x_704_, 1, v___x_703_);
lean_ctor_set(v___x_704_, 2, v___x_703_);
return v___x_704_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default(void){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0);
return v___x_705_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement(void){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default;
return v___x_706_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1(void){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_709_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2);
v___x_710_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__0));
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v___x_709_);
return v___x_711_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default(void){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1);
return v___x_712_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements(void){
_start:
{
lean_object* v___x_713_; 
v___x_713_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default;
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_714_, lean_object* v_x_715_){
_start:
{
if (!lean_is_scalar(v_x_715_))
{
lean_object* v_key_716_; lean_object* v_value_717_; lean_object* v_tail_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_741_; 
v_key_716_ = lean_ctor_get(v_x_715_, 0);
v_value_717_ = lean_ctor_get(v_x_715_, 1);
v_tail_718_ = lean_ctor_get(v_x_715_, 2);
v_isSharedCheck_741_ = !lean_is_exclusive(v_x_715_);
if (v_isSharedCheck_741_ == 0)
{
v___x_720_ = v_x_715_;
v_isShared_721_ = v_isSharedCheck_741_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_tail_718_);
lean_inc(v_value_717_);
lean_inc(v_key_716_);
lean_dec(v_x_715_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_741_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_722_; uint64_t v___x_723_; uint64_t v___x_724_; uint64_t v___x_725_; uint64_t v_fold_726_; uint64_t v___x_727_; uint64_t v___x_728_; uint64_t v___x_729_; size_t v___x_730_; size_t v___x_731_; size_t v___x_732_; size_t v___x_733_; size_t v___x_734_; lean_object* v___x_735_; lean_object* v___x_737_; 
v___x_722_ = lean_array_get_size(v_x_714_);
v___x_723_ = l_Lean_Expr_hash(v_key_716_);
v___x_724_ = 32ULL;
v___x_725_ = lean_uint64_shift_right(v___x_723_, v___x_724_);
v_fold_726_ = lean_uint64_xor(v___x_723_, v___x_725_);
v___x_727_ = 16ULL;
v___x_728_ = lean_uint64_shift_right(v_fold_726_, v___x_727_);
v___x_729_ = lean_uint64_xor(v_fold_726_, v___x_728_);
v___x_730_ = lean_uint64_to_usize(v___x_729_);
v___x_731_ = lean_usize_of_nat(v___x_722_);
v___x_732_ = ((size_t)1ULL);
v___x_733_ = lean_usize_sub(v___x_731_, v___x_732_);
v___x_734_ = lean_usize_land(v___x_730_, v___x_733_);
v___x_735_ = lean_array_uget_borrowed(v_x_714_, v___x_734_);
lean_inc(v___x_735_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 2, v___x_735_);
v___x_737_ = v___x_720_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_key_716_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_value_717_);
lean_ctor_set(v_reuseFailAlloc_740_, 2, v___x_735_);
v___x_737_ = v_reuseFailAlloc_740_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
lean_object* v___x_738_; 
v___x_738_ = lean_array_uset(v_x_714_, v___x_734_, v___x_737_);
v_x_714_ = v___x_738_;
v_x_715_ = v_tail_718_;
goto _start;
}
}
}
else
{
return v_x_714_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(lean_object* v_i_742_, lean_object* v_source_743_, lean_object* v_target_744_){
_start:
{
lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_745_ = lean_array_get_size(v_source_743_);
v___x_746_ = lean_nat_dec_lt(v_i_742_, v___x_745_);
if (v___x_746_ == 0)
{
lean_dec_ref(v_source_743_);
lean_dec(v_i_742_);
return v_target_744_;
}
else
{
lean_object* v_xs_747_; lean_object* v_es_748_; lean_object* v___x_749_; lean_object* v_source_750_; lean_object* v_target_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_xs_747_ = lean_ensure_exclusive_array(v_source_743_);
v_es_748_ = lean_array_fget_borrowed(v_xs_747_, v_i_742_);
v___x_749_ = lean_box(0);
v_source_750_ = lean_array_fset_exclusive_no_dec(v_xs_747_, v_i_742_, v___x_749_);
v_target_751_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(v_target_744_, v_es_748_);
v___x_752_ = lean_unsigned_to_nat(1u);
v___x_753_ = lean_nat_add(v_i_742_, v___x_752_);
lean_dec(v_i_742_);
v_i_742_ = v___x_753_;
v_source_743_ = v_source_750_;
v_target_744_ = v_target_751_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(lean_object* v_data_755_){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v_nbuckets_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_756_ = lean_array_get_size(v_data_755_);
v___x_757_ = lean_unsigned_to_nat(2u);
v_nbuckets_758_ = lean_nat_mul(v___x_756_, v___x_757_);
v___x_759_ = lean_unsigned_to_nat(0u);
v___x_760_ = lean_box(0);
v___x_761_ = lean_mk_array(v_nbuckets_758_, v___x_760_);
v___x_762_ = lean_array_propagate_mark(v_data_755_, v___x_761_);
v___x_763_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(v___x_759_, v_data_755_, v___x_762_);
return v___x_763_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(lean_object* v_a_764_, lean_object* v_x_765_){
_start:
{
if (!lean_is_scalar(v_x_765_))
{
lean_object* v_key_767_; lean_object* v_tail_768_; uint8_t v___x_769_; 
v_key_767_ = lean_ctor_get(v_x_765_, 0);
v_tail_768_ = lean_ctor_get(v_x_765_, 2);
v___x_769_ = lean_expr_eqv(v_key_767_, v_a_764_);
if (v___x_769_ == 0)
{
v_x_765_ = v_tail_768_;
goto _start;
}
else
{
return v___x_769_;
}
}
else
{
uint8_t v___x_766_; 
v___x_766_ = 0;
return v___x_766_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_771_, lean_object* v_x_772_){
_start:
{
uint8_t v_res_773_; lean_object* v_r_774_; 
v_res_773_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_771_, v_x_772_);
lean_dec(v_x_772_);
lean_dec_ref(v_a_771_);
v_r_774_ = lean_box(v_res_773_);
return v_r_774_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(lean_object* v_a_775_, lean_object* v_b_776_, lean_object* v_x_777_){
_start:
{
if (!lean_is_scalar(v_x_777_))
{
lean_object* v_key_778_; lean_object* v_value_779_; lean_object* v_tail_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_792_; 
v_key_778_ = lean_ctor_get(v_x_777_, 0);
v_value_779_ = lean_ctor_get(v_x_777_, 1);
v_tail_780_ = lean_ctor_get(v_x_777_, 2);
v_isSharedCheck_792_ = !lean_is_exclusive(v_x_777_);
if (v_isSharedCheck_792_ == 0)
{
v___x_782_ = v_x_777_;
v_isShared_783_ = v_isSharedCheck_792_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_tail_780_);
lean_inc(v_value_779_);
lean_inc(v_key_778_);
lean_dec(v_x_777_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_792_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
uint8_t v___x_784_; 
v___x_784_ = lean_expr_eqv(v_key_778_, v_a_775_);
if (v___x_784_ == 0)
{
lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_785_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(v_a_775_, v_b_776_, v_tail_780_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 2, v___x_785_);
v___x_787_ = v___x_782_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_key_778_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_value_779_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v___x_785_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
else
{
lean_object* v___x_790_; 
lean_dec(v_value_779_);
lean_dec(v_key_778_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 1, v_b_776_);
lean_ctor_set(v___x_782_, 0, v_a_775_);
v___x_790_ = v___x_782_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_a_775_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_b_776_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_tail_780_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
else
{
lean_dec(v_b_776_);
lean_dec_ref(v_a_775_);
return v_x_777_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(lean_object* v_m_793_, lean_object* v_a_794_, lean_object* v_b_795_){
_start:
{
lean_object* v_size_796_; lean_object* v_buckets_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_840_; 
v_size_796_ = lean_ctor_get(v_m_793_, 0);
v_buckets_797_ = lean_ctor_get(v_m_793_, 1);
v_isSharedCheck_840_ = !lean_is_exclusive(v_m_793_);
if (v_isSharedCheck_840_ == 0)
{
v___x_799_ = v_m_793_;
v_isShared_800_ = v_isSharedCheck_840_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_buckets_797_);
lean_inc(v_size_796_);
lean_dec(v_m_793_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_840_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_801_; uint64_t v___x_802_; uint64_t v___x_803_; uint64_t v___x_804_; uint64_t v_fold_805_; uint64_t v___x_806_; uint64_t v___x_807_; uint64_t v___x_808_; size_t v___x_809_; size_t v___x_810_; size_t v___x_811_; size_t v___x_812_; size_t v___x_813_; lean_object* v_bkt_814_; uint8_t v___x_815_; 
v___x_801_ = lean_array_get_size(v_buckets_797_);
v___x_802_ = l_Lean_Expr_hash(v_a_794_);
v___x_803_ = 32ULL;
v___x_804_ = lean_uint64_shift_right(v___x_802_, v___x_803_);
v_fold_805_ = lean_uint64_xor(v___x_802_, v___x_804_);
v___x_806_ = 16ULL;
v___x_807_ = lean_uint64_shift_right(v_fold_805_, v___x_806_);
v___x_808_ = lean_uint64_xor(v_fold_805_, v___x_807_);
v___x_809_ = lean_uint64_to_usize(v___x_808_);
v___x_810_ = lean_usize_of_nat(v___x_801_);
v___x_811_ = ((size_t)1ULL);
v___x_812_ = lean_usize_sub(v___x_810_, v___x_811_);
v___x_813_ = lean_usize_land(v___x_809_, v___x_812_);
v_bkt_814_ = lean_array_uget_borrowed(v_buckets_797_, v___x_813_);
v___x_815_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_794_, v_bkt_814_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v_size_x27_817_; lean_object* v___x_818_; lean_object* v_buckets_x27_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_816_ = lean_unsigned_to_nat(1u);
v_size_x27_817_ = lean_nat_add(v_size_796_, v___x_816_);
lean_dec(v_size_796_);
lean_inc(v_bkt_814_);
v___x_818_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_818_, 0, v_a_794_);
lean_ctor_set(v___x_818_, 1, v_b_795_);
lean_ctor_set(v___x_818_, 2, v_bkt_814_);
v_buckets_x27_819_ = lean_array_uset(v_buckets_797_, v___x_813_, v___x_818_);
v___x_820_ = lean_unsigned_to_nat(4u);
v___x_821_ = lean_nat_mul(v_size_x27_817_, v___x_820_);
v___x_822_ = lean_unsigned_to_nat(3u);
v___x_823_ = lean_nat_div(v___x_821_, v___x_822_);
lean_dec(v___x_821_);
v___x_824_ = lean_array_get_size(v_buckets_x27_819_);
v___x_825_ = lean_nat_dec_le(v___x_823_, v___x_824_);
lean_dec(v___x_823_);
if (v___x_825_ == 0)
{
lean_object* v_val_826_; lean_object* v___x_828_; 
v_val_826_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(v_buckets_x27_819_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v_val_826_);
lean_ctor_set(v___x_799_, 0, v_size_x27_817_);
v___x_828_ = v___x_799_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v_size_x27_817_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v_val_826_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
else
{
lean_object* v___x_831_; 
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v_buckets_x27_819_);
lean_ctor_set(v___x_799_, 0, v_size_x27_817_);
v___x_831_ = v___x_799_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_size_x27_817_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v_buckets_x27_819_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
}
else
{
lean_object* v___x_833_; lean_object* v_buckets_x27_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_838_; 
lean_inc(v_bkt_814_);
v___x_833_ = lean_box(0);
v_buckets_x27_834_ = lean_array_uset(v_buckets_797_, v___x_813_, v___x_833_);
v___x_835_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(v_a_794_, v_b_795_, v_bkt_814_);
v___x_836_ = lean_array_uset(v_buckets_x27_834_, v___x_813_, v___x_835_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v___x_836_);
v___x_838_ = v___x_799_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_size_796_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v___x_836_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(lean_object* v_m_841_, lean_object* v_a_842_){
_start:
{
lean_object* v_buckets_843_; lean_object* v___x_844_; uint64_t v___x_845_; uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v_fold_848_; uint64_t v___x_849_; uint64_t v___x_850_; uint64_t v___x_851_; size_t v___x_852_; size_t v___x_853_; size_t v___x_854_; size_t v___x_855_; size_t v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; 
v_buckets_843_ = lean_ctor_get(v_m_841_, 1);
v___x_844_ = lean_array_get_size(v_buckets_843_);
v___x_845_ = l_Lean_Expr_hash(v_a_842_);
v___x_846_ = 32ULL;
v___x_847_ = lean_uint64_shift_right(v___x_845_, v___x_846_);
v_fold_848_ = lean_uint64_xor(v___x_845_, v___x_847_);
v___x_849_ = 16ULL;
v___x_850_ = lean_uint64_shift_right(v_fold_848_, v___x_849_);
v___x_851_ = lean_uint64_xor(v_fold_848_, v___x_850_);
v___x_852_ = lean_uint64_to_usize(v___x_851_);
v___x_853_ = lean_usize_of_nat(v___x_844_);
v___x_854_ = ((size_t)1ULL);
v___x_855_ = lean_usize_sub(v___x_853_, v___x_854_);
v___x_856_ = lean_usize_land(v___x_852_, v___x_855_);
v___x_857_ = lean_array_uget_borrowed(v_buckets_843_, v___x_856_);
v___x_858_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_842_, v___x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg___boxed(lean_object* v_m_859_, lean_object* v_a_860_){
_start:
{
uint8_t v_res_861_; lean_object* v_r_862_; 
v_res_861_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_m_859_, v_a_860_);
lean_dec_ref(v_a_860_);
lean_dec_ref(v_m_859_);
v_r_862_ = lean_box(v_res_861_);
return v_r_862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert(lean_object* v_elems_863_, lean_object* v_elem_864_){
_start:
{
lean_object* v_elems_865_; lean_object* v_index_866_; lean_object* v_bv_867_; uint8_t v___x_868_; 
v_elems_865_ = lean_ctor_get(v_elems_863_, 0);
v_index_866_ = lean_ctor_get(v_elems_863_, 1);
v_bv_867_ = lean_ctor_get(v_elem_864_, 0);
lean_inc_ref(v_bv_867_);
v___x_868_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_index_866_, v_bv_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_878_; 
lean_inc_ref(v_index_866_);
lean_inc_ref(v_elems_865_);
v_isSharedCheck_878_ = !lean_is_exclusive(v_elems_863_);
if (v_isSharedCheck_878_ == 0)
{
lean_object* v_unused_879_; lean_object* v_unused_880_; 
v_unused_879_ = lean_ctor_get(v_elems_863_, 1);
lean_dec(v_unused_879_);
v_unused_880_ = lean_ctor_get(v_elems_863_, 0);
lean_dec(v_unused_880_);
v___x_870_ = v_elems_863_;
v_isShared_871_ = v_isSharedCheck_878_;
goto v_resetjp_869_;
}
else
{
lean_dec(v_elems_863_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_878_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_876_; 
lean_inc_ref(v_elems_865_);
v___x_872_ = lean_array_push(v_elems_865_, v_elem_864_);
v___x_873_ = lean_array_get_size(v_elems_865_);
lean_dec_ref(v_elems_865_);
v___x_874_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(v_index_866_, v_bv_867_, v___x_873_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 1, v___x_874_);
lean_ctor_set(v___x_870_, 0, v___x_872_);
v___x_876_ = v___x_870_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_874_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
}
else
{
lean_dec_ref(v_bv_867_);
lean_dec_ref(v_elem_864_);
return v_elems_863_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0(lean_object* v_00_u03b2_881_, lean_object* v_m_882_, lean_object* v_a_883_){
_start:
{
uint8_t v___x_884_; 
v___x_884_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_m_882_, v_a_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___boxed(lean_object* v_00_u03b2_885_, lean_object* v_m_886_, lean_object* v_a_887_){
_start:
{
uint8_t v_res_888_; lean_object* v_r_889_; 
v_res_888_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0(v_00_u03b2_885_, v_m_886_, v_a_887_);
lean_dec_ref(v_a_887_);
lean_dec_ref(v_m_886_);
v_r_889_ = lean_box(v_res_888_);
return v_r_889_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1(lean_object* v_00_u03b2_890_, lean_object* v_m_891_, lean_object* v_a_892_, lean_object* v_b_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(v_m_891_, v_a_892_, v_b_893_);
return v___x_894_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0(lean_object* v_00_u03b2_895_, lean_object* v_a_896_, lean_object* v_x_897_){
_start:
{
uint8_t v___x_898_; 
v___x_898_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_896_, v_x_897_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_899_, lean_object* v_a_900_, lean_object* v_x_901_){
_start:
{
uint8_t v_res_902_; lean_object* v_r_903_; 
v_res_902_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0(v_00_u03b2_899_, v_a_900_, v_x_901_);
lean_dec(v_x_901_);
lean_dec_ref(v_a_900_);
v_r_903_ = lean_box(v_res_902_);
return v_r_903_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2(lean_object* v_00_u03b2_904_, lean_object* v_data_905_){
_start:
{
lean_object* v___x_906_; 
v___x_906_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(v_data_905_);
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3(lean_object* v_00_u03b2_907_, lean_object* v_a_908_, lean_object* v_b_909_, lean_object* v_x_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(v_a_908_, v_b_909_, v_x_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_912_, lean_object* v_i_913_, lean_object* v_source_914_, lean_object* v_target_915_){
_start:
{
lean_object* v___x_916_; 
v___x_916_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(v_i_913_, v_source_914_, v_target_915_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_917_, lean_object* v_x_918_, lean_object* v_x_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(v_x_918_, v_x_919_);
return v___x_920_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains(lean_object* v_elems_921_, lean_object* v_elem_922_){
_start:
{
lean_object* v_index_923_; lean_object* v_bv_924_; uint8_t v___x_925_; 
v_index_923_ = lean_ctor_get(v_elems_921_, 1);
v_bv_924_ = lean_ctor_get(v_elem_922_, 0);
v___x_925_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_index_923_, v_bv_924_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains___boxed(lean_object* v_elems_926_, lean_object* v_elem_927_){
_start:
{
uint8_t v_res_928_; lean_object* v_r_929_; 
v_res_928_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains(v_elems_926_, v_elem_927_);
lean_dec_ref(v_elem_927_);
lean_dec_ref(v_elems_926_);
v_r_929_ = lean_box(v_res_928_);
return v_r_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(lean_object* v_elems_930_, lean_object* v_bv_931_){
_start:
{
lean_object* v_elems_932_; lean_object* v_index_933_; lean_object* v___x_934_; 
v_elems_932_ = lean_ctor_get(v_elems_930_, 0);
v_index_933_ = lean_ctor_get(v_elems_930_, 1);
v___x_934_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_index_933_, v_bv_931_);
if (!lean_is_scalar(v___x_934_))
{
lean_object* v_val_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_945_; 
v_val_936_ = lean_ctor_get(v___x_934_, 0);
v_isSharedCheck_945_ = !lean_is_exclusive(v___x_934_);
if (v_isSharedCheck_945_ == 0)
{
v___x_938_ = v___x_934_;
v_isShared_939_ = v_isSharedCheck_945_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_val_936_);
lean_dec(v___x_934_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_945_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_943_; 
v___x_940_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default;
v___x_941_ = lean_array_get_borrowed(v___x_940_, v_elems_932_, v_val_936_);
lean_dec(v_val_936_);
lean_inc(v___x_941_);
if (v_isShared_939_ == 0)
{
lean_ctor_set(v___x_938_, 0, v___x_941_);
v___x_943_ = v___x_938_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v___x_941_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
}
else
{
lean_object* v___x_935_; 
v___x_935_ = lean_box(0);
return v___x_935_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f___boxed(lean_object* v_elems_946_, lean_object* v_bv_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(v_elems_946_, v_bv_947_);
lean_dec_ref(v_bv_947_);
lean_dec_ref(v_elems_946_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(lean_object* v_a_949_, lean_object* v_x_950_){
_start:
{
if (!lean_is_scalar(v_x_950_))
{
lean_object* v_key_952_; lean_object* v_value_953_; lean_object* v_tail_954_; uint8_t v___x_955_; 
v_key_952_ = lean_ctor_get(v_x_950_, 0);
v_value_953_ = lean_ctor_get(v_x_950_, 1);
v_tail_954_ = lean_ctor_get(v_x_950_, 2);
v___x_955_ = lean_nat_dec_eq(v_key_952_, v_a_949_);
if (v___x_955_ == 0)
{
v_x_950_ = v_tail_954_;
goto _start;
}
else
{
lean_object* v___x_957_; 
lean_inc(v_value_953_);
v___x_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_957_, 0, v_value_953_);
return v___x_957_;
}
}
else
{
lean_object* v___x_951_; 
v___x_951_ = lean_box(0);
return v___x_951_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg___boxed(lean_object* v_a_958_, lean_object* v_x_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(v_a_958_, v_x_959_);
lean_dec(v_x_959_);
lean_dec(v_a_958_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(lean_object* v_m_961_, lean_object* v_a_962_){
_start:
{
lean_object* v_buckets_963_; lean_object* v___x_964_; uint64_t v___x_965_; uint64_t v___x_966_; uint64_t v___x_967_; uint64_t v_fold_968_; uint64_t v___x_969_; uint64_t v___x_970_; uint64_t v___x_971_; size_t v___x_972_; size_t v___x_973_; size_t v___x_974_; size_t v___x_975_; size_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v_buckets_963_ = lean_ctor_get(v_m_961_, 1);
v___x_964_ = lean_array_get_size(v_buckets_963_);
v___x_965_ = lean_uint64_of_nat(v_a_962_);
v___x_966_ = 32ULL;
v___x_967_ = lean_uint64_shift_right(v___x_965_, v___x_966_);
v_fold_968_ = lean_uint64_xor(v___x_965_, v___x_967_);
v___x_969_ = 16ULL;
v___x_970_ = lean_uint64_shift_right(v_fold_968_, v___x_969_);
v___x_971_ = lean_uint64_xor(v_fold_968_, v___x_970_);
v___x_972_ = lean_uint64_to_usize(v___x_971_);
v___x_973_ = lean_usize_of_nat(v___x_964_);
v___x_974_ = ((size_t)1ULL);
v___x_975_ = lean_usize_sub(v___x_973_, v___x_974_);
v___x_976_ = lean_usize_land(v___x_972_, v___x_975_);
v___x_977_ = lean_array_uget_borrowed(v_buckets_963_, v___x_976_);
v___x_978_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(v_a_962_, v___x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg___boxed(lean_object* v_m_979_, lean_object* v_a_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_m_979_, v_a_980_);
lean_dec(v_a_980_);
lean_dec_ref(v_m_979_);
return v_res_981_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced(lean_object* v_introduced_982_, lean_object* v_sort_983_, lean_object* v_bv_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_introduced_982_, v_sort_983_);
if (!lean_is_scalar(v___x_985_))
{
lean_object* v_val_987_; lean_object* v_index_988_; uint8_t v___x_989_; 
v_val_987_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_val_987_);
lean_dec_ref_known(v___x_985_, 1);
v_index_988_ = lean_ctor_get(v_val_987_, 1);
lean_inc_ref(v_index_988_);
lean_dec(v_val_987_);
v___x_989_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_index_988_, v_bv_984_);
lean_dec_ref(v_index_988_);
return v___x_989_;
}
else
{
uint8_t v___x_986_; 
v___x_986_ = 0;
return v___x_986_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced___boxed(lean_object* v_introduced_990_, lean_object* v_sort_991_, lean_object* v_bv_992_){
_start:
{
uint8_t v_res_993_; lean_object* v_r_994_; 
v_res_993_ = l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced(v_introduced_990_, v_sort_991_, v_bv_992_);
lean_dec_ref(v_bv_992_);
lean_dec(v_sort_991_);
lean_dec_ref(v_introduced_990_);
v_r_994_ = lean_box(v_res_993_);
return v_r_994_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0(lean_object* v_00_u03b2_995_, lean_object* v_m_996_, lean_object* v_a_997_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_m_996_, v_a_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___boxed(lean_object* v_00_u03b2_999_, lean_object* v_m_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0(v_00_u03b2_999_, v_m_1000_, v_a_1001_);
lean_dec(v_a_1001_);
lean_dec_ref(v_m_1000_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0(lean_object* v_00_u03b2_1003_, lean_object* v_a_1004_, lean_object* v_x_1005_){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(v_a_1004_, v_x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1007_, lean_object* v_a_1008_, lean_object* v_x_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0(v_00_u03b2_1007_, v_a_1008_, v_x_1009_);
lean_dec(v_x_1009_);
lean_dec(v_a_1008_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced(lean_object* v_introduced_1011_, lean_object* v_sort_1012_, lean_object* v_bv_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_introduced_1011_, v_sort_1012_);
if (!lean_is_scalar(v___x_1014_))
{
lean_object* v_val_1015_; lean_object* v___x_1016_; 
v_val_1015_ = lean_ctor_get(v___x_1014_, 0);
lean_inc(v_val_1015_);
lean_dec_ref_known(v___x_1014_, 1);
v___x_1016_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(v_val_1015_, v_bv_1013_);
lean_dec(v_val_1015_);
if (!lean_is_scalar(v___x_1016_))
{
lean_object* v_val_1017_; lean_object* v_display_1018_; 
v_val_1017_ = lean_ctor_get(v___x_1016_, 0);
lean_inc(v_val_1017_);
lean_dec_ref_known(v___x_1016_, 1);
v_display_1018_ = lean_ctor_get(v_val_1017_, 2);
lean_inc_ref(v_display_1018_);
lean_dec(v_val_1017_);
return v_display_1018_;
}
else
{
lean_inc_ref(v_bv_1013_);
return v_bv_1013_;
}
}
else
{
lean_inc_ref(v_bv_1013_);
return v_bv_1013_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced___boxed(lean_object* v_introduced_1019_, lean_object* v_sort_1020_, lean_object* v_bv_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced(v_introduced_1019_, v_sort_1020_, v_bv_1021_);
lean_dec_ref(v_bv_1021_);
lean_dec(v_sort_1020_);
lean_dec_ref(v_introduced_1019_);
return v_res_1022_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0(void){
_start:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1023_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_1024_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default));
v___x_1025_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
lean_ctor_set(v___x_1025_, 1, v___x_1023_);
lean_ctor_set(v___x_1025_, 2, v___x_1023_);
return v___x_1025_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default(void){
_start:
{
lean_object* v___x_1026_; 
v___x_1026_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0);
return v___x_1026_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo(void){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default;
return v___x_1027_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0(void){
_start:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1028_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_1029_ = lean_unsigned_to_nat(0u);
v___x_1030_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
lean_ctor_set(v___x_1030_, 1, v___x_1028_);
lean_ctor_set(v___x_1030_, 2, v___x_1028_);
return v___x_1030_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default(void){
_start:
{
lean_object* v___x_1031_; 
v___x_1031_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0);
return v___x_1031_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate(void){
_start:
{
lean_object* v___x_1032_; 
v___x_1032_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default;
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(size_t v_sz_1033_, size_t v_i_1034_, lean_object* v_bs_1035_){
_start:
{
uint8_t v___x_1036_; 
v___x_1036_ = lean_usize_dec_lt(v_i_1034_, v_sz_1033_);
if (v___x_1036_ == 0)
{
return v_bs_1035_;
}
else
{
lean_object* v_v_1037_; lean_object* v_imageProof_1038_; lean_object* v___x_1039_; lean_object* v_bs_x27_1040_; size_t v___x_1041_; size_t v___x_1042_; lean_object* v___x_1043_; 
v_v_1037_ = lean_array_uget_borrowed(v_bs_1035_, v_i_1034_);
v_imageProof_1038_ = lean_ctor_get(v_v_1037_, 1);
lean_inc_ref(v_imageProof_1038_);
v___x_1039_ = lean_unsigned_to_nat(0u);
v_bs_x27_1040_ = lean_array_uset(v_bs_1035_, v_i_1034_, v___x_1039_);
v___x_1041_ = ((size_t)1ULL);
v___x_1042_ = lean_usize_add(v_i_1034_, v___x_1041_);
v___x_1043_ = lean_array_uset(v_bs_x27_1040_, v_i_1034_, v_imageProof_1038_);
v_i_1034_ = v___x_1042_;
v_bs_1035_ = v___x_1043_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1___boxed(lean_object* v_sz_1045_, lean_object* v_i_1046_, lean_object* v_bs_1047_){
_start:
{
size_t v_sz_boxed_1048_; size_t v_i_boxed_1049_; lean_object* v_res_1050_; 
v_sz_boxed_1048_ = lean_unbox_usize(v_sz_1045_);
lean_dec(v_sz_1045_);
v_i_boxed_1049_ = lean_unbox_usize(v_i_1046_);
lean_dec(v_i_1046_);
v_res_1050_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(v_sz_boxed_1048_, v_i_boxed_1049_, v_bs_1047_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(size_t v_sz_1051_, size_t v_i_1052_, lean_object* v_bs_1053_){
_start:
{
uint8_t v___x_1054_; 
v___x_1054_ = lean_usize_dec_lt(v_i_1052_, v_sz_1051_);
if (v___x_1054_ == 0)
{
return v_bs_1053_;
}
else
{
lean_object* v_v_1055_; lean_object* v_bv_1056_; lean_object* v___x_1057_; lean_object* v_bs_x27_1058_; size_t v___x_1059_; size_t v___x_1060_; lean_object* v___x_1061_; 
v_v_1055_ = lean_array_uget_borrowed(v_bs_1053_, v_i_1052_);
v_bv_1056_ = lean_ctor_get(v_v_1055_, 0);
lean_inc_ref(v_bv_1056_);
v___x_1057_ = lean_unsigned_to_nat(0u);
v_bs_x27_1058_ = lean_array_uset(v_bs_1053_, v_i_1052_, v___x_1057_);
v___x_1059_ = ((size_t)1ULL);
v___x_1060_ = lean_usize_add(v_i_1052_, v___x_1059_);
v___x_1061_ = lean_array_uset(v_bs_x27_1058_, v_i_1052_, v_bv_1056_);
v_i_1052_ = v___x_1060_;
v_bs_1053_ = v___x_1061_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0___boxed(lean_object* v_sz_1063_, lean_object* v_i_1064_, lean_object* v_bs_1065_){
_start:
{
size_t v_sz_boxed_1066_; size_t v_i_boxed_1067_; lean_object* v_res_1068_; 
v_sz_boxed_1066_ = lean_unbox_usize(v_sz_1063_);
lean_dec(v_sz_1063_);
v_i_boxed_1067_ = lean_unbox_usize(v_i_1064_);
lean_dec(v_i_1064_);
v_res_1068_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(v_sz_boxed_1066_, v_i_boxed_1067_, v_bs_1065_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate(lean_object* v_template_1069_, lean_object* v_args_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v_bv_1078_; lean_object* v_imageProof_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1110_; 
v_bv_1078_ = lean_ctor_get(v_template_1069_, 1);
v_imageProof_1079_ = lean_ctor_get(v_template_1069_, 2);
v_isSharedCheck_1110_ = !lean_is_exclusive(v_template_1069_);
if (v_isSharedCheck_1110_ == 0)
{
lean_object* v_unused_1111_; 
v_unused_1111_ = lean_ctor_get(v_template_1069_, 0);
lean_dec(v_unused_1111_);
v___x_1081_ = v_template_1069_;
v_isShared_1082_ = v_isSharedCheck_1110_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_imageProof_1079_);
lean_inc(v_bv_1078_);
lean_dec(v_template_1069_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1110_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
size_t v_sz_1083_; size_t v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_sz_1083_ = lean_array_size(v_args_1070_);
v___x_1084_ = ((size_t)0ULL);
lean_inc_ref(v_args_1070_);
v___x_1085_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(v_sz_1083_, v___x_1084_, v_args_1070_);
lean_inc_ref(v___x_1085_);
v___x_1086_ = l_Lean_Expr_beta(v_bv_1078_, v___x_1085_);
v___x_1087_ = l_Lean_Meta_Sym_shareCommon(v___x_1086_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1101_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1101_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1101_ == 0)
{
v___x_1090_ = v___x_1087_;
v_isShared_1091_ = v_isSharedCheck_1101_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_a_1088_);
lean_dec(v___x_1087_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1101_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1096_; 
v___x_1092_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(v_sz_1083_, v___x_1084_, v_args_1070_);
v___x_1093_ = l_Array_append___redArg(v___x_1085_, v___x_1092_);
lean_dec_ref(v___x_1092_);
v___x_1094_ = l_Lean_Expr_beta(v_imageProof_1079_, v___x_1093_);
lean_inc(v_a_1088_);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 2, v_a_1088_);
lean_ctor_set(v___x_1081_, 1, v___x_1094_);
lean_ctor_set(v___x_1081_, 0, v_a_1088_);
v___x_1096_ = v___x_1081_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_a_1088_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v___x_1094_);
lean_ctor_set(v_reuseFailAlloc_1100_, 2, v_a_1088_);
v___x_1096_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___x_1098_; 
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 0, v___x_1096_);
v___x_1098_ = v___x_1090_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v___x_1096_);
v___x_1098_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
return v___x_1098_;
}
}
}
}
else
{
lean_object* v_a_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1109_; 
lean_dec_ref(v___x_1085_);
lean_del_object(v___x_1081_);
lean_dec_ref(v_imageProof_1079_);
lean_dec_ref(v_args_1070_);
v_a_1102_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1109_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1109_ == 0)
{
v___x_1104_ = v___x_1087_;
v_isShared_1105_ = v_isSharedCheck_1109_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_a_1102_);
lean_dec(v___x_1087_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1109_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
lean_object* v___x_1107_; 
if (v_isShared_1105_ == 0)
{
v___x_1107_ = v___x_1104_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1108_; 
v_reuseFailAlloc_1108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1108_, 0, v_a_1102_);
v___x_1107_ = v_reuseFailAlloc_1108_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
return v___x_1107_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate___boxed(lean_object* v_template_1112_, lean_object* v_args_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate(v_template_1112_, v_args_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_);
lean_dec(v_a_1119_);
lean_dec_ref(v_a_1118_);
lean_dec(v_a_1117_);
lean_dec_ref(v_a_1116_);
lean_dec(v_a_1115_);
lean_dec_ref(v_a_1114_);
return v_res_1121_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1124_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__0));
v___x_1125_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default;
v___x_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
lean_ctor_set(v___x_1126_, 1, v___x_1124_);
return v___x_1126_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default(void){
_start:
{
lean_object* v___x_1127_; 
v___x_1127_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact(void){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default;
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2(void){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1131_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__1));
v___x_1132_ = lean_unsigned_to_nat(2u);
v___x_1133_ = lean_unsigned_to_nat(529u);
v___x_1134_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__0));
v___x_1135_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0));
v___x_1136_ = l_mkPanicMessageWithDecl(v___x_1135_, v___x_1134_, v___x_1133_, v___x_1132_, v___x_1131_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody(lean_object* v_fact_1137_, lean_object* v_args_1138_){
_start:
{
lean_object* v_toQuantifiedFact_1139_; lean_object* v_hyp_1140_; lean_object* v_boundSorts_1141_; lean_object* v_type_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v_type_1145_; lean_object* v_body_1146_; uint8_t v___x_1147_; 
v_toQuantifiedFact_1139_ = lean_ctor_get(v_fact_1137_, 0);
v_hyp_1140_ = lean_ctor_get(v_toQuantifiedFact_1139_, 0);
v_boundSorts_1141_ = lean_ctor_get(v_toQuantifiedFact_1139_, 1);
v_type_1142_ = lean_ctor_get(v_hyp_1140_, 1);
v___x_1143_ = lean_array_get_size(v_boundSorts_1141_);
v___x_1144_ = l_Lean_Expr_getForallBodyMaxDepth(v___x_1143_, v_type_1142_);
v_type_1145_ = lean_expr_instantiate_rev(v___x_1144_, v_args_1138_);
lean_dec_ref(v___x_1144_);
v_body_1146_ = l_Lean_Expr_getForallBodyMaxDepth(v___x_1143_, v_type_1145_);
lean_dec_ref(v_type_1145_);
v___x_1147_ = l_Lean_Expr_hasLooseBVars(v_body_1146_);
if (v___x_1147_ == 0)
{
return v_body_1146_;
}
else
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
lean_dec_ref(v_body_1146_);
v___x_1148_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2);
v___x_1149_ = l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(v___x_1148_);
return v___x_1149_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___boxed(lean_object* v_fact_1150_, lean_object* v_args_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody(v_fact_1150_, v_args_1151_);
lean_dec_ref(v_args_1151_);
lean_dec_ref(v_fact_1150_);
return v_res_1152_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1153_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__2));
v___x_1154_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1);
v___x_1155_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v___x_1154_);
lean_ctor_set(v___x_1155_, 2, v___x_1154_);
lean_ctor_set(v___x_1155_, 3, v___x_1154_);
lean_ctor_set(v___x_1155_, 4, v___x_1153_);
lean_ctor_set(v___x_1155_, 5, v___x_1153_);
lean_ctor_set(v___x_1155_, 6, v___x_1154_);
return v___x_1155_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default(void){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0);
return v___x_1156_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem(void){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default;
return v___x_1157_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_EPR_BitVec(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_EPR_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortId);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding_default();
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredEncoding();
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEncodedTerm);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default);
l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem = _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem();
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_EPR_BitVec(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Hyp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_EPR_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_EPR_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
